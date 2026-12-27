import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s25222 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008911878707740736) (lf 57349) (lf 57349)) (node (lf 90068884532267569981440010) (lf 7379562419573154644020) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 1117018059967381604) (lf 5436465227) (lf 5436465227)) (node (lf 3195139) (lf 1310824) (lf 3195139) (lf 3195139))) (node (node (lf 221195) (lf 1117018061242564708) (lf 221195) (lf 221195)) (node (lf 3557187603) (lf 900819988146356278) (lf 3557187603) (lf 3557187603)) (node (lf 52232641372183) (lf 7453178234893030866952) (lf 52232641372183) (lf 52232641372183)) (node (lf 3391803) (lf 114361960628286) (lf 3391803) (lf 3391803))) (node (node (lf 3556941843) (lf 8486421091800106762264) (lf 3556941843) (lf 3556941843)) (node (lf 69823350956091) (lf 1026943867054456890) (lf 69823350956091) (lf 69823350956091)) (node (lf 1035953273856082082) (lf 792710507210866700) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3506553)) (node (node (lf 123158188531864) (lf 8412580083304722071596) (lf 123158188531864) (lf 123158188531864)) (node (lf 56630151028807) (lf 963880278534307912) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407076245678) (lf 90170020102166) (lf 131407076245678) (lf 131407076245678)) (lf 864790093830291508))) (node (node (node (lf 1204363) (lf 109958276907015) (lf 1204363) (lf 1204363)) (node (lf 103915728511141) (lf 900818889976905780) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972615) (lf 1103478675661520916) (lf 14966972615) (lf 14966972615)) (node (lf 3162383) (lf 130852890460196) (lf 3162383) (lf 3162383))) (node (node (lf 918828891447050372) (lf 6641602569237720039448) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 99517816152213) (lf 8412679167994082541622) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967005387) (lf 7305676339897124077576) (lf 14967005387) (lf 14967005387)) (node (lf 3211591) (lf 130855440597066) (lf 3211591) (lf 3211591))) (node (node (lf 954862087049461892) (lf 1008889886529028120) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 21475369022) (lf 7896107289032050409536) (lf 21475369022) (lf 21475369022)) (node (lf 134155788124324) (lf 7231799298206673846292) (lf 134155788124324) (lf 134155788124324)) (lf 810731504870522904)) (node (node (lf 55528894275619) (lf 8412634126500250615852) (lf 55528894275619) (lf 55528894275619)) (node (lf 7896134315035445444742) (lf 8486457149184428113996) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2007251) (lf 7674755344256643710998) (lf 2007251) (lf 2007251)) (lf 98965107228724))) (node (node (node (lf 10000343173) (lf 963886877550231636) (lf 10000343173) (lf 10000343173)) (node (lf 7449468971) (lf 8412724202890844700724) (lf 7449468971) (lf 7449468971)) (node (lf 14027399313) (lf 1103492970520854566) (lf 14027399313) (lf 14027399313)) (node (lf 3391773) (lf 7453277332776530870314) (lf 3391773) (lf 3391773))) (node (node (lf 1187857) (lf 9150395792063801491480) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 1116992771602710582) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825498701903) (lf 8781559980984648679432) (lf 69825498701903) (lf 69825498701903)) (lf 3408215)) (node (node (lf 13745439023113) (lf 8264952087519248678956) (lf 13745439023113) (lf 13745439023113)) (node (lf 13624729795) (lf 954868681233039424) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 6272640663966070390804) (lf 131407143297191) (lf 131407143297191)) (lf 1116976279532273688)) (node (node (lf 125906229502117) (lf 9150548925446248644652) (lf 125906229502117) (lf 125906229502117)) (node (lf 12101532530700077023300) (lf 1117004866230616140) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 8121147479) (lf 6494019610548032061466) (lf 8121147479) (lf 8121147479)) (lf 1026920779659116598))) (node (node (node (lf 1237127) (lf 1117010364392734806) (lf 1237127) (lf 1237127)) (node (lf 11879702701) (lf 1008906378532044854) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 2007144) (lf 1744981) (lf 1744981)) (node (lf 3244331) (lf 108863462883376) (lf 3244331) (lf 3244331))) (node (node (lf 7674638256168252833928) (lf 8265006119719660945432) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1581209) (lf 1117002666804314170) (lf 1581209) (lf 1581209)) (node (lf 123710025113761) (lf 909815095054909452) (lf 123710025113761) (lf 123710025113761)) (lf 3342697)) (node (node (lf 3959676955) (lf 819749698637578284) (lf 3959676955) (lf 3959676955)) (node (lf 125907840344261) (lf 1035933475868033088) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181459499) (lf 107762072190996) (lf 7181459499) (lf 7181459499)) (lf 1008900883591462956)) (node (node (lf 8486322024707295297670) (lf 7822239241346715402292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 927853687049044106) (lf 8486529212276024311894) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 206716307161192) (lf 909818394931970086) (lf 206716307161192) (lf 206716307161192)) (lf 125351036928011)))) (node (node (node (node (lf 286731) (lf 1116998270033264704) (lf 286731) (lf 286731)) (node (lf 95668988559498) (lf 8412580087702768582708) (lf 95668988559498) (lf 95668988559498)) (node (lf 5302214727) (lf 1117019159881777254) (lf 5302214727) (lf 5302214727)) (node (lf 3449251) (lf 93469494558756) (lf 3449251) (lf 3449251))) (node (node (lf 1269899) (lf 126453166194790) (lf 1269899) (lf 1269899)) (node (lf 12148170915) (lf 8265060179407863906358) (lf 12148170915) (lf 12148170915)) (node (lf 12618104422856248573974) (lf 6272631650169745866760) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3522875) (lf 114362363281476) (lf 3522875) (lf 3522875))) (node (node (lf 46732801155093) (lf 7896161310237346398232) (lf 46732801155093) (lf 46732801155093)) (node (lf 69823350956079) (lf 123153758814266) (lf 69823350956079) (lf 69823350956079)) (node (lf 6778806341) (lf 7453376395475658784780) (lf 6778806341) (lf 6778806341)) (lf 3416479)) (node (node (lf 2885984291) (lf 7527172396562072010796) (lf 2885984291) (lf 2885984291)) (node (lf 56630687883331) (lf 1008916274808094792) (lf 56630687883331) (lf 56630687883331)) (node (lf 15973613744) (lf 93468555034646) (lf 15973613744) (lf 15973613744)) (lf 954862086377865268))) (node (node (node (lf 1597587) (lf 1117002668079775816) (lf 1597587) (lf 1597587)) (node (lf 6936768500368374268044) (lf 9150503893848021368884) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750412361) (lf 16442884116) (lf 53331750412361) (lf 53331750412361)) (node (lf 3293455) (lf 7305766428382346068006) (lf 3293455) (lf 3293455))) (node (node (lf 647185) (lf 7379472332187444281368) (lf 647185) (lf 647185)) (node (lf 1499191) (lf 8412724203990356328502) (lf 1499191) (lf 1499191)) (node (lf 122060556288154) (lf 7231979435594699227144) (lf 122060556288154) (lf 122060556288154)) (node (lf 3490121) (lf 15972810856) (lf 3490121) (lf 3490121))) (node (node (lf 84022336846697872777953286) (lf 1026904286380720152) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115691323553) (lf 9150485886046581620800) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731273252903) (lf 6051225691885624573972) (lf 57731273252903) (lf 57731273252903)) (lf 864774700399067160)) (node (node (lf 10773348927599370608674) (lf 918828890439909420) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8486466157489704943750) (lf 963882478899740748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2023603) (lf 122055857782806) (lf 2023603) (lf 2023603)) (lf 864791193073483830))) (node (node (node (lf 11074117765) (lf 116557561544788) (lf 11074117765) (lf 11074117765)) (node (lf 16040468655) (lf 1026919678201331764) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 1103490772168654896) (lf 5839167571) (lf 5839167571)) (node (lf 3522845) (lf 7453340383171314171946) (lf 3522845) (lf 3522845))) (node (node (lf 5435957257) (lf 819738702179123224) (lf 5435957257) (lf 5435957257)) (node (lf 16711606453) (lf 963875879145439290) (lf 16711606453) (lf 16711606453)) (node (lf 12913153249393488019486) (lf 130851011411976) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3342687)) (node (node (lf 88520954929301) (lf 9150395803058917769260) (lf 88520954929301) (lf 88520954929301)) (node (lf 1613893) (lf 963875880487796800) (lf 1613893) (lf 1613893)) (node (lf 1071983720075411622) (lf 747678908983590932) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 810742494416699403)) (node (node (lf 56628540137507) (lf 1026915280154820652) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912455614601) (lf 8486511196778003169364) (lf 114912455614601) (lf 114912455614601)) (node (lf 8523800631) (lf 7453277323980437848090) (lf 8523800631) (lf 8523800631)) (lf 100062672109579))) (node (node (node (lf 40133852274697) (lf 1035951068658057312) (lf 40133852274697) (lf 40133852274697)) (node (lf 12953460909) (lf 1116992771199549494) (lf 12953460909) (lf 12953460909)) (node (lf 1531270608053633044) (lf 6272523563778688778248) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244337) (lf 130853695766576) (lf 3244337) (lf 3244337))) (node (node (lf 1812127763) (lf 864774699795087384) (lf 1812127763) (lf 1812127763)) (node (lf 1116998272919437464) (lf 1035940071326974010) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 1013431976714698912) (lf 90169349013516) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3342703)) (node (node (lf 19059130388) (lf 954857684640153644) (lf 19059130388) (lf 19059130388)) (node (lf 125908377247941) (lf 7896125307828606435400) (lf 125908377247941) (lf 125908377247941)) (node (lf 876645) (lf 108861583835156) (lf 876645) (lf 876645)) (lf 1035922479140667403)) (node (node (lf 1368201) (lf 8486322028001467220020) (lf 1368201) (lf 1368201)) (node (lf 12248998395249496195084) (lf 1035945569153761366) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16712122612) (lf 909823892490108976) (lf 16712122612) (lf 16712122612)) (lf 9329000506)))) (node (node (node (node (lf 1106053) (lf 954873081225707592) (lf 1106053) (lf 1106053)) (node (lf 3288703019) (lf 864790092957876276) (lf 3288703019) (lf 3288703019)) (node (lf 7449862223) (lf 1103492968507588616) (lf 7449862223) (lf 7449862223)) (node (lf 3178761) (lf 792723701350400036) (lf 3178761) (lf 3178761))) (node (node (lf 5167489029) (lf 126452897923174) (lf 5167489029) (lf 5167489029)) (node (lf 819754100241744018) (lf 918834387998048310) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 122609976533143) (lf 7010510420318724866056) (lf 122609976533143) (lf 122609976533143)) (node (lf 3375425) (lf 8781560015069509140550) (lf 3375425) (lf 3375425))) (node (node (lf 117110136283283) (lf 9150539907251877609496) (lf 117110136283283) (lf 117110136283283)) (node (lf 96111964126363120197550110) (lf 125352782102586) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7047258149) (lf 8781559983183671934988) (lf 7047258149) (lf 7047258149)) (lf 3441023)) (node (node (lf 11208532131) (lf 8412616112101741101100) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 1026930674659786824) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974931) (lf 7453340372176197894166) (lf 974931) (lf 974931)) (lf 1026919680147488820))) (node (node (node (lf 1409359877) (lf 1008918475777507404) (lf 1409359877) (lf 1409359877)) (node (lf 846771849111306380) (lf 8412670159695316156468) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027448525) (lf 134702926397502) (lf 14027448525) (lf 14027448525)) (node (lf 3277079) (lf 7453376409769309945894) (lf 3277079) (lf 3277079))) (node (node (lf 1433745) (lf 8486276976612030644248) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578662) (lf 8486529194683838267446) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1810645) (lf 8781505937789120135176) (lf 1810645) (lf 1810645)) (lf 3178833)) (node (node (lf 118209782161559) (lf 83571340296216) (lf 118209782161559) (lf 118209782161559)) (node (lf 869299194305052832) (lf 8412634137495366893632) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 108203214782563847118798918) (lf 765699907515662356) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 918817895927611416)) (node (node (lf 15369281699) (lf 8486457131592242069548) (lf 15369281699) (lf 15369281699)) (node (lf 40136939708425) (lf 8486529206778466173004) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108019663920054450) (lf 855771900465889306) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 918834388602028086))) (node (node (node (lf 13221798021) (lf 116557293273172) (lf 13221798021) (lf 13221798021)) (node (lf 16040452263) (lf 1035926878798266420) (lf 16040452263) (lf 16040452263)) (node (lf 1745107) (lf 16443228222) (lf 1745107) (lf 1745107)) (node (lf 3162407) (lf 891806191687614506) (lf 3162407) (lf 3162407))) (node (node (lf 11879456909) (lf 963853888912834584) (lf 11879456909) (lf 11879456909)) (node (lf 1499289) (lf 105560230330426) (lf 1499289) (lf 1499289)) (node (lf 14967038159) (lf 7453151215494289850380) (lf 14967038159) (lf 14967038159)) (lf 3490145)) (node (node (lf 10805780631) (lf 7379517379178834346028) (lf 10805780631) (lf 10805780631)) (node (lf 55531042086981) (lf 8486511185782886891584) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273498697) (lf 93468420816916) (lf 57731273498697) (lf 57731273498697)) (lf 94567328596012)) (node (node (lf 10847144912192639614982) (lf 9150620983040286703660) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 936859236700815496) (lf 9150611997831264501844) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16712130791) (lf 7453376403172240179226) (lf 16712130791) (lf 16712130791)) (lf 100064618856502))) (node (node (node (lf 9740205143287027277830) (lf 123154363039840) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879686289) (lf 7896071254737473241142) (lf 11879686289) (lf 11879686289)) (node (lf 1098999269653364932) (lf 76974940848136) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3424565) (lf 882809987549134910) (lf 3424565) (lf 3424565))) (node (node (lf 14161191059) (lf 8412616101106624823320) (lf 14161191059) (lf 14161191059)) (node (lf 1414164371814563866) (lf 1026937269984591930) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6913040483) (lf 6494019602851450667020) (lf 6913040483) (lf 6913040483)) (lf 3424627)) (node (node (lf 2080595991) (lf 1035922479140782124) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172896167502018) (lf 918844283602698312) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 827437) (lf 9932963860) (lf 827437) (lf 827437)) (lf 94566456066059)) (node (node (lf 1450121) (lf 864790088797077556) (lf 1450121) (lf 1450121)) (node (lf 121510062301381) (lf 8486529217773582450784) (lf 121510062301381) (lf 121510062301381)) (node (lf 16376365244) (lf 13154648132) (lf 16376365244) (lf 16376365244)) (lf 9060728890)))) (node (node (node (node (lf 1597573) (lf 1008916274136809483) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 8265042163909842763828) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 1103464382010146836) (lf 16040730831) (lf 16040730831)) (node (lf 3326217) (lf 108862657576996) (lf 3326217) (lf 3326217))) (node (node (lf 774698310208405636) (lf 136348770959466) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1387137825643986964) (lf 8486457137089800208438) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1108007568553951382) (lf 8781397851398063046664) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3522881) (lf 130855172161606) (lf 3522881) (lf 3522881))) (node (node (lf 810731505810817156) (lf 963853890255241240) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105565935550638) (lf 8456585274) (lf 105565935550638) (lf 105565935550638)) (node (lf 125909316706469) (lf 5682272796012252938260) (lf 125909316706469) (lf 125909316706469)) (lf 136348770959367)) (node (node (lf 11476983971) (lf 900814491930394668) (lf 11476983971) (lf 11476983971)) (node (lf 127007486189767) (lf 1117002666804592712) (lf 127007486189767) (lf 127007486189767)) (node (lf 679987) (lf 7453376400973216923670) (lf 679987) (lf 679987)) (lf 98965375500340))) (node (node (node (lf 2483134469) (lf 1035940071326973963) (lf 2483134469) (lf 2483134469)) (node (lf 3288719399) (lf 954862085505450036) (lf 3288719399) (lf 3288719399)) (node (lf 14027432137) (lf 16443015204) (lf 14027432137) (lf 14027432137)) (node (lf 3424537) (lf 8781559997477323096102) (lf 3424537) (lf 3424537))) (node (node (lf 1433735) (lf 7379508360984463310872) (lf 1433735) (lf 1433735)) (node (lf 12282388631) (lf 1035927976967716918) (lf 12282388631) (lf 12282388631)) (node (lf 14832804045) (lf 8781541966586139164680) (lf 14832804045) (lf 14832804045)) (lf 3424597)) (node (node (lf 7896026202252887867526) (lf 7379508371979579588652) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 13356277955) (lf 918839885556187200) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526567) (lf 10738630676) (lf 131407143526567) (lf 131407143526567)) (lf 1008889888475185176)) (node (node (lf 11611185285) (lf 8265105209906579554348) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874309) (lf 1035940071595622476) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007221) (lf 7453223280784909303834) (lf 2007221) (lf 2007221)) (lf 954863182198259723))) (node (node (node (lf 188423) (lf 1026938369496236043) (lf 188423) (lf 188423)) (node (lf 1369129474381430828) (lf 900819985864540214) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430134467) (lf 16443293766) (lf 14430134467) (lf 14430134467)) (node (lf 3309863) (lf 114360618450986) (lf 3309863) (lf 3309863))) (node (node (lf 14026940553) (lf 83571339903000) (lf 14026940553) (lf 14026940553)) (node (lf 12953493657) (lf 1008916274136809530) (lf 12953493657) (lf 12953493657)) (node (lf 23623114846) (lf 6272586616372495335436) (lf 23623114846) (lf 23623114846)) (lf 3408231)) (node (node (lf 10268876937) (lf 8412535047308448284716) (lf 10268876937) (lf 10268876937)) (node (lf 117111747289283) (lf 1026926275271098432) (lf 117111747289283) (lf 117111747289283)) (node (lf 1621361843598311496) (lf 7305766418486741418004) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 918828887084204039)) (node (node (lf 12282355879) (lf 819754092120686644) (lf 12282355879) (lf 12282355879)) (node (lf 12175202411205714526218) (lf 1117009263874359380) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16577781943) (lf 909811794104107034) (lf 16577781943) (lf 16577781943)) (lf 112155286781963))) (node (node (node (lf 13490135177) (lf 1035953267949748324) (lf 13490135177) (lf 13490135177)) (node (lf 1466419) (lf 864791191127326774) (lf 1466419) (lf 1466419)) (node (lf 1098999269653250196) (lf 7453160220494521352200) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3408183) (lf 111063425695806) (lf 3408183) (lf 3408183))) (node (node (lf 12013756563) (lf 7822338305145354944536) (lf 12013756563) (lf 12013756563)) (node (lf 105565801316524) (lf 1008923970718318650) (lf 105565801316524) (lf 105565801316524)) (node (lf 15369789635) (lf 765688909446594572) (lf 15369789635) (lf 15369789635)) (lf 3408249)) (node (node (lf 6375858207) (lf 7379562415175108132908) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172895966150788) (lf 954873079279550536) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076833839) (lf 909815095725998102) (lf 61030076833839) (lf 61030076833839)) (lf 819754097556504628)) (node (node (lf 58827831894059) (lf 1026919677798334516) (lf 58827831894059) (lf 58827831894059)) (node (lf 990906280989769868) (lf 1035951068054077536) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1720444884563509310) (lf 13557301322) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 918839882200645643))))) (node (node (node (node (node (lf 155653) (lf 1026926274868150283) (lf 155653) (lf 155653)) (node (lf 96218878664867) (lf 7527136372163099492404) (lf 96218878664867) (lf 96218878664867)) (node (lf 5436465223) (lf 125352782151780) (lf 5436465223) (lf 5436465223)) (node (lf 3227907) (lf 15973220462) (lf 3227907) (lf 3227907))) (node (node (lf 352267) (lf 125352782102535) (lf 352267) (lf 352267)) (node (lf 3959873587) (lf 900819989488533558) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856248672326) (lf 909815094786473992) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3440955) (lf 122058542137406) (lf 3440955) (lf 3440955))) (node (node (lf 5704425491) (lf 918817893981454360) (lf 5704425491) (lf 5704425491)) (node (lf 35738356211759) (lf 1035951066443415610) (lf 35738356211759) (lf 35738356211759)) (node (lf 1876069) (lf 7453340366678639755276) (lf 1876069) (lf 1876069)) (lf 3539321)) (node (node (lf 123158188531856) (lf 8486367059599694495788) (lf 123158188531856) (lf 123158188531856)) (node (lf 56630687899719) (lf 963880279876485192) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040730801) (lf 7010510428015306260502) (lf 16040730801) (lf 16040730801)) (lf 900818890580885556))) (node (node (node (lf 1335435) (lf 109960223342664) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 7822338320538517733428) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 1103489670777962516) (lf 16040714439) (lf 16040714439)) (node (lf 3211535) (lf 7010528451209908797478) (lf 3211535) (lf 3211535))) (node (node (lf 139275) (lf 6715389545532692463640) (lf 139275) (lf 139275)) (node (lf 12685058197) (lf 8486466144289054965814) (lf 12685058197) (lf 12685058197)) (node (lf 14966939803) (lf 7453250292487068925960) (lf 14966939803) (lf 14966939803)) (node (lf 3227975) (lf 13959495760) (lf 3227975) (lf 3227975))) (node (node (lf 954862087250813060) (lf 8486529178191163850776) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 21475369008) (lf 8412616123096857378880) (lf 21475369008) (lf 21475369008)) (node (lf 1892455) (lf 7453160227091591118868) (lf 1892455) (lf 1892455)) (lf 810731505138958360)) (node (node (lf 55528894341157) (lf 8486421102795223040044) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486430125394151096454) (lf 954875278302806092) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2007219) (lf 111060741341206) (lf 2007219) (lf 2007219)) (lf 98964502642699))) (node (node (node (lf 11074084997) (lf 1008922873824018516) (lf 11074084997) (lf 11074084997)) (node (lf 4228243495) (lf 8486511179185817124916) (lf 4228243495) (lf 4228243495)) (node (lf 15101206673) (lf 16443031590) (lf 15101206673) (lf 15101206673)) (node (lf 3440925) (lf 96768432144426) (lf 3440925) (lf 3440925))) (node (node (lf 1140957193) (lf 819738698957897752) (lf 1140957193) (lf 1140957193)) (node (lf 9076653868811560468630) (lf 900825483422728250) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701855) (lf 114358336749576) (lf 69825498701855) (lf 69825498701855)) (lf 3424599)) (node (node (lf 153933305790484) (lf 8412526040109193527340) (lf 153933305790484) (lf 153933305790484)) (node (lf 14161600707) (lf 9150539929242110165056) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 7010510426915794632724) (lf 135805189808295) (lf 135805189808295)) (lf 1116976279800709144)) (node (node (lf 125906229436549) (lf 8412724198492798189612) (lf 125906229436549) (lf 125906229436549)) (node (lf 12101532526851584983048) (lf 963886875604074580) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 8121147447) (lf 7010528444612839030810) (lf 8121147447) (lf 8121147447)) (lf 1026920777309929483))) (node (node (node (lf 1368199) (lf 1117010364661170262) (lf 1368199) (lf 1368199)) (node (lf 11879702701) (lf 1026920777309962294) (lf 11879702701) (lf 11879702701)) (node (lf 186922681647172) (lf 16443621486) (lf 186922681647172) (lf 186922681647172)) (node (lf 3326251) (lf 111062486171696) (lf 3326251) (lf 3326251))) (node (node (lf 1204243) (lf 8412580072309605793816) (lf 1204243) (lf 1204243)) (node (lf 2040001) (lf 109959619084346) (lf 2040001) (lf 2040001)) (node (lf 123709890896033) (lf 10738565132) (lf 123709890896033) (lf 123709890896033)) (lf 3441003)) (node (node (lf 10403070090) (lf 864785690750566444) (lf 10403070090) (lf 10403070090)) (node (lf 125908377215173) (lf 1116998268758081600) (lf 125908377215173) (lf 125908377215173)) (node (lf 7181262891) (lf 8191237155624174780436) (lf 7181262891) (lf 7181262891)) (lf 1026915279751708679)) (node (node (lf 11879637157) (lf 7896026217641687826484) (lf 11879637157) (lf 11879637157)) (node (lf 1679437) (lf 1026938369899003990) (lf 1679437) (lf 1679437)) (node (lf 206716307161192) (lf 11141382182) (lf 206716307161192) (lf 206716307161192)) (lf 126450682773515)))) (node (node (node (node (lf 286739) (lf 105562176995392) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 8486367063997741006900) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 136347898544234) (lf 6375989323) (lf 6375989323)) (node (lf 3514795) (lf 765702103586127908) (lf 3514795) (lf 3514795))) (node (node (lf 1400971) (lf 1117019160485757030) (lf 1400971) (lf 1400971)) (node (lf 12148170899) (lf 8412634131997808754742) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038389123694614) (lf 6493992579054663139336) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3211583) (lf 122058944790596) (lf 3211583) (lf 3211583))) (node (node (lf 3556941829) (lf 8412670144302153367576) (lf 3556941829) (lf 3556941829)) (node (lf 69823350956063) (lf 1035953265466703930) (lf 69823350956063) (lf 69823350956063)) (node (lf 6778806309) (lf 108861046964236) (lf 6778806309) (lf 6778806309)) (lf 3359103)) (node (node (lf 2886000675) (lf 7822320301741961707564) (lf 2886000675) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 1008916276150272072) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15973613744) (lf 7453277321781414592534) (lf 15973613744) (lf 15973613744)) (lf 963869285364187188))) (node (node (node (lf 1597603) (lf 109959619084295) (lf 1597603) (lf 1597603)) (node (lf 846773498580123812) (lf 918833288486420532) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 53331750395977) (lf 134700107366420) (lf 53331750395977) (lf 53331750395977)) (node (lf 3326223) (lf 7453340380972290916390) (lf 3326223) (lf 3326223))) (node (node (lf 81605370723245044590002182) (lf 7527046284777389129752) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 30239992635415) (lf 8486511180285328752694) (lf 30239992635415) (lf 30239992635415)) (node (lf 120960373571738) (lf 7305766411889671651336) (lf 120960373571738) (lf 120960373571738)) (lf 3195211)) (node (node (lf 84023517438318590189256710) (lf 1035911484293300248) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953559201) (lf 900825487046672448) (lf 12953559201) (lf 12953559201)) (node (lf 61029808365607) (lf 6493947549655459119124) (lf 61029808365607) (lf 61029808365607)) (lf 864774695634010123)) (node (node (lf 10773348923200854310916) (lf 7896161321232462676012) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1646665) (lf 8412724216084984234060) (lf 1646665) (lf 1646665)) (node (lf 1859795) (lf 10067181590) (lf 1859795) (lf 1859795)) (lf 864791188308672523))) (node (node (node (lf 13221601413) (lf 1117009264881107028) (lf 13221601413) (lf 13221601413)) (node (lf 11745452199) (lf 9150611980239078457396) (lf 11745452199) (lf 11745452199)) (node (lf 5839151171) (lf 16443113520) (lf 5839151171) (lf 5839151171)) (node (lf 3178789) (lf 7453367404769078444074) (lf 3178789) (lf 3178789))) (node (node (lf 5436219409) (lf 819738703521300504) (lf 5436219409) (lf 5436219409)) (node (lf 1581239) (lf 1008911876090232890) (lf 1581239) (lf 1581239)) (node (lf 12913288357382309134366) (lf 5682263784414951669772) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3375457)) (node (node (lf 84122774184073) (lf 810742499382820908) (lf 84122774184073) (lf 84122774184073)) (node (lf 46734412161093) (lf 9150548936441364922432) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108012517094375590) (lf 6494019607249497178132) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 810742500255236140)) (node (node (lf 56628540203047) (lf 9150611975841031946284) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912455598217) (lf 1008922871877861460) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986798679) (lf 7305766421785276301338) (lf 7986798679) (lf 7986798679)) (lf 100064887128118))) (node (node (node (lf 9739988966106397196292) (lf 1035951066443415563) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879686289) (lf 7379562420672666271798) (lf 11879686289) (lf 11879686289)) (node (lf 186922681532436) (lf 6493884492663606050824) (lf 186922681532436) (lf 186922681532436)) (node (lf 3309873) (lf 7305793463174249873470) (lf 3309873) (lf 3309873))) (node (node (lf 10134659219) (lf 7822320290746845429784) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 112157300195386) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709957996704) (lf 738667311682322444) (lf 123709957996704) (lf 123709957996704)) (lf 3482023)) (node (node (lf 19059130380) (lf 963864884029112364) (lf 19059130380) (lf 19059130380)) (node (lf 117111747289221) (lf 8412634141893413404744) (lf 117111747289221) (lf 117111747289221)) (node (lf 876621) (lf 111060607123476) (lf 876621) (lf 876621)) (lf 94567328989228)) (node (node (lf 1450149) (lf 819754095341912116) (lf 1450149) (lf 1450149)) (node (lf 114912724082885) (lf 1035945570495938646) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007261) (lf 11812470832) (lf 2007261) (lf 2007261)) (lf 136348502523962)))) (node (node (node (node (lf 1138821) (lf 963880280480464968) (lf 1138821) (lf 1138821)) (node (lf 24741897609229) (lf 7527172400960118521908) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448523) (lf 16442785800) (lf 14027448523) (lf 14027448523)) (node (lf 3211529) (lf 7453340379872779288612) (lf 3211529) (lf 3211529))) (node (node (lf 5167751181) (lf 126452293746699) (lf 5167751181) (lf 5167751181)) (node (lf 1482805) (lf 7896161326730020814902) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 7305658325498614562824) (lf 135804116066455) (lf 135804116066455)) (node (lf 3408193) (lf 114362497499206) (lf 3408193) (lf 3408193))) (node (node (lf 117108257235077) (lf 954846692342661144) (lf 117108257235077) (lf 117108257235077)) (node (lf 105565935550638) (lf 126450951569466) (lf 105565935550638) (lf 105565935550638)) (node (lf 57731139018789) (lf 114358605185036) (lf 57731139018789) (lf 57731139018789)) (lf 3506559)) (node (node (lf 11476967587) (lf 8486403088396713525292) (lf 11476967587) (lf 11476967587)) (node (lf 118210990497987) (lf 1035937872572366920) (lf 118210990497987) (lf 118210990497987)) (node (lf 974899) (lf 104463671476246) (lf 974899) (lf 974899)) (lf 1035926879402246196))) (node (node (node (lf 2483101701) (lf 1026932874287022156) (lf 2483101701) (lf 2483101701)) (node (lf 846773498580074636) (lf 8486457135990288580660) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448521) (lf 2007200) (lf 14027448521) (lf 14027448521)) (node (lf 3293463) (lf 108862791794726) (lf 3293463) (lf 3293463))) (node (node (lf 1695889) (lf 774702705905336344) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503578646) (lf 1026920777712959542) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810637) (lf 107761266884616) (lf 1810637) (lf 1810637)) (lf 3342673)) (node (node (lf 118209782145171) (lf 6715425585324827770924) (lf 118209782145171) (lf 118209782145171)) (node (lf 1597507) (lf 8486421113790339317824) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 855771900063236116) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 954846692946640920)) (node (node (lf 125905692565667) (lf 954857686116761644) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874311) (lf 1026932872340865100) (lf 57729796874311) (lf 57729796874311)) (node (lf 2040053) (lf 909815095994433562) (lf 2040053) (lf 2040053)) (lf 918834388870463542))) (node (node (node (lf 7231862348606289805445) (lf 116556688949259) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040583343) (lf 1116991671688314932) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 1103503967247908926) (lf 14295916739) (lf 14295916739)) (node (lf 3211559) (lf 7674755355251759988778) (lf 3211559) (lf 3211559))) (node (node (lf 14026940557) (lf 1008889885857628184) (lf 14026940557) (lf 14026940557)) (node (lf 2039991) (lf 1116998268757737530) (lf 2039991) (lf 2039991)) (node (lf 123160269340878) (lf 81373255860236) (lf 123160269340878) (lf 123160269340878)) (lf 3514795)) (node (node (lf 10268893321) (lf 7527091331768779194412) (lf 10268893321) (lf 10268893321)) (node (lf 97926681115943860034904068) (lf 1008911876761583680) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66527500755017) (lf 7010555462912068419604) (lf 66527500755017) (lf 66527500755017)) (lf 900814488306286599)) (node (node (lf 10847144912193109417990) (lf 1116987273641803820) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 110514207752328) (lf 1026937271729553492) (lf 110514207752328) (lf 110514207752328)) (node (lf 16712130775) (lf 108861986488346) (lf 16712130775) (lf 16712130775)) (lf 100064887291958))) (node (node (node (lf 10268778629) (lf 1035953265466703879) (lf 10268778629) (lf 10268778629)) (node (lf 1581233) (lf 8265006136212335362102) (lf 1581233) (lf 1581233)) (node (lf 1098999269653364884) (lf 7453151213295266594824) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3506485) (lf 7453376422963449479230) (lf 3506485) (lf 3506485))) (node (node (lf 10403111059) (lf 8486403077401597247512) (lf 10403111059) (lf 10403111059)) (node (lf 1414162721943142426) (lf 116555346772026) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181475939) (lf 7010528436916257636364) (lf 7181475939) (lf 7181475939)) (lf 3506547)) (node (node (lf 4228112411) (lf 94565114003500) (lf 4228112411) (lf 4228112411)) (node (lf 7822338331541218279556) (lf 8265096218100487585864) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 630829) (lf 6272586621870053474326) (lf 630829) (lf 630829)) (lf 819754091852234759)) (node (node (lf 96768164659336) (lf 900818886352912436) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912724033677) (lf 1026943867457142880) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438225983) (lf 909835987118014534) (lf 69826438225983) (lf 69826438225983)) (lf 8456192011)))) (node (node (node (node (lf 1204359) (lf 1026930675263766600) (lf 1204359) (lf 1204359)) (node (lf 3288703013) (lf 8412616116499787612212) (lf 3288703013) (lf 3288703013)) (node (lf 13893198023) (lf 1103472078591655956) (lf 13893198023) (lf 13893198023)) (node (lf 3178765) (lf 111061680865316) (lf 3178765) (lf 3178765))) (node (node (lf 918813498284261508) (lf 8456585227) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 169328347742228) (lf 954863183674900534) (lf 169328347742228) (lf 169328347742228)) (node (lf 1108003719927611542) (lf 6494019600652427411464) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3547567) (lf 114362765934666) (lf 3547567) (lf 3547567))) (node (node (lf 954846693886673028) (lf 963853891597418520) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819284142) (lf 136347898544186) (lf 12819284142) (lf 12819284142)) (node (lf 134155788370116) (lf 720658413683654676) (lf 134155788370116) (lf 134155788370116)) (lf 136348502523915)) (node (node (lf 12013887651) (lf 7822338316140471222316) (lf 12013887651) (lf 12013887651)) (node (lf 127008023060679) (lf 109959619362888) (lf 127008023060679) (lf 127008023060679)) (node (lf 1666396739890462770) (lf 108861718052886) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1116991672695062580))) (node (node (node (lf 2483200005) (lf 112159515033676) (lf 2483200005) (lf 2483200005)) (node (lf 4228259887) (lf 8412679166894570913844) (lf 4228259887) (lf 4228259887)) (node (lf 15101206733) (lf 1103478676869480486) (lf 15101206733) (lf 15101206733)) (node (lf 3490073) (lf 114360350015526) (lf 3490073) (lf 3490073))) (node (node (lf 1695879) (lf 8412526029114077249560) (lf 1695879) (lf 1695879)) (node (lf 12819292311) (lf 1035927978309894198) (lf 12819292311) (lf 12819292311)) (node (lf 1826911) (lf 7674755336560062316552) (lf 1826911) (lf 1826911)) (lf 3490133)) (node (node (lf 963870386017198214) (lf 7527082324569524437036) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 13624713411) (lf 7896161332227578953792) (lf 13624713411) (lf 13624713411)) (node (lf 127008828350631) (lf 87970863185940) (lf 127008828350631) (lf 127008828350631)) (lf 1026904286984699928)) (node (node (lf 15369347237) (lf 8412679162496524402732) (lf 15369347237) (lf 15369347237)) (node (lf 44535120437257) (lf 1035940072937799756) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023543) (lf 6272640667264605274138) (lf 2023543) (lf 2023543)) (lf 963870384875814966))) (node (node (node (lf 319495) (lf 1035945571099918422) (lf 319495) (lf 319495)) (node (lf 1369121227842879504) (lf 918834384642457654) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430134419) (lf 16443326538) (lf 14430134419) (lf 14430134419)) (node (lf 3326247) (lf 130853293113386) (lf 3326247) (lf 3326247))) (node (node (lf 11879587985) (lf 7527136356769936703512) (lf 11879587985) (lf 11879587985)) (node (lf 1482905) (lf 1026930672914726970) (lf 1482905) (lf 1482905)) (node (lf 193520556818512) (lf 7453178237092054122508) (lf 193520556818512) (lf 193520556818512)) (lf 3457383)) (node (node (lf 10805780617) (lf 8486322023603420708908) (lf 10805780617) (lf 10805780617)) (node (lf 125907840311491) (lf 9150611986836148224064) (lf 125907840311491) (lf 125907840311491)) (node (lf 1621361843598295112) (lf 7453340371076686266388) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 918828891043889196)) (node (node (lf 15503646887) (lf 7084369478396991160372) (lf 15503646887) (lf 15503646887)) (node (lf 12175328513094859710474) (lf 116556689129556) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 16577650871) (lf 114359544709146) (lf 16577650871) (lf 16577650871)) (lf 117656804573242))) (node (node (node (lf 7379382255801213173892) (lf 125351439925255) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3691421747) (lf 9150449851752004452406) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 82472499068936) (lf 1761367) (lf 1761367)) (node (lf 3424567) (lf 8191264200311683235902) (lf 3424567) (lf 3424567))) (node (node (lf 7748434236364146507923) (lf 7896125281440327368728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 1026938369496236090) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 7010555458514021908492) (lf 15369789603) (lf 15369789603)) (lf 3424633)) (node (node (lf 123708011454617) (lf 7527136367765052981292) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412670172896167501956) (lf 954873080621727816) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13503516619794991923246) (lf 10738647062) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 98959939239947)) (node (node (lf 58827831861283) (lf 98963160514612) (lf 58827831861283) (lf 58827831861283)) (node (lf 990904631520952460) (lf 1035953265735155812) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1720444884026638398) (lf 111061412675658) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 954868683179196480))))) (node (node (node (node (node (lf 286725) (lf 105560230330379) (lf 286725) (lf 286725)) (node (lf 783720904639398026) (lf 7822284277342989189172) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 1117018060370149476) (lf 6376005711) (lf 6376005711)) (node (lf 3260675) (lf 7010510435711887654948) (lf 3260675) (lf 3260675))) (node (node (lf 614411) (lf 125352782102539) (lf 614411) (lf 614411)) (node (lf 3691405347) (lf 7822338321638029361206) (lf 3691405347) (lf 3691405347)) (node (lf 12618104422856248672278) (lf 10738532360) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3473723) (lf 12751536190) (lf 3473723) (lf 3473723))) (node (node (lf 3556974613) (lf 9150503878454858579992) (lf 3556974613) (lf 3556974613)) (node (lf 35738356211743) (lf 123152416636986) (lf 35738356211743) (lf 35738356211743)) (node (lf 7047258211) (lf 7453367388276404027404) (lf 7047258211) (lf 7047258211)) (lf 3187075)) (node (node (lf 1008911880453030032) (lf 864785693569187884) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 47834057990211) (lf 8412724213885960978504) (lf 47834057990211) (lf 47834057990211)) (node (lf 1949904) (lf 91269531746326) (lf 1949904) (lf 1949904)) (lf 918833289090400308))) (node (node (node (lf 1597579) (lf 109958276907019) (lf 1597579) (lf 1597579)) (node (lf 103915728511117) (lf 8412634130898297126964) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040845519) (lf 1103490770289606676) (lf 16040845519) (lf 16040845519)) (node (lf 3244303) (lf 7453250308979743342630) (lf 3244303) (lf 3244303))) (node (node (lf 253969) (lf 774702702684110872) (lf 253969) (lf 253969)) (node (lf 12148056213) (lf 963870382929657910) (lf 12148056213) (lf 12148056213)) (node (lf 122060556353738) (lf 7010555456314998652936) (lf 122060556353738) (lf 122060556353738)) (node (lf 3293511) (lf 130855843250256) (lf 3293511) (lf 3293511))) (node (node (lf 1237015) (lf 1026904285038542872) (lf 1237015) (lf 1237015)) (node (lf 12953575601) (lf 8486403099391829803072) (lf 12953575601) (lf 12953575601)) (node (lf 61029942616135) (lf 82473304375316) (lf 61029942616135) (lf 61029942616135)) (lf 819738704393715736)) (node (node (lf 55528894275589) (lf 918828889097732140) (lf 55528894275589) (lf 55528894275589)) (node (lf 8486466154191170060422) (lf 954875279644983372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2023651) (lf 909809595080851478) (lf 2023651) (lf 2023651)) (lf 100059450884107))) (node (node (node (lf 13221568645) (lf 1035944471588290644) (lf 13221568645) (lf 13221568645)) (node (lf 7449468967) (lf 1008905279691817012) (lf 7449468967) (lf 7449468967)) (node (lf 8265082710607389065360) (lf 1103492970789290026) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3473693) (lf 792726999885283370) (lf 3473693) (lf 3473693))) (node (node (lf 3288473613) (lf 7084369463003828371480) (lf 3288473613) (lf 3288473613)) (node (lf 1499317) (lf 918839882200645690) (lf 1499317) (lf 1499317)) (node (lf 69825364418639) (lf 122054918258696) (lf 69825364418639) (lf 69825364418639)) (lf 3490135)) (node (node (lf 153933305790472) (lf 8486313016404165951532) (lf 153933305790472) (lf 153933305790472)) (node (lf 15235342531) (lf 954868682575216704) (lf 15235342531) (lf 15235342531)) (node (lf 1108016365720846534) (lf 7453232284685629177876) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 83571944439832)) (node (node (lf 8412526040113556504708) (lf 1008900881645305900) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455614661) (lf 963886876946251860) (lf 114912455614661) (lf 114912455614661)) (node (lf 8523800679) (lf 7453250302382673575962) (lf 8523800679) (lf 8523800679)) (lf 1035927979182309430))) (node (node (node (lf 1630343) (lf 117656804900950) (lf 1630343) (lf 1630343)) (node (lf 1450159) (lf 1035927976698921014) (lf 1450159) (lf 1450159)) (node (lf 186922681647124) (lf 134705073422430) (lf 186922681647124) (lf 186922681647124)) (node (lf 3178801) (lf 114361021104176) (lf 3178801) (lf 3178801))) (node (node (lf 1543675923) (lf 8486367048604578218008) (lf 1543675923) (lf 1543675923)) (node (lf 16711688345) (lf 1008918473160097850) (lf 16711688345) (lf 16711688345)) (node (lf 123709958095056) (lf 7010501415318493364236) (lf 123709958095056) (lf 123709958095056)) (lf 3457387)) (node (node (lf 1812111373) (lf 900814488306401324) (lf 1812111373) (lf 1812111373)) (node (lf 117111478853765) (lf 105561572851776) (lf 117111478853765) (lf 117111478853765)) (node (lf 61030076604459) (lf 882786897804951572) (lf 61030076604459) (lf 61030076604459)) (lf 1026915282100977708)) (node (node (lf 1368229) (lf 8264961099116549947444) (lf 1368229) (lf 1368229)) (node (lf 44535388872717) (lf 9150611998930776129622) (lf 44535388872717) (lf 44535388872717)) (node (lf 25233924214) (lf 909820593955225642) (lf 25233924214) (lf 25233924214)) (lf 126453166161978)))) (node (node (node (node (lf 548899) (lf 105562445430848) (lf 548899) (lf 548899)) (node (lf 26941055131685) (lf 864790091615698996) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 1103473177297993736) (lf 6375989319) (lf 6375989319)) (node (lf 3547567) (lf 7010555471708161441828) (lf 3547567) (lf 3547567))) (node (node (lf 1663115) (lf 1117019159478976523) (lf 1663115) (lf 1663115)) (node (lf 12282388643) (lf 8486421108292781178934) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631495) (lf 7010501413119470108680) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244351) (lf 13154189380) (lf 3244351) (lf 3244351))) (node (node (lf 5704687637) (lf 8486457120597125791768) (lf 5704687637) (lf 5704687637)) (node (lf 34638576148511) (lf 125351439925306) (lf 34638576148511) (lf 34638576148511)) (node (lf 55531981545509) (lf 7674755338759085572108) (lf 55531981545509) (lf 55531981545509)) (lf 3383707)) (node (node (lf 3422871587) (lf 7896107278036934131756) (lf 3422871587) (lf 3422871587)) (node (lf 98531217785703672605851654) (lf 1026930673317609544) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1704112) (lf 96767089967126) (lf 1704112) (lf 1704112)) (lf 1008905281637974068))) (node (node (node (lf 7158066364012550996100) (lf 109960223506504) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 792728653582860428) (lf 7896161325630509187124) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750363153) (lf 16442900502) (lf 53331750363153) (lf 53331750363153)) (node (lf 3162391) (lf 104464745218086) (lf 3162391) (lf 3162391))) (node (node (lf 1187979) (lf 7895981166252251250712) (lf 1187979) (lf 1187979)) (node (lf 34638307581975) (lf 1008906379203444790) (lf 34638307581975) (lf 34638307581975)) (node (lf 122059885199514) (lf 7453340364479616499720) (lf 122059885199514) (lf 122059885199514)) (lf 3342667)) (node (node (lf 84023517546408279781031942) (lf 1035911485635477528) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115557105825) (lf 7822338327135587500096) (lf 106115557105825) (lf 106115557105825)) (node (lf 61029808136231) (lf 7453178241490100633620) (lf 61029808136231) (lf 61029808136231)) (lf 864774700667502616)) (node (node (lf 10773348927598900822020) (lf 8265096202707324796972) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535120453701) (lf 8486511192379956658252) (lf 44535120453701) (lf 44535120453701)) (node (lf 1859763) (lf 130851950936086) (lf 1859763) (lf 1859763)) (lf 864791193341919286))) (node (node (node (lf 11074183301) (lf 1117009263874179083) (lf 11074183301) (lf 11074183301)) (node (lf 12819226795) (lf 1026919679543509044) (lf 12819226795) (lf 12819226795)) (node (lf 5839151123) (lf 1103503966308384816) (lf 5839151123) (lf 5839151123)) (node (lf 3195173) (lf 7453376411968333201450) (lf 3195173) (lf 3195173))) (node (node (lf 9731940489) (lf 864774695634288664) (lf 9731940489) (lf 9731940489)) (node (lf 12953510041) (lf 1026926274868150330) (lf 12953510041) (lf 12953510041)) (node (lf 15101321431) (lf 6272559594774731063308) (lf 15101321431) (lf 15101321431)) (lf 3408225)) (node (node (lf 10268893333) (lf 819749694074175532) (lf 10268893333) (lf 10268893333)) (node (lf 55530505183301) (lf 963875881829974080) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108016365720617126) (lf 7010528441314304147476) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 819749693805658123)) (node (node (lf 10846928735012479320070) (lf 1026915281496997932) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114362699792580) (lf 8486529211176512684116) (lf 114362699792580) (lf 114362699792580)) (node (lf 7986798647) (lf 7453340374375221149722) (lf 7986798647) (lf 7986798647)) (lf 1116992772206690358))) (node (node (node (lf 9740205138888510980100) (lf 123154362876000) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1450157) (lf 7527136373262611120182) (lf 1450157) (lf 1450157)) (node (lf 117112149942421) (lf 7010393326728413020168) (lf 117112149942421) (lf 117112149942421)) (node (lf 3375413) (lf 7453367415764194721854) (lf 3375413) (lf 3375413))) (node (node (lf 10403094675) (lf 7896107267041817853976) (lf 10403094675) (lf 10403094675)) (node (lf 1414164371814629418) (lf 1117004865827602490) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123709823778976) (lf 7010510422517748121612) (lf 123709823778976) (lf 123709823778976)) (lf 3359091)) (node (node (lf 156132396138508) (lf 1008900880973905964) (lf 156132396138508) (lf 156132396138508)) (node (lf 125907840311429) (lf 8486421118188385828936) (lf 125907840311429) (lf 125907840311429)) (node (lf 876589) (lf 114359142055956) (lf 876589) (lf 876589)) (lf 1116987273641295883)) (node (node (lf 11879620745) (lf 9150404814656219037748) (lf 11879620745) (lf 11879620745)) (node (lf 114912724082829) (lf 1117010363385987158) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007229) (lf 909831589071503422) (lf 2007229) (lf 2007229)) (lf 136347495383051)))) (node (node (node (node (lf 1204357) (lf 1008916274136809479) (lf 1204357) (lf 1204357)) (node (lf 3020251173) (lf 7822320306140008218676) (lf 3020251173) (lf 3020251173)) (node (lf 14027448519) (lf 134699302060040) (lf 14027448519) (lf 14027448519)) (node (lf 3227913) (lf 7453367401470543560740) (lf 3227913) (lf 3227913))) (node (node (lf 81000834017446539126980612) (lf 126453166358630) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 169328347856932) (lf 8265096208204882935862) (lf 169328347856932) (lf 169328347856932)) (node (lf 1108007568553951430) (lf 7453232278088559411208) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3440961) (lf 122059079008326) (lf 3440961) (lf 3440961))) (node (node (lf 117110136316053) (lf 8412679151501408124952) (lf 117110136316053) (lf 117110136316053)) (node (lf 12886466742) (lf 126452293746746) (lf 12886466742) (lf 12886466742)) (node (lf 6778560549) (lf 9396092940) (lf 6778560549) (lf 6778560549)) (lf 3539327)) (node (node (lf 12013838499) (lf 900814490588217388) (lf 12013838499) (lf 12013838499)) (node (lf 127007083520195) (lf 9150620998433449492552) (lf 127007083520195) (lf 127007083520195)) (node (lf 811091) (lf 855766399552307222) (lf 811091) (lf 811091)) (lf 1035926877187244043))) (node (node (node (lf 4630585349) (lf 1026932871938015243) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 954862084163272756) (lf 1433647) (lf 1433647)) (node (lf 15101206735) (lf 134705073881182) (lf 15101206735) (lf 15101206735)) (node (lf 3326231) (lf 8191246172719034187814) (lf 3326231) (lf 3326231))) (node (node (lf 1433739) (lf 9150359763266782461976) (lf 1433739) (lf 1433739)) (node (lf 11437512780695877238806) (lf 9150611981338590085174) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305045) (lf 7453376393276635529224) (lf 15101305045) (lf 15101305045)) (lf 3375445)) (node (node (lf 819738705199775878) (lf 810742494819418156) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4765294659) (lf 918839884214009920) (lf 4765294659) (lf 4765294659)) (node (lf 108203214755541699262988326) (lf 891800697082265620) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 954846693215076376)) (node (node (lf 125906229436579) (lf 9150539918246993887276) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120453641) (lf 9150611993433217990732) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007269) (lf 10738679834) (lf 2007269) (lf 2007269)) (lf 954863182198259719))) (node (node (node (lf 1105927) (lf 1008923973335646294) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 98964503085108) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 16443277380) (lf 14295916691) (lf 14295916691)) (node (lf 3227943) (lf 111062083518506) (lf 3227943) (lf 3227943))) (node (node (lf 10805715081) (lf 1026904284635545624) (lf 10805715081) (lf 10805715081)) (node (lf 16711606425) (lf 918844280247222330) (lf 16711606425) (lf 16711606425)) (node (lf 1843297) (lf 7453160222693544607756) (lf 1843297) (lf 1843297)) (lf 3539297)) (node (node (lf 88520954912905) (lf 7822239236948668891180) (lf 88520954912905) (lf 88520954912905)) (node (lf 117111478853827) (lf 1008911878103760960) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500738633) (lf 7453277320681902964756) (lf 66527500738633) (lf 66527500738633)) (lf 900814492534374444)) (node (node (lf 88859811120685952352403462) (lf 94566456573996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114362699792520) (lf 1035944469642133588) (lf 114362699792520) (lf 114362699792520)) (node (lf 16712130743) (lf 7674755346455666966554) (lf 16712130743) (lf 16712130743)) (lf 105557411708939))) (node (node (node (lf 13490004101) (lf 1035953267681312868) (lf 13490004101) (lf 13490004101)) (node (lf 1450129) (lf 8412580088802280210486) (lf 1450129) (lf 1450129)) (node (lf 1098995421161226388) (lf 81372987424776) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3522869) (lf 108864402407486) (lf 3522869) (lf 3522869))) (node (node (lf 12013723795) (lf 900803495471939608) (lf 12013723795) (lf 12013723795)) (node (lf 12953559213) (lf 1117009263874179130) (lf 12953559213) (lf 12953559213)) (node (lf 7181492323) (lf 7453250294686092181516) (lf 7181492323) (lf 7181492323)) (lf 3252619)) (node (node (lf 4228112407) (lf 1116987273641410604) (lf 4228112407) (lf 4228112407)) (node (lf 8412634141899923931268) (lf 8412670170690432434248) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1957999) (lf 7453178242589612261398) (lf 1957999) (lf 1957999)) (lf 819754097288069172)) (node (node (lf 1400875) (lf 918833285130829876) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 9150612004428334268512) (lf 121510062301325) (lf 121510062301325)) (node (lf 1720444884563640414) (lf 13288865862) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 9329164346)))) (node (node (node (node (lf 1335431) (lf 1035937874518523976) (lf 1335431) (lf 1335431)) (node (lf 3288702989) (lf 8486403092794760036404) (lf 3288702989) (lf 3288702989)) (node (lf 14966972619) (lf 1103473178103300116) (lf 14966972619) (lf 14966972619)) (node (lf 3195149) (lf 114360215797796) (lf 3195149) (lf 3195149))) (node (node (lf 7527046280383705464964) (lf 136348502573176) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170917) (lf 954863185017077814) (lf 12148170917) (lf 12148170917)) (node (lf 1108007568553853078) (lf 7010528434717234380808) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3195205) (lf 122059347443786) (lf 3195205) (lf 3195205))) (node (node (lf 954862087250813074) (lf 8412724187497681911832) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1581121) (lf 7527172407557188288576) (lf 1581121) (lf 1581121)) (node (lf 134155788370084) (lf 6272568606372032331796) (lf 134155788370084) (lf 134155788370084)) (lf 774702701744422923)) (node (node (lf 15235113123) (lf 7896125292435443646508) (lf 15235113123) (lf 15235113123)) (node (lf 127008023044291) (lf 1117002667207360584) (lf 127008023044291) (lf 127008023044291)) (node (lf 2023669) (lf 8191246163922941165590) (lf 2023669) (lf 2023669)) (lf 1116991671687872523))) (node (node (node (lf 4630814725) (lf 1117004866834595916) (lf 4630814725) (lf 4630814725)) (node (lf 3154468903) (lf 963869283418030132) (lf 3154468903) (lf 3154468903)) (node (lf 14027432081) (lf 1103489671985922086) (lf 14027432081) (lf 14027432081)) (node (lf 3522841) (lf 122056931524646) (lf 3522841) (lf 3522841))) (node (node (lf 1695919) (lf 8486313005409049673752) (lf 1695919) (lf 1695919)) (node (lf 12282290327) (lf 1116992771199942710) (lf 12282290327) (lf 12282290327)) (node (lf 69825498701911) (lf 111059801817096) (lf 69825498701911) (lf 69825498701911)) (lf 3539285)) (node (node (lf 963870385950048390) (lf 7822230229749414133804) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 14161584323) (lf 8412670166292385923136) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941383) (lf 6272631656766815633428) (lf 135805726941383) (lf 135805726941383)) (lf 83569997447179)) (node (node (lf 15369412773) (lf 8486466138791496826924) (lf 15369412773) (lf 15369412773)) (node (lf 57729259970569) (lf 1117004865827848268) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523817079) (lf 7010510430214329516058) (lf 8523817079) (lf 8523817079)) (lf 1008906381149601846))) (node (node (node (lf 581639) (lf 1035945568885194763) (lf 581639) (lf 581639)) (node (lf 1369129474381430800) (lf 954863182198292534) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1728707) (lf 16443375696) (lf 1728707) (lf 1728707)) (node (lf 3162411) (lf 7453340386469849055280) (lf 3162411) (lf 3162411))) (node (node (lf 14027071633) (lf 7822284261949826400280) (lf 14027071633) (lf 14027071633)) (node (lf 2039989) (lf 1035937872303685690) (lf 2039989) (lf 2039989)) (node (lf 23623114832) (lf 765699906978791436) (lf 23623114832) (lf 23623114832)) (lf 3178857)) (node (node (lf 720660063086346376) (lf 819749697295401004) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 125908377182403) (lf 1026926276613275712) (lf 125908377182403) (lf 125908377182403)) (node (lf 7449960547) (lf 104463537258516) (lf 7449960547) (lf 7449960547)) (lf 918828887084204043)) (node (node (lf 127005875298467) (lf 7379517383576880857140) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893214411) (lf 8412724221582542372950) (lf 13893214411) (lf 13893214411)) (node (lf 1117028512710705334) (lf 909817295420342308) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 123154362794042))) (node (node (node (lf 1138699) (lf 125351439925259) (lf 1138699) (lf 1138699)) (node (lf 3959857203) (lf 7822320307239519846454) (lf 3959857203) (lf 3959857203)) (node (lf 52232641470487) (lf 7010456377123196321800) (lf 52232641470487) (lf 52232641470487)) (node (lf 3522871) (lf 909831585313407038) (lf 3522871) (lf 3522871))) (node (node (lf 1220629) (lf 8265060162915189489688) (lf 1220629) (lf 1220629)) (node (lf 35738356244535) (lf 117654858416186) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007363) (lf 7453277316283856453644) (lf 15504007363) (lf 15504007363)) (lf 3449251)) (node (node (lf 105563922038928) (lf 7822284272944942678060) (lf 105563922038928) (lf 105563922038928)) (node (lf 1630279) (lf 8265105225299742343240) (lf 1630279) (lf 1630279)) (node (lf 16040911055) (lf 87970997403670) (lf 16040911055) (lf 16040911055)) (lf 98965375107124)) (node (node (lf 90068884478223274941366282) (lf 1116991671687921716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 990906280989720716) (lf 9150621013826612281444) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3162371) (lf 13959954512) (lf 3162371) (lf 3162371)) (lf 954868679756480523))))) (node (node (node (node (node (lf 548869) (lf 1116998269764829248) (lf 548869) (lf 548869)) (node (lf 94569476931722) (lf 7896071253637961613364) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449747535) (lf 1117019159479009382) (lf 7449747535) (lf 7449747535)) (node (lf 3318163) (lf 7453250307880231714852) (lf 3318163) (lf 3318163))) (node (node (lf 1155211) (lf 126450951569419) (lf 1155211) (lf 1155211)) (node (lf 12282405043) (lf 7896125297933001785398) (lf 12282405043) (lf 12282405043)) (node (lf 12618104419007622332438) (lf 87970057879560) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3506491) (lf 108864805060676) (lf 3506491) (lf 3506491))) (node (node (lf 5704458261) (lf 918817895323631640) (lf 5704458261) (lf 5704458261)) (node (lf 69823350956087) (lf 1117015860944044090) (lf 69823350956087) (lf 69823350956087)) (node (lf 57731139264549) (lf 107761535320076) (lf 57731139264549) (lf 57731139264549)) (lf 3219847)) (node (node (lf 2617548835) (lf 864785694911365164) (lf 2617548835) (lf 2617548835)) (node (lf 56630151012419) (lf 8486511190180933402696) (lf 56630151012419) (lf 56630151012419)) (node (lf 1949872) (lf 7453250300183650320406) (lf 1949872) (lf 1949872)) (lf 954862086109429812))) (node (node (node (lf 1335443) (lf 1117002667811340360) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 918833287144243252) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 1103492969312894996) (lf 1712209) (lf 1712209)) (node (lf 3260687) (lf 7453277330577507614758) (lf 3260687) (lf 3260687))) (node (node (lf 385041) (lf 7084324427007554584600) (lf 385041) (lf 385041)) (node (lf 9002857884217955877012) (lf 963870384271835190) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122060556353690) (lf 96766150443016) (lf 122060556353690) (lf 122060556353690)) (node (lf 3457353) (lf 14899019870) (lf 3457353) (lf 3457353))) (node (node (lf 47832447000599) (lf 9150611964845915668504) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953575585) (lf 900825485704495168) (lf 12953575585) (lf 12953575585)) (node (lf 61029942616103) (lf 720660612706942996) (lf 61029942616103) (lf 61029942616103)) (lf 83572212318232)) (node (node (lf 10773132750418740527108) (lf 9150503889449974857772) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8486466157489772093574) (lf 8265105227498765598796) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2023635) (lf 114359276273686) (lf 2023635) (lf 2023635)) (lf 100064886734902))) (node (node (node (lf 10000375941) (lf 1035944469373550603) (lf 10000375941) (lf 10000375941)) (node (lf 12819243183) (lf 8486529193584326639668) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 16443064362) (lf 1728595) (lf 1728595)) (node (lf 3490077) (lf 7305766430581369323562) (lf 3490077) (lf 3490077))) (node (node (lf 3288473609) (lf 8412535036313332006936) (lf 3288473609) (lf 3288473609)) (node (lf 12282405017) (lf 954868679756480570) (lf 12282405017) (lf 12282405017)) (node (lf 69825364418591) (lf 9127657480) (lf 69825364418591) (lf 69825364418591)) (lf 3318163)) (node (node (lf 153933305774088) (lf 810742498040643628) (lf 153933305774088) (lf 153933305774088)) (node (lf 15235375299) (lf 8412679173491640680512) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846502) (lf 91269397528596) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 83572212875288)) (node (node (lf 1368103) (lf 8486529189186280128556) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 8412724220483030745172) (lf 110514274869385) (lf 110514274869385)) (node (lf 8523800663) (lf 93468823470106) (lf 8523800663) (lf 8523800663)) (lf 100062672109575))) (node (node (node (lf 1122313) (lf 1026943869403299936) (lf 1122313) (lf 1122313)) (node (lf 12953460911) (lf 100062672142390) (lf 12953460911) (lf 12953460911)) (node (lf 1531270608053633044) (lf 6051162634893771505672) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211569) (lf 11812012080) (lf 3211569) (lf 3211569))) (node (node (lf 1812111379) (lf 864774698452910104) (lf 1812111379) (lf 1812111379)) (node (lf 2039961) (lf 1026932871938015290) (lf 2039961) (lf 2039961)) (node (lf 123709958095008) (lf 7453223273088327909388) (lf 123709958095008) (lf 123709958095008)) (lf 3285391)) (node (node (lf 156132396138508) (lf 918828887084318764) (lf 156132396138508) (lf 156132396138508)) (node (lf 125907571875973) (lf 1116998269160849472) (lf 125907571875973) (lf 125907571875973)) (node (lf 13355938164155175485482) (lf 7453376399873705295892) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 1026915279751708683)) (node (node (lf 1450151) (lf 8412535051706494795828) (lf 1450151) (lf 1450151)) (node (lf 5436448781) (lf 1026938371241181270) (lf 5436448781) (lf 5436448781)) (node (lf 25233924200) (lf 11409817642) (lf 25233924200) (lf 25233924200)) (lf 7114014731)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918844284206678088) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 9150449850652492824628) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 1103490769484300296) (lf 7449731143) (lf 7449731143)) (node (lf 3383707) (lf 96768029491236) (lf 3383707) (lf 3383707))) (node (node (lf 1155085) (lf 1117019160754192486) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 918834386655871030) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 6272640657369000624136) (lf 118211661586583) (lf 118211661586583)) (node (lf 3350935) (lf 111063962566726) (lf 3350935) (lf 3350935))) (node (node (lf 117108257235091) (lf 954846691000483864) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823216705591) (lf 1117018059967332410) (lf 69823216705591) (lf 69823216705591)) (node (lf 7047258181) (lf 111060070252556) (lf 7047258181) (lf 7047258181)) (lf 3408255)) (node (node (lf 6644097059) (lf 8265042159511796252716) (lf 6644097059) (lf 6644097059)) (node (lf 98531217821735768226848774) (lf 9150611991234194735176) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 974947) (lf 7305766419586253045782) (lf 974947) (lf 974947)) (lf 1026919677798285319))) (node (node (node (lf 872488965) (lf 109959619084299) (lf 872488965) (lf 872488965)) (node (lf 846773498580123788) (lf 8265096207105371308084) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12396576851988690042896) (lf 1103492969715548186) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3227927) (lf 107763280150566) (lf 3227927) (lf 3227927))) (node (node (lf 1187975) (lf 8412490000317058220056) (lf 1187975) (lf 1187975)) (node (lf 11437260579116744491030) (lf 1008906380545622070) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1843421) (lf 104462731952136) (lf 1843421) (lf 1843421)) (lf 3539277)) (node (node (lf 118207768879251) (lf 1116976278525526040) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953460897) (lf 7896125303430559924288) (lf 12953460897) (lf 12953460897)) (node (lf 65427854647335) (lf 747685509006147604) (lf 65427854647335) (lf 65427854647335)) (lf 900803497418096664)) (node (node (lf 11611185315) (lf 8412670155297269645356) (lf 11611185315) (lf 11611185315)) (node (lf 57729259987013) (lf 1008918473831350348) (lf 57729259987013) (lf 57729259987013)) (node (lf 1728691) (lf 765699907918315546) (lf 1728691) (lf 1728691)) (lf 900819990092513334))) (node (node (node (lf 13221666949) (lf 1117009265149542484) (lf 13221666949) (lf 13221666949)) (node (lf 16040452267) (lf 1035926877456089140) (lf 16040452267) (lf 16040452267)) (node (lf 14430150867) (lf 134701986414640) (lf 14430150867) (lf 14430150867)) (node (lf 3227941) (lf 108863060230186) (lf 3227941) (lf 3227941))) (node (node (lf 10805715085) (lf 900803493190123544) (lf 10805715085) (lf 10805715085)) (node (lf 16711688375) (lf 1035933474257109050) (lf 16711688375) (lf 16711688375)) (node (lf 15101321423) (lf 7010429357724455305228) (lf 15101321423) (lf 15101321423)) (lf 3440993)) (node (node (lf 88520954929289) (lf 7084369473998944649260) (lf 88520954929289) (lf 88520954929289)) (node (lf 55531042054213) (lf 8412724209487914467392) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755045) (lf 7453250299084138692628) (lf 66527500755045) (lf 66527500755045)) (lf 819749699509993516)) (node (node (lf 10847144907794593103878) (lf 1035922479409578028) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 936859236700815496) (lf 1026937270387376212) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7986667575) (lf 7453367395972985421850) (lf 7986667575) (lf 7986667575)) (lf 1116992772475125814))) (node (node (node (lf 9740205143286557491204) (lf 1117015861950873696) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12953460909) (lf 7822284278442500816950) (lf 12953460909) (lf 12953460909)) (node (lf 121510330671253) (lf 7453115184498247565320) (lf 121510330671253) (lf 121510330671253)) (node (lf 3391797) (lf 107764890763326) (lf 3391797) (lf 3391797))) (node (node (lf 12013707411) (lf 8265042148516679974936) (lf 12013707411) (lf 12013707411)) (node (lf 1414164371814629402) (lf 112158642372666) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1859683) (lf 7453232280287582666764) (lf 1859683) (lf 1859683)) (lf 3391859)) (node (node (lf 19059081228) (lf 1026915279751823404) (lf 19059081228) (lf 19059081228)) (node (lf 125908377182341) (lf 918844282260521032) (lf 125908377182341) (lf 125908377182341)) (node (lf 827469) (lf 122055723565076) (lf 827469) (lf 827469)) (lf 1116987274916986924)) (node (node (lf 1351817) (lf 819754096684089396) (lf 1351817) (lf 1351817)) (node (lf 112713566560397) (lf 117656200757334) (lf 112713566560397) (lf 112713566560397)) (node (lf 1810621) (lf 12751994942) (lf 1810621) (lf 1810621)) (lf 136348770959418)))) (node (node (node (node (lf 1335429) (lf 1008916276754251848) (lf 1335429) (lf 1335429)) (node (lf 3020251149) (lf 7896107282434980642868) (lf 3020251149) (lf 3020251149)) (node (lf 14966989007) (lf 16442818572) (lf 14966989007) (lf 14966989007)) (node (lf 3293449) (lf 7453376408669798318116) (lf 3293449) (lf 3293449))) (node (node (lf 112711552835717) (lf 136347495776267) (lf 112711552835717) (lf 112711552835717)) (node (lf 169328347856916) (lf 8412670160794827784246) (lf 169328347856916) (lf 169328347856916)) (node (lf 999917328870719638) (lf 91268592222216) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3506497) (lf 13288407110) (lf 3506497) (lf 3506497))) (node (node (lf 117110136283269) (lf 8486466127796380549144) (lf 117110136283269) (lf 117110136283269)) (node (lf 12886466734) (lf 136347495776314) (lf 12886466734) (lf 12886466734)) (node (lf 13134550210374361710628) (lf 130851279847436) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 126452897726475)) (node (node (lf 15235063971) (lf 9150485875051465343020) (lf 15235063971) (lf 15235063971)) (node (lf 118211393167559) (lf 1035937873914544200) (lf 118211393167559) (lf 118211393167559)) (node (lf 811059) (lf 107762206408726) (lf 811059) (lf 811059)) (lf 98965107064884))) (node (node (node (lf 1409392645) (lf 1035940073541779532) (lf 1409392645) (lf 1409392645)) (node (lf 3288719403) (lf 9150539922645040398388) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556937) (lf 16442982504) (lf 123709085556937) (lf 123709085556937)) (node (lf 3408153) (lf 111061815083046) (lf 3408153) (lf 3408153))) (node (node (lf 1695883) (lf 774702707247513624) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503480342) (lf 1026920779055136822) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101305037) (lf 108860778528776) (lf 15101305037) (lf 15101305037)) (lf 3391829)) (node (node (lf 963853893275631750) (lf 7084360466799689891884) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 5033746499) (lf 9150503900445091135552) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526599) (lf 909815095591780372) (lf 131407143526599) (lf 131407143526599)) (lf 963853892201398296)) (node (node (lf 12148121765) (lf 954857687458938924) (lf 12148121765) (lf 12148121765)) (node (lf 57729259986953) (lf 1026932873683042380) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007253) (lf 6272631660065350516762) (lf 2007253) (lf 2007253)) (lf 954863185621057590))) (node (node (node (lf 73735) (lf 1026938369496236039) (lf 73735) (lf 73735)) (node (lf 11215908654132681342992) (lf 1116991672091082804) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1761491) (lf 1103503967650562116) (lf 1761491) (lf 1761491)) (node (lf 3260711) (lf 909820590197129258) (lf 3260711) (lf 3260711))) (node (node (lf 11879456905) (lf 83569997725720) (lf 11879456905) (lf 11879456905)) (node (lf 1581237) (lf 954873077803057210) (lf 1581237) (lf 1581237)) (node (lf 193520556818512) (lf 82472767504396) (lf 193520556818512) (lf 193520556818512)) (lf 3391845)) (node (node (lf 10805780629) (lf 7896026213243641315372) (lf 10805780629) (lf 10805780629)) (node (lf 125907571876035) (lf 8486529200181396406336) (lf 125907571876035) (lf 125907571876035)) (node (lf 1621353597059760200) (lf 96766955749396) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 900814488306286603)) (node (node (lf 15503515811) (lf 1116987274044571692) (lf 15503515811) (lf 15503515811)) (node (lf 114362699776136) (lf 1035944470984310868) (lf 114362699776136) (lf 114362699776136)) (node (lf 16577781975) (lf 111061009776666) (lf 16577781975) (lf 16577781975)) (lf 105562444922938))) (node (node (node (lf 13490069641) (lf 1035953265466703883) (lf 13490069641) (lf 13490069641)) (node (lf 12953460881) (lf 8486367065097252634678) (lf 12953460881) (lf 12953460881)) (node (lf 9003002017000365523092) (lf 7010438362724686807048) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3359031) (lf 7674755366246876266558) (lf 3359031) (lf 3359031))) (node (node (lf 14161207443) (lf 900803496814116888) (lf 14161207443) (lf 14161207443)) (node (lf 12685058221) (lf 116556688949306) (lf 12685058221) (lf 12685058221)) (node (lf 15504023779) (lf 93467883945996) (lf 15504023779) (lf 15504023779)) (lf 3375481)) (node (node (lf 6375596055) (lf 94566456180780) (lf 6375596055) (lf 6375596055)) (node (lf 8412670170696942895236) (lf 8486457146985404858440) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826438324327) (lf 855771900197453846) (lf 69826438324327) (lf 69826438324327)) (lf 819754091852234763)) (node (node (lf 58827831877675) (lf 1008905279020417076) (lf 58827831877675) (lf 58827831877675)) (node (lf 990906280989769924) (lf 1026943868799320160) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1720444884563640382) (lf 936859783905542218) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 900825487650652224)))) (node (node (node (node (lf 1597575) (lf 1035937872303685643) (lf 1597575) (lf 1597575)) (node (lf 3020201997) (lf 900818888634728500) (lf 3020201997) (lf 3020201997)) (node (lf 16040714443) (lf 1103475377126588436) (lf 16040714443) (lf 16040714443)) (node (lf 3244301) (lf 11006705700) (lf 3244301) (lf 3244301))) (node (node (lf 918828891648401546) (lf 136348771008632) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12148170901) (lf 8265105215404137693238) (lf 12148170901) (lf 12148170901)) (node (lf 9076798001593970114710) (lf 7231889363602151653384) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162439) (lf 13556842570) (lf 3162439) (lf 3162439))) (node (node (lf 7822230218758660702340) (lf 8486511163792654336024) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 175926223028272) (lf 7822320312737077985344) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099004218327990436) (lf 7010438369321756573716) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 774702708119928856)) (node (node (lf 1351717) (lf 8265060173910305767468) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 8412670172889455689804) (lf 127008023109831) (lf 127008023109831)) (node (lf 2007267) (lf 891795196571336726) (lf 2007267) (lf 2007267)) (lf 1116991672963498036))) (node (node (node (lf 9463472261) (lf 1117004867103031372) (lf 9463472261) (lf 9463472261)) (node (lf 4228243499) (lf 963869284760207412) (lf 4228243499) (lf 4228243499)) (node (lf 15101206729) (lf 1103490771497566246) (lf 15101206729) (lf 15101206729)) (node (lf 3375389) (lf 11140923430) (lf 3375389) (lf 3375389))) (node (node (lf 927837190414745734) (lf 810731502924365848) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 105015642841239) (lf 100064014712886) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690001951) (lf 8191264170624869285896) (lf 53332690001951) (lf 53332690001951)) (lf 3359063)) (node (node (lf 1253401) (lf 7896017206044386557996) (lf 1253401) (lf 1253401)) (node (lf 15235326147) (lf 8486457142587358347328) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941351) (lf 90169885884436) (lf 135805726941351) (lf 135805726941351)) (lf 83572212711448)) (node (node (lf 15369281669) (lf 963864885371519020) (lf 15369281669) (lf 15369281669)) (node (lf 57729796874249) (lf 112158642618444) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121147495) (lf 7453232287984164061210) (lf 8121147495) (lf 8121147495)) (lf 1026920777309929479))) (node (node (node (lf 1122439) (lf 117657073172566) (lf 1122439) (lf 1122439)) (node (lf 1369129474381414416) (lf 963870381587251254) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1728659) (lf 16443490398) (lf 1728659) (lf 1728659)) (node (lf 3195179) (lf 107763951239216) (lf 3195179) (lf 3195179))) (node (node (lf 14027202705) (lf 7896071238244798824472) (lf 14027202705) (lf 14027202705)) (node (lf 16711590041) (lf 109958276907066) (lf 16711590041) (lf 16711590041)) (node (lf 123710025212113) (lf 855771899526365196) (lf 123710025212113) (lf 123710025212113)) (lf 3309929)) (node (node (lf 1269787) (lf 9150404810258172526636) (lf 1269787) (lf 1269787)) (node (lf 117111747322053) (lf 1035933474525855808) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449960491) (lf 7305793440084505690132) (lf 7449960491) (lf 7449960491)) (lf 918828891312324652)) (node (node (lf 127005875364007) (lf 7527091336166825705524) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980291) (lf 1008923972731666518) (lf 13758980291) (lf 13758980291)) (node (lf 2039929) (lf 11007164452) (lf 2039929) (lf 2039929)) (lf 123154631229498))) (node (node (node (lf 106507) (lf 1117018060974129252) (lf 106507) (lf 106507)) (node (lf 3557187619) (lf 8412616117599299239990) (lf 3557187619) (lf 3557187619)) (node (lf 47834326425623) (lf 7305604282303086018568) (lf 47834326425623) (lf 47834326425623)) (node (lf 3359035) (lf 8781560010671462629438) (lf 3359035) (lf 3359035))) (node (node (lf 1677893651) (lf 8412634115505134338072) (lf 1677893651) (lf 1677893651)) (node (lf 35738356244527) (lf 117656200593466) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007331) (lf 96766418878476) (lf 15504007331) (lf 15504007331)) (lf 3473785)) (node (node (lf 123156108083344) (lf 7896071249239915102252) (lf 123156108083344) (lf 123156108083344)) (node (lf 56629748359235) (lf 8412679177889687191624) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040911023) (lf 7453223278585886048278) (lf 16040911023) (lf 16040911023)) (lf 864790088797028363)) (node (node (lf 90068884532267570048622602) (lf 98964502691892) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695823) (lf 1035953267077333092) (lf 1695823) (lf 1695823)) (node (lf 3187075) (lf 14899478622) (lf 3187075) (lf 3187075)) (lf 963875882433953856))))))
set_option maxRecDepth 524288 in
private def p25222 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xab46d14fa98486016c8008c811b9237146ba80c70106062c0ba8f49000636cc32a81410dea34b43308f93041607f27bbcf771f5238dc1568ff91ae93ea67bb8fa91eee400471b500380ca0ea2800c24300b6020472a82eb03163ffe10086610dea19547a44f779c5639746e68e49195a340c11c80810316031c1078f769f5336fc6e48cdb1b8a016c121807f041e3ea27fec4d31ff7115c2554ff98102090c1568d8b18f2361c66a80c705d6062c1078f5d04011a36121805b02e60c447a486550dea1a32356c68f0d593fde21c83f69feb00a41bc4ff380c60af409a4ff180560de27f7c39b09353e1e7c38200838701140e14fed849e16027f5c0cb0cc93fa602d81ce9fcf07bc11540df81be105405f4fe5882e02fa30dc61b01293f8e06b82610c0d3f8621f858c9e570ab47a4469f8d3e1842310c0ab1e5618827efc265017d3f760a8817c84bf185437a866904bd3f6e11e8f488d571a8438386aa8d47036c05f462581b61892138c271017d1896197817c800f02ac31086250e0a1bd430886a3000e0e2a7ecc4270b193f5e21d858c800f001c0364fd5855a000a7e9c02f01293f467c186609f9f03442c6462b8c5602aa7e6c0ab0c421c14308806c9f9718840554fc98416096a314c629039d3f1e0ab811a9e9f15d42c346ef8e121bbc2cd400b80ae002a188c2eb0621196619c83a08c67015c038400b806601aa001c05700061b1c32c81cd001600147a7400380ae185c31980029f8b091c18d4f51801e02ac7a886009ea7022c7a94fc38492160230dc61b01553f0631180aa9f7f09242c2424b8116092a7decfb30645187e7c1861e9f7703a40944fb9848e0c5a7dbc301063d3ed638786818e121a02373c08701a2088c3734fb38df61a52125c199049608227d8c105021a243a305c60b0d753ebe77684d89f5b16f42f14f139eb6198233fcf130cfd1bee37e86fa9f571b1436987128d6f1c2435b4fa184fa0a5a7cfc31d1f423e7c58c4fa983163dc67b88f489f4f3e845684fa5819e05f27d1ca671f433e8417e830f16c93e8655f830114f13e7e1838a669f3b3cc414a4f9b8b8e12f42fc4f9984fa0a527cbc31b04a6091c2c34f9585060c3c1774f93819e3d127c8c419017d3e3e06686069f1b09542c34f8b82b60c9c7c4c0d502f93e0613e8f809f0f02ac7a8865e8cbb1c1432e4f858dea19527c1c6f50c293dd602d8f749f030a5478582ee9eff1c3433f4f7d852a3dee79885e29ef308347bbc1fd1ebb197c7ae825a9db7010476d4f75806201aa385cf330bc51876383861c8c1f183c38585f89ee7020c02d818b1ec63dc60fe86531edf1c1c32f4f5980b63d8a30dc6210e0a186a328c0c50432096a303c087007e02622ffc6510cb217fc30386110d4a3d627b6c62501553d667ac806c9ed71bd43514f698ca23d8a7b3c6590d8e1a927b2c66b04b53d8e0c581ce9ec30cdc24083908ccb02ac31085ff0cca096a001c06b000604a27afc61d1ebb1c1c33346278c4e02aa7adc6f50c5d189e3138197025119ae303866a9eb3001c1c64f45810e3d12316c7050c593d367a686509eaf05c40944f558e0a19427a9c19304111a7e382869e9ea31c1c31146e78092026232bc0eb026918c631886e70cad3d3e094806b0c5a3d3638286109e97181c32c46298cb202ac30386289e93062c0e64f4784ae02ac33287050c413d1602380989e873adc2f04ebb8b7a3aea33ec5b706be12e4238460d8c1a19f2785cf0b0cfd3d062328f3f8d761794305c60b0e013cf67968f149e6b16f479a8f2d9e5a1c2a79dc4271e7309cc2c64f378d7609f43058673052d3cd62de85f89dff3bfc33f4f33852e3cc637c866f8e1219ba797c6f90bc93cb630786f70bc93cae2ff86b1085d3ca622484649e4f172c1c184829e4b109c2c54f238baa3bf2790c70b0c1e19b414b4f1f8bb63bf278ec599052d3c6e2de85e49e33065401646b989b2112436786b908c93c5e368860b0d2e0c8278ac5c90bf13c4e307869106413c4619082b31e1f1a4433bc70d0ced19c635b87090d99182633883210c121a52786c70b1e171c343364f09884e1612783c27b052d3c1603c83d49e0712cc2f84f01824e0aca378c6f10b351ae637e86b88c77182c31d4eff8e1a1bda77ec5b30bd13bee304867b05653be635a86bf8e1a1afa77bcef50b6109de37e867084cf09dc13380be9deb009c01485009de7067412782049de3092c1024eef89ae3bb637d86fd0d9d146e2da851a9dd7172418382b09dd311242314ee7802a00a41b9448d8922123407d42a1854203bc08c4ee581d60462771ccc3076632da000c005000208e40e78ee184b6194438286649dbf0bd42f84edd816605fa76dc05f01aa055403d41978dce18c20cac195032e16c224bc5d7092e019420d83a29db3019420d83a09daf0a9408c4ed580ca17a42e885d307513b4e06a814f02f93b462c2858d04923b3e21280be9d9b16942d584989d9703540a7817e9d93055c15281229d8f12dc1fe449d893a169c24b4ec589c617c2761c5b9037a1482760c499092e175c75fc41500ca0f1419c83a28387017c06c83cb00f506d60e181b500591b5e38486d69d7b12dc2f84ebb8bc63ae62fb8eb78dee3ad6386870a9d6717042f24eb18b861792757c45308aa00b2756c28305fa0bb2755c199049607821e0c3830781) (q (ReplayFast.packedGroup 6 0x15c036406b80ae01aa037c05700dd073602d81cc812b01fc04a41fd810607f21c6c05d07190e2e02e838a872301741c8438f80ba0e3a0e8c05b03a1075602d81d483a7016c0e9412d80b204b2095c059025504a602c812887b302141ec43db810a0f6a100c083040108a62d982288da305447f946c98dfa1bc2361c6fd0d8519ee37e867a8c731bf431c46418e121902301c6f50c05193e37a864e8d371c147e545fd8e0a17f234cc69b0d311a2634d86888ceb1a6c33a46498d36192231ec69b0c791b1e36986d08d8b1b4c36246bb8da61aea354c6d30d51191e36986468d671bac37246a78dd61b6a34ec6eb0d4d181638686048d1f1a3c37446678d1e1b8232fc68f0d91195634786b28c9b1b1c36f46018e0e1802311c7070d391856383864c8b371bcc2cd46058dda166a007c605001d180e301800e8c03180400745fd8bfa003a290c05b1fb5147e07480591ead14767cf8fa688f3022c779447781163bc2150c04d0541028604380a0813b021c04e44758b6a1472153c5b9054d0f8604683e083c3018c0f0420981160822102c08b0409081e045820688e716dc23943a380ca0e8a09dc061027504f6030813c80f7017c03d409b810e026a04cc0870131027e043809e8273018409c413780c204da238c5b50a410ea62da851e874f16dc23c43a58b6e11d21d0c5b708e10c462db847682c702240b1425780ca0e920ffc065074d055603283a0829f174477e413586823b6207fc0631d5502ae1298f90806f39e40aa8037029e02ac6e48cfd03fe37a4071c06101c502ae0558db31bc23954040823b05d6062c100865f0e0e199c64180c71a1e083c12d40ab9caa054c11d8061010602ac6968dbf1902336c018805b0316031c10781fd0cc2197c37a87070c2a195433385e91e92095c09f80ff060a04d401483108157054c03083a90156038e0a88134815708ec04182eb0316080432f87070c46198437a86550c2a180c02d81730052038c32b80c701563d8c1ff852318e60594018800f00da0e1c1d583a31a1131ce29183ff19a200bc007806d070e0eac1d18d668caf31cc0b28c6e875333bc0b28d4482a701840a48656829f05540a78dc91c8237a40308151026a00540758152829f05541d4814f1bc9309e075868b80c204d20a7c151188a018409a8015029d0ea601b81550752309c6f08db300c21a2c0a68d36984f37846d980610d16195c69b468b8476020c0c582eb0402197c38386230cc21bd432a86150c0605cc02d80e71906031c01880ab1ec6003c03683ff0a460ccc1bf83ab074637ca1d4c15502a20ea22f4c0c71ee90ea60308135002a03ac0a98c2f029d0c460c5805b0106198432f86f50e0e180c30a86550c46003c0368f6301560dfc1d5852307fe0e8c6e8414f819e021c04c817d029e0bd41154153819e021c175809b013205fc0be84b705ea17c42dc85b7184e3ec44fd414f819e021c04d809902fe089c75e403782aa00dc6e4815319fa07fc6f48061029e04d20ffc0eb02ca35520a9c3111bd100de0aa81ff02a6371401b8de4839f0bdc115403782e6020411d806101aa053c09a801501c603ac03d831119ea353c01b80c501aa07bc7038e57030e0864795805b04ae3d1c33486f50c06193c32a800f0356073c1c385131c9a0f1c72542298ba617a20a9c2290752054c6d9462f81d6181e67081651a6d054e0c58153041e08340f78ce682a7054c11d808305d6080433086f50c9e33840b28607008234da303cce102ca34dc075811905260a946ee8039034d0ea6303818b010608ec0f78db9041a0ea40fe46078316020c11d82eb040203340c5860704160ea632f87070cce198437a8655007e033402d823b00c2054c03d81cf0752032c6fb8dfb079214a46f943a98476096a114c18b010608ec03080d5029e04d407583110452336c062820f03fa197c38386671ed108a60a7818b010608ec17582010cbe3b4c3838667063a07bc19582d704520ea4107820d19cd0ea612b88a5126a03140828cd086230354769860705ea3f9a0ffcdbf1bc201840a78135004200540758d4503fe059467741ff81aa31047698ecb0c0e026c17a8ebc82ab0ea40aa8e2b1cba39246e68ded010207fc68182390102062c10781fd0cbe1c1c3338e2483ff035411c805f007e07bc0ad81ff1c2601ec73e80cb041a39dc7b983c90a5239ca0ffc18b047207bc7bc8e1282ab05546e48e271c82362c040817305d6090c0c582ad0402198432f86f50e0e18bc3458659062204fc18e8f891bd1055611d8da502aa07fc6c38cf5055a3b840f78e069dc3031402d818704323b840e641ff8476020c0c581ff1aea335417582010cbe1c1c333820f1c4b031412d41ff855a062c041805b047607fc66d820f1ee107fe156818b0106016c11d82eb1ffd055611d8e251b7e33bc04182eb018a083c0ff865f0e0e199c0b28de11a8a03540aa8f6984ae3cae18e817c9b4b38dc72a823b1b4a35d4156818b0106016c7a486550dea19840fe820d03de36e26d2c18b0106016c11d82eb0402198432f86f50e0e19543338f6901963cac0c5805b007e033411d805f1b4235e40ad807b1b4a0f240e785291b313da611d80cd1f92181a32cc17300b60ab47dd43a99eee39e2038c05b00e20ea430885230e0a3da2038c06b00e200d41d586591cd93dde71b8f771f52) (ReplayFast.packedGroup 6 0x29c0608e37006e028c07381531bee07ac6ee80330665054e1948dc881cf028c00181ed019238dc0c580a7018200dc0738ded05d608043308f5b0c9e19646bc80eb029a011c37380990232377410582930066069a073c18b1f26082c11281fd0cc23d6c7c285210552054c073832f02ae06046aa8ec481cf39dc32c8da08147000c0f68e37006e028c06480a701ce34dc6fb80310667091c1928dfb0666021c1db80df1be50cce6f4806e81cf030407341498de20dca073c32902fa0ca412382d10625028e00181ed019238dc0c580a3014e016c0a48ded1a6e37dc17580e7006208043308f831f0a180c199806f1eb20eac1bf8523070237ca0a4c00303da38dc0a48036865b0cb42f84149818201c406080a701920d4c051814901ce00c41c38d91070a062c05180a5014e016c73e838f0032012c73683bd00de18443168f550bfa04ac7ac833508f6148c6738e72871f029c06080990136082c1f986e90a2639b21c3c18b00b60bac10086611f063d6c7c2860300de19647ac833307560dfc2918d99070310541d141499ab605246914353831639dc17582010cc23d6c32c80711b4107b60f68036861b113c1d041ed83e232f20a4c2ad18e5000e0018e548017061c0058f4d0399027e1c781d0800738dc01b8149013e000a0b9c421200505860688f44813f027c3088f550a420aa47e2409f801607ac70d4003829238dc01b80031b9a027c0b981ed02c218420f6ceab19b506b6270818482e7052400180371c6e027c66d823d031607b40fe821303d636e20b0c23d03163d5432e8521061a080204fc0d1047a062c3738db90dfa002c1058613013e026430a862307c6011c0258d2d1b9e37640198513077a06b408683528007052471b80370006034406d8ded197e08f40c582eb03da08020a5c04d01d60a940a6811880e30cbc7ee4003829238dc11e818b006e000c0b9814b1a0600bc038414b82e632fc11e818b02963e4c6ad803100e301ac308865d02c20802001c0371c6e0524001823d031601c40f6820105d6340c017806b0c223d5429082a902ca356c0a98dec83db08f4041805b0cc23dbc7c18f851f8201ac3198f5907fe00d401783ab0702148c6828d671a1101c601b8e370292000c0f6823d029601c46f642239e1e0c7a038c08700c208f40c5808300b63e4c6ad80e7006201ac3088f550d3617f47ac83ff06660e1c05f8e73049201c473f8491082239ea0f6c23d0316020c02d82eb040219847b786e71f063e147e0800b00d618cc7ac83ff006a0eac1c085231c2a359c70b4003847a062c0018d9105d608043308f83001601ac6bf802f03d9000e11e840f00060ab40748223070b07ac7094223847a000c156818b0106016c019800b0c2218b47aa869b0bfa04ac7ac83ff066611ec1c28523200639ca0f6c6e719a9052e10582230dfa384a0a4ce37006e05240a581ed03e2100c63c83251fba320a201c40319060c946e4865688070c946418171048e101c0438c11048e0ffc20180bf1976004467e82250131101e11e818b0106016c7b68f850dd5052601b814903db035c06d8c82829300dc0a4814b83e232020a4ce37006e101c0a4808f047a062c3038c831bda010417582010cc23d6c32786591af218bc0a581ed0232377414980390426069a0a4c08f047a062c0f88cad0cae0bac10086611eb619641978c79029205f2203c4071c6e08f40c5808300b633046568c6f05d605cc04382010cc23dbc7ad8fc10cb20ffc63c8d0d80c202fa660c1f1006d103e0b981711b21101e71b8037080e320c65f8249047a062c041805b19823f8c6818d110c0e0bac02082010cc23dbc7ad8fc10cb2103c66a8d0902960f2403d4cc1849208f40c5805b1fc63b2c6864cbf82e637b2203c037049208f40c5808300b60cbc0c1840709c23b3c6568cc1197e0bac0b984111f0d3b3e0ad817c880f05f401b824901063b3c7658fe3195a101c6604ecf82b632ea765c0831a063444203c2eb02e6101c7c34ec981863aae017806a817b02f422246e9831207f437481aa9d43113c33e4e9d81d604f273cc05106e502ae03080aa9cbb094c767438f9ece0e3a725c42102a9390675084111d39389e13e82ec9c4b10540aa41d5852a19bc349831e832f18c40ea400f832e003a1fac0d307ea026a6f4cdbf0c21378619c83728e1b00ac1ba40379cc600dc72a440387fe100c2038cb5198201943864dd78672400a6e4c15702f936fe0c58f550dd70734108c2a9062500de71b8037018e08443754da5897217c26c5c06d1e9a14826b3c339074535562dc85b305d13516302866c806f37e401b8cbc99fb3b140c14cef89c2060a668ccd11d8a0612673c415200500de7c5803699c310e42c64cd18092033c113809898e71484318851e8e1b094c05f46eb831608dc375470981a60fcc04e470786720dda382cf650c2d1bf60c4803303fa3f4403546f58d320c82379c4b703051bc619f833d0b611bb633b866c8dd73d740fe46e98c9e1982372c6c709ad08fe06e8444806f38dc01b82a9047e395471b80371cf20aa40c582390a42194c7b7820105d6375a11fce5d1b92390411f82eb031608043308f850399074e0e98f670719186e03f861a8c53016c31445ff80ba17fa24bc49709311b862058f608dbf16cc76a40df80ca037a36dc07f1fa51b4e0268ec880db))) (q (q (ReplayFast.packedGroup 6 0x1c0c758473585ae0b8410f80ad0042004c08c873f065e0c9c195817f0e6a1de466587230c9316dc32447798042004c08c808705d61fd4667820f1aa51cd6056817f06560c9c19780210026046404587350ef21c940828c1f095e17c239ac02100260464043808b01121f2c67887f5199a086439a47f58f121c8a39ac7351a9a34f415681e51a811f2e66c8d731b82370c15682191b7607946db473f85c20b5c41d8021002604643e981f7011a02243fa84ab09521e2442f8447097621243e58ded0e7d20ee010801302321f4c0fb883a9997021c0448ccb041e084c69581eb1a5120ee2598573107533c6043808b19e205946a54cfb8426083467d4d1d8df219bc7cc4ce599ca083c7064cdd811a021c21d83f88fa7022c3e98cdd02ca34c266ec0870116337268cc56d10751e2604680890962375239acd191a360c9c68f47238f121c8c08687348f13041c08287889a3334741758d1890c7173c78047ad8fde1f3c6fb84b1109e1eb4141808d0112043414b866d0ce63ad435d8f2910c6115c44f84ad061e36e26fbc7ef0f9e0a0c04680890fea12a425588630976111c228884f1bda1d0c16c879f021a0a5c6f9c6730d763ca26f6c5cf024e041c2428ef908c937a62328de5852e377633a86bc9bb3021c045822e9bab11442554dd1810e022c11847ad85ae1e7a10fc0b5043e0c6c01087ad0d15373617b8ddc9b7312ec78a47ad82a2375210fc7ad043e00843458db905ce1f3c17e88089b73008434587ad05ca20326d7c2f51b992036043808b113209cc2b6876f05ea08ba3d6c0211ba236e417d868b0f5a09cc2f7815106611f4e04580891b5d1eb610f8db9101a1f4c18087ac901b0bf4187880c870b10241c24dcd810e022c6f24db99ba2087c6ec8db9024a37326dcc5ef010e022c6dc874f1bcb09a41174ddd836e08c26ecc0b506260084345813d015a02340a981831bab053404380891b63337c6d84dd180421fd409e4cdf9a66059466f4dcf9df61c42306c60d056537361418dc98b860acc6e2c5e50c1b18343814db98ada1f2a3fac08d01123fea3ebc6c90e21087e10f87f50fdd087e6dc877d0f4e09ec010868b024a170c17087d7043e3c426dfc67b0d2a0c826dcc02105b61a2a6d0c16519c5087e3eb821f0f4d1fd601082e70d15087e18387f4833b19bc10f829a8337066c0ce85b08bfb016c0c385fc9b330f846c8c4b30245361e042840b0d3535fe2478343200535e62e285f69aeb108c0ff4043808601ea15bc061056d359e3ca8eb0856f019424e42af855e164c15b468f8d1e198a6adc04d023d3556058817c8c2718043094d4f80a200b2449c4fd0bb216c2446c0f3027921ae21081fe8caf106c32b485d89ae1b3436786b70df611ac23283af0b221782423c2770d29207e1878f3c8d6b1ad43b4ceb50be91c5e26c86c70e25192625a85f087d312d41d0412388ae129a08ec123002a047206dc0db10d6188c32486d507d119661b0851a87d3196444688930452342442e40db87d21c5c03e84af01b63412343c5ab0a351976228867c8caf0d041d143e9903e195c1f484b1108d195e32e87691a9e195c1bdc6870c8e188a1b8c37100320dea6a7c659111a16cc2f84d3781a6027241cc04b07de0cec1b946af9dfa169423a43e987d212bc43543e9810a01fc259883908560d2c1f486af0c92188a375c4b108a211ca32cc6eb0cb1320622486b708c5221e18082f08dd7320437c86810b6a1bac41c84b3110e15b43b486570be134b62ed849e9a4709cc2c34d11889e0e92684c4bd09b1036e7f0843f01b63b442724d05887e13b2681c27b060e0aca19ec5ab08ea146c028833d06e533f625a8cf5889e11ca677c3690751336e34182771f41335625d84a6998313e428d4cbf9dda179265dc3630a35328e27d802c990701e41eb4c819e36224a639c6cd0d9e1adc37d84650b221792637cc2f052d311627d84f9005930be2c985e49823114425248778b6a17c232bc08101060bdc32b47e388761612138c26304e11e567d983208dfb10ec27246eb8ad6221a34fc10d02d9198613783308cb3196443b465d8ada221a32cc569110d195e3f187950c5f09f41794193849e064c1024623810201fc0b546038d06148637d85e4881f105c22180be8013016c3528f6b1e963db40048fe8880f021c06780be880717bc1fb438f896612aa1c6c04b01350e1e06e8cee870b0cdc1db837f871a0d4e34f806c868b03747f24333806a031c1de806c865b39841d88e5e865300fc04d424789a2115c252422581e6058a100c14d0d1507b60ba82ad0251054e22b84af099a1292073c0ed02c5037e19c84911c95030676281808007000c6fc40a3806601b201bc5370a7a16c2001c0370146000a053c5010b61028e19780db027e05f2038c345068616c2001c0371c6e000c06080a7014631146608ca30192030c6f28e5319ea054c6e2807103d6381a038cd4f0062021c0c38071048e037c7268e57014b0edc294806f1e9a3fa2038c1871c9202940388d86814b0ab432c86310399028e00180a5014e030471b803703da032406180a3185e36cc6ea8cdb01ce34b40a9c0471f260fd4112832d19f9039e043803101ce091c19480df1b7e3744308806f076e3762073cdcd01ce01c46ba40e7855a039429086310251028e00181ed0186343c00181ed0192) (ReplayFast.packedGroup 6 0x60a379c0af0de531c60ba8ed48f970adc43046e18036058a354c01f002212d4769454d8a36119e2d583108787178435483c2812b086404a42df8d6e119a035c6bd0cea0a6a004c0090756007c00d801100d612dc25a83730a9a048416d811a80d701ac00483ab017602bc22283f105be1536032805f18ea35a41d88d6085bf00241d5806b017602bc22284b907e2109c2a684bb056e018402f801b002239fc76c812105be3a2c370848118f60ec46cb46e190aa210443084e798e61372035c0090a9a12ec0328cc900d639fc4228df480d7006c00884eb096a3f1a004cecb075615343e5800900d61b841d883b71e9212ec6b884e71d8a3802370c0090a9a1f2c03584bb00ca35a462c8ea880d70eac05d80af088a018c030805f00aa006c00886e1076e3cac6b88e671c7e36ac1f583f3018e08e40bb8e9f1a2a361c01781f30c220a94035813f02311b861d580bb015e1114032806300c2015400d80111ad239846cd8e331e22031c0bb823907d60fcc7478d0b010a102c6c3802f0cca184410c806b1c3204fc76b40098f96153472683ab017602bc222806500c6018402f8055194e32dc63d8c97081a05dc66383af0a5232cc1f583f3197a31c437080c5001139362a6805f182612ec7268ea989ce17c273ec5ab0751139e77984e68f97017c3e58c750f9639f2664c0651c9a3aac6b447cb8a9a1f2c7658cc909760adc032806300c23bcc2c185491d160edc71f8dab1d521204296885a9d1701946fa4cc980ca017c2c18cb700c601942a484bb056e018402f8c7b192e3324240885a908b1aac74547cb875601942f887cb108a3cac62c4ecb9d161aac7a34e8b80ca017c7718cc68d570ed41db8ea28a9b0eac2a686ab1d963cf41da83b11d163d5a770c01b00220bdc08c4e8b9dc23a2c26f8e889eaf15347658f3d1eae3bcc7acc3b71c013d5e1d583b10be23d263e58c549e7b15343558ecb1e9201941d58e9318b20eec79e8e869e931aac7a4806509c237d27aac23d1eb13d260328e949e8f019477d4f4582ea3f52765c6ab0a9a019402f8ecb196e017c1d58c1319860eb46598f3d9dc213b42f88ef382ae006c00882a302313b8600f801108de3b4e25b83729d971aac7658e0c9d9f018c7704ecb89c2017c642484580be304a3e5c01f002216dc2da83768ed31f2c7d046ab9d962114355852f876a0edc2978ecf10d114be031852f1c7d1aae35588451bfe21bc02f876910d2154c663476981763b4c2698e0c8a5f37fc437852f0a5a178437b876910e11aae765805f1e7a1aac65983af198d1aae4228dff10de210c02f8f3d198a3b2c1d58065003e00441a483730d563b8c77946ab87c6017c1f58cbd00c6017c64b8cc70d5614a44344f3d908a37fc4378ecb07620edc4218ef39de6179a795c3b707623a32788ce87077a3a5a765c8451bfe21bc0328e971d96154c4344f018df219bc7834efb9d260efc74b4ef38df21adc2354e7b87e6026a2a6c54d1cf63932755c3b51ad9393602f8c74831f063c0c686049c97181437b485d90ce15a4436484589aa3aac032805f196e3aac72683ab1bfe02ec057806300be330c6628c971c9611141d7852907c632cc1f58cbd0d56222c42e8ef306d22112725ceab1c953be627b84749de7154c2aa88749de316ac2d2849a9dc3017c0f94ed98036004408d46a98d521c0276ac2431fa93b4e2eb8e149d9f0eac05d80af07623a347518ea7088a0f8c1f586ab1d3d3b2e05d80651d2a134c2eb8e369d5739f40328eab1cfe37d2755c3b71cfa380473fc1571bf539f62a68e7b876e35c273bc66f05351aae19b84090176148c269847b0d560e422a6c0651ad115262a685a50a9139ce25c8cf49cdb16f42fa4e4d9cda0efc72680651d2d39b67268e5380be019465b4e4d876a0ecc725c05f198d1aae35583d885ff0bfc176437f8c123e82002c00d000a0dfa709c10908d5075613d81d49993019402f8cc90a5a32da6ffcdff1c263bf271bc0bb00ca018470384d29c2f018c6f14e1580ca0184227849a9c2702ec2e984d29bff0b8c05782e7030a37fa706c05f1989381e22b849a9bf702bc0bf47138bf21b9637287129bef0c1c78a8ded863e37a634c87149bab19bc14b4d41833e09540f947878f0e35026e1c1091e51002611c80088bff17fc7f44dc1830e09147f44dbb807e033403d4db98032007c012802b1d5e0e926dbc4230745033e06780989ae711641a385b09aa7013c1ea837487bb03dc247813c848f12cc1ee82469a9b1e542f34d4b9a960414086890a9a9722ec0838a309a831ccc08687208f0f041c08287869a7b018409b8021017d34ae2df85e09a53113c68fc5db0b61339e1e98ce707ad164e2ed84988b2316442c98de8893f115c2528657093d346622884e1094e33c607386ea99bb13dc28d4cd98bb61252667c28b02220a9a1abc35706ce00b2666c0151fe9332e1838320983f012c050485f820e3ca241dc56d0edd1eb63b7856d11311d4625b8cdc8b37166c35d84628e9f15cc68c474b8aea17da39fc1bd08e91c9e3b5875e8e3f0b8c3d687270ea236bc3a782d70e960b8438f82830e7d1fd614b87cb8cea1c0c2f2476b8ad61daa3a8c7271b5e1d423d3c1bb04591cd613d8105052d1c9e17187ad0e6a1c9c3d3477d8bae3fba393c2e105ae1c9c3be877984f61cfe08282970cea)) (q (ReplayFast.packedGroup 6 0x26de5ed856d136d3f6682b8fd90ae22f3a82bc9af1f8715a44d94f859f0a2f6a7dfcfbf0b193d762c28fc30b191b1636386c50d76171c22484bd1eb94156605856d13ad414e0cf8474a0a324dc2b68a0c99b3115c66c501389ee1764809504f8cae3362826c1a31f933f24758504b84f63e742f2504984ea02fa823c56d13014116047816ea08737946e150418d7a18f40a3503f9fce40de81b89470ae2292281ec1270d7a18f40a14fdf84ea3f7a81dc5d70736125281cc4390b0940de2b4856d128524f649e856d146940d621385750b0940ce2ba858aa06309542c4502f834640b613d82949ee73dd47b9502b8ad615b44d350299df215240f18588a04f067c77c50258ada15ac49d474b8e961612811c43f0b09193e32781a69fb315a42b689ae976709547ec49c9a04227242b8856f134927264e4857317652ef64e98573177940862b585690ada268280fc947203b15cc513501b8092026a7ffc27b1ffd40662b58b2ca02f15ac2b48b9ea02b09541154d2b8a9e34aa809c1db0a9540460868f6d20153f461368fd0a01f0c1c7b5500d9fc630027f2cfe516b1402e2b58569176940262b78a02a00f15ac2b48b309ee70f842098f72a00b15ac5115001821a16447d44fff833e0a527fcc32904653fd60af81229fe73dd41f04fef88260f8278eca250ad62922234cf1d08d13f9e0868f6c9fcb15bc59a46b9897a1ae27f1c56f17793db62c88f6c9edf3dbc52a4fdb8682106c1f04fd58ad615a45124fd3883e160237ac6f50e293f460dd822a9f971b9c2384fc984f63e727e3c26f0b193f161a3851a9f7b3e8414b827b14c53eee13481f305c201ea79ec2f51e793ea67b085e49e633cc42f34f9f89723e7a776c4d91dda1782290c5bd0a413e9e17e8d669f3f0da41d04f938012209a3fbc0090fed3e2e1838d66904700244114f8988b200b27c3cfbd0bc93e162b48bd29f0709b41194f798b920c1c2fb4cc588763312108c4f50b7e084237ec4b70df93dde7d08f311f593dd61a3833b0a353dce20f85849ee30d8466e4f6f860e27aa7b6c5e51ca71be433786b71ca53dae3048f069ed30bec1904f6589ee17442a24f6383e208ca7b0ce770df13d762318483075a135a7adc45b0b6133161368588997b331465e4f598ad229d27abc3231f66178a796c4491e593d262b48b3c9e8f15a45a74f458862107c2c54f1188923c42785c62f1e163e627a1c4f50aee159a7a0c34f1dd13cf613482329e5b04347884f2b887a1632788c5c11e813c067808eb08c0716f43014efb84da3382779c55317e13b8e29486a89daf06ec1d44ed580121e0a769c1bb08e13b2e0dd84749d8b0434755c06b08d5204600488109d532cf4753c56916813a7e2b48b8082bb01e40ae4e8b84da16325e3cbc70ad22f2a73fca410ad2291273dc30f1f2a3ed42fb4e539e3a1192726c009104615a440d4e4b8b7a170c4f74d99941a15a4504481f8b92207a67dc41f1b31339667d8ce49b0f17046c3409580720252719cf2b1e21346625a8d189a5316dc6944e2f860e3c52712c0d30135080607982008db7030c36d476b8ae61daa1fac04707e9374e0f885889b6b0204041862e8c17182c7594da18b4e3bf26cbc5ad0a9517fe0638005800a17fa6c3c449090d35a66d08db4999312d42394c098b9617042e38c08998b1aac7714cbd8d56331a653ca1b021a2dd2355c6ab1df50ca6066832898e712bc422c451094d1ede2d886f10de713fc01646a98b7a3d0c2fa4477867238920ccc19908ed18d60cd82088a5f03ac15c820089931854329432f80960262108ce4b0bc50026030821100120cbc1db8daa865f018402f8c7a865b12e4188432b9e5a17d2004c211108a08441968f5900120cac27084d504220cb40a080e5065e08441db8ea6865700241968141042214bc19584bb09020adc264873686570844297832d0012050407e806100be37fc3a0815d065621146ff83ab07623d2405d80af088a17c403186f307e20c9c1668e2f1cde0ab43e6432b815e0cac0c1452f842218d4354852f06591aa625d8481056e215231ac211065a0edc1da85e70bd31c0436384dc89930b9c430432d80be32141088845065a017c6098063192e084400483ab017602bc26484450bd20c9c1958caf1bf617c415682cd05b212e43db810d0ee917a6057800904220cb40c184c981ca017c26a84e1198a0cbe0bb840d09020cbc31a865f09910cb602f8211001202bc09f8c850bd232cc1d68cc302fa03f46fd84e3074e0cb22f4c05f190a04fc057817f0756017c6428c130d5217a419585f08bd3017c09f8c85015e05f228fc2ad0f750cbe0bb8481025508467458e53001201941978e6104223a2c0048e5318e603f41d580651df632f40a080c700ca018c02a8e330a3e3a3c11c85e9064e18441c38ca71d2932f600f801107d61bac1b94ca782ee361a639c06500c2366a3c3c0af002239ea108ce8b1ca60024032821118e50cb60bd82d70f0d08460328c59065e0844193832b00ca02bc762817f027e0cb428fc0c700ca018c0308d9b1c6639d411c8f4484230cbc03280b900c601841968d9b1c66050407285e90c2218b40f68e750dc2374c108851e865f019407e83ab017602bc00f8011065e3bec788844506e60dd427184730b5607ac23a4c739d0e0eec749432f865e01940578efb0876) (ReplayFast.packedGroup 6 0x17c63d904b1b92061c0198303014a36aa6fdc0611bf635ea6c2c06100c636126bbc4b10be1184e309806c85cb0b9479187bc85cb0b946ff84bb056e215409382e70e710b9605c80611aee1ce479187bd10e20b944008319060e364a6bbcf2305c6200409f80af030a1ef405c806110e20c641838d76a32309bc2c3518f90aa146c1a483631dd2210a640cc810df14636032806300c217648c5d15f0b5a0b0a8c4c06500c615228adc36321193fde25c8ff6812b031404a50a9895e456a313c0590c4d067610e819d2151461e25a84ec9bcb370c13e8de4a30b010403d51838a36423c1ab5181821a3e828bfc2f70be145f62e08f2e9f2303747c8517b81fa33223cac7950bc545e613e9177820a1fd2124c2490d45211e42391328e7f13dc39f5175810e02341fd512f811202342554e339c6632cc8978cc6a2e704cc24d9127093145c60f282c2a24b447c892426584ca15fc2c4516f86da42ea8b6c5d903b642b204ec0cd013945ae27c835d0a3545a6238847509f20dca8b3c36f217545667219158a2cb15b44114f5ba2823d6a8b1c011003e0dca461c301118545862ed81310935378677c84f703b6457c0df8de0a2bf17642a5515d8496151c89ac57f0411047e027811e981344d45b344598bb611625f5cc0917d5098e118823304c608228adc4cd024545664c291578ad625ea8aaca510aa628828a9c20d063d45461ae8453062145062b9856d15d53d6e4b9856b12cd389e1068e269c8715cc2b68b349c1f175c7ad4e09a246162267bc08d228133a66748e4319fe084c7074ce999d2083410c8cf699d333a41078e08a29f0c1c180894ca29b447c68f514b882e134a862c5a72189347e22b8d1ea2933ff42545147a24644828a2c0510a35450e079868aa2830cec0164cbf8b7a32fa89fd13b1a7144f6072812aa27735ec0a08c848c13182414a513984a61602893c421074525ae25e896a93af449c4eb51378b92340a89acb1b05fa2b02899c301064144c61438d1ea25f0ebc65b512da19212aa890c58d2242161a306c5bd0c1a3c6a88ec5d9223e16c288ad115223944ae1808a58a25303dc2d85127981607dc58d51258bb63d6a145c289051600b288fc28d223d1c260258708a24702c40598580a2431064222511f851e00b275cc5bd1d710cae2de832aa23b2b4c1878a7a885710ac26e400b8192002a88dc5db08b60a3c2d8511995ee3e6451c4a5f86020c1c52f511786020bb246cc2fd11b14456183830114d1444e33d8710a22303bc07885b08d73042435c47dd84fa09ec53047db8fba12f43ed510f9a3a3eb25f5c5bf17d544362b588f8a217004400f805f00ca0de41e9510988420f52883c39307a94416345849aa20729e44738127169144060048754a1ff0ce412b50fd887e0f523a5c5bd0e1e1d2a87dc307063d43e63888f78a1ef37a42fb50f5860e43ce37a8f788c1f12ec30750c18aaa2802379c5d70b6213f43794ff786be3fda27fc4ff21810d661ac8310a1e3171c0938e2f1f573eac24250ef8d6e40d2876c4391e7114867cd85210e2135160d1827b1a8943ae2ec81db09fa0e542a550e98ad241b2364c27b0b921b22873c56d16b143964d7856d179d438e0cc81f2a1c3272c2b68c00a1bf01e41e949d38ae215a44e950738b8641ca86ec275088216227e1c5711f851bb637682969a8b173c6a2902ca1b709ec08482969287250c2b68a48a0d341a460150d99c5e3c34816463d8c7a1b5286bc321108f211c14b50d58cde18da6f2c1091bc9434e05984d29d733ae42f250d187063a5a867c0f7027140d6366870f2069116622c85b0979715b45e550cd927215b450f50358b8e12f481a50438212410a865c34908e1432620e83e0a18f0d2c77450c588ae42b2861c39b07a943060eb854aa17f42fc2b9856b12b942fe54790bd8ada254a777ceef0bc9409681285730ad626ca812cba30ada266a80fd025203d42be02281f2975f42bc5d750bb837e11c285cc27b0b860ac2397c0090e5d42de2de85c30b7e2aea85ac5c30b8229c2859c33b07c140ae815856b0ada26a2815c9d50ae62efa5ded02b177939b625e86e51cd942c62ec81db09ee151a6f6cded0bed42be2b6856b133d42b62a5854708460552855c36319b942a634983229f1f3e3c1e84f319e620a6a5f1cab30ade2a3a4dfcbe30ae226fa852c6f90cde42942b890a792ba1cd445950a595661cd449250a3966a15cc4c24baf975e15cc4e250a186d2146a84fc571130942761838f9aa137041480750998bb213fc2d850978ada252a84acfaf0bc9424e258845107421bac19d804f06e9424607e8f06a11f13ec0d88474a11b114425883a09ec317940cf8f60a11713ec0d98474a113175c2d85087944a024c4a1508581fa1baa841c56b15151ede2ec87b6a10312c42288051009a0c4283fc575206141f67778fac83ab0c1c0ea507b8212119281ac5f5206a135a83cc26d1fc141de0288376a0eb15dc2e285f4a0e709ec3778f2ea0e304247b6506f9fce302a836c57113a941ae601856f177d41a62b689cca023177c8084fd39f7e3f4a833c43f0b1141966f2846aa0c712f42fa45318706154c298506183d61632298c5310bc9417e0cf83491d5514c637f86a70a61411e2b49046a0bb09ec2e68604a0b715c44a350599682415e2b6897c994711c423a836d1945)))) (q (q (ReplayFast.packedGroup 6 0x16ec2ea89a91992254c07e86ed84f60b9c17188ab12f6049c3768d028fa31ec449d89a91e46254c13d82e705c622ac4bd8127060e01523d8c7b105ba269a3d8c2c512a61ec44d1854f0aa626844c48ec306920d8c4cd8eb10df21adc235810705b622aa3e6c10708d51f2e03c90c28f7b04bc24d47b18e7e27223d0c4fd073a152a3cdc43f07ad1e362d584a709560d1c864478b8fae17e23c2d04108d51dd62d785a909311d960cf874584e63be42c6858708e210642c0912304a207cc1708045079601ea390c45b0935198617a86608e37320478d45ff847217fa370c5c91b9e3c5228fd00b20190f661a2841509290f3e19b840900ba02140b8862b0d5a0f621c5c0571f990cd6204833707150c9e0a8817e83db1f6c3494197896221120c7cdf31f4105d625d84d88253046489f40e585f6463202ac5c71b9e3e6a007c6e10176134c052806500c601841e7800f0b7a3c6c37b8eb500aa12f47cd8e0d1d2a38f46d48d6f0fe2090c23f87bd01ca05d40a08129031e065a02ac00f0dc21e2c37588410e423db2007c3cf0dc202ec269806100be003c3c588610dd6210417387370212349489f80af00c61cdc0c28109064e0b3c6ae851f1a8d003e052806500c6018402a84bd1bfe383474a8e3d1b5235bc38d80310282039400786eb1095003e23f85c7097a136436686cb0d6e3ad40c78ee91f360cd400781ec879f1b843d08745079e0b9c44e43cf801220b443280a500ca017c75986f90e021adc36386eb079e21423a2c865015e018402f8745227e0614171889d1d661be435b8dc30ee91b8600d8011024202ec26984510dc11d8671782e59bd244ca166c2cd05ca1d9405d847b09a637fc44e80a500ca018c0308e951c7a36a438b87b0859b0b3417287610eca37fc3cd806300be21842ed87cd113a37dc6a090d88ecb0b341728761014a02e4032806309761e143e585d50ba2174c18c876510b621941838e751c5a14a474247858f1a0b94052847b0f091e3616682e70baa029425e87d108f602bc03081850f1a049c6bd4761814a201c6ff85d3102d0b96166876105ca12ec05282b7102f1ffc25e880a879f3ba41e784dc8f7712ec15b4761814a16ec3a0c5e50e061a6438086c706462ecc26e453381960c8a0e5c1cb0a650b963b080a4859b02941728741059a1eec40088648f7702ec17284d3059a02943a087bb10033ebc75947bb80ca018c71e8e950f7a216c2ec87bb1e6a1fc603180611c7a0ab46d447db8d021e4a26bc6c71e12135a3e0c10d1e0d1e4e13e82ee859b0b343a082e50f2621943ed827d0b761f023f5c163094d1f0639087f48f27029425e8741059a3acc37c866f0fe23e8407e810d0eeb1bac4284721821a03f43758840859b1d0405282e50f1602ec032806109a61e8425e87931b3a0b34390812705961dd2166c06300ca38d40308d9d1e6a0ab416687748f270294172878b0f4212f405d84d30e82018c71e806500c61ef43c985490aea0caa3dec52d1dc51d0617280a50e821e6c3c58dff097a1e821e7c349084e0f3a3d8c5bb0bf217d4156852d0f9a1764445478d8e8a12f439b474185c60b9443082cb05c21f343a081270e8202bc030801b002204640bf81051a351b8625886e1094d1e1644e84bd10c11d963dd84bd0fa10b9617287650ba63e4c750883d211a0d8c2b7887e8ecb0b942eb80090eca20747508837211a0d8c2b788748ecb169c17287850f1a1d943c8c4b907411d96172878500121d9405d80af0f211e3600487650b3a02ec057878d0f23111440785731f8e1d523c6c00906d212e440d85711dbe1d523b2c5db1d421bac07e908d06c61e3413d876510663ccc6954765896216742b785731dbe1d923c6c7b10ade1f023c2d08d1daa3a841b187850ade1e42172c5d30b76029415b84bb05ca42543cd42e5814a0b9415b84bb0ec316ec84a42e58ba6212c3b085d30bb6175c445810d05c91d8600d801102411ce6086846a85cb1f3444e80b900ca018c3f5831b1f420c3c3368d431ab23ad42968d78814b0b943de80a510aa176c03280611c0d0b96032806300be002440b83d50e7210e40f982e510021d843c681bd054a1bac8854761833e029442a82b70976436443842e585ae1e340cf82e51f9221ba39cc26d0ec2002440b806500be0f5421c85731061029605288430f1a0b1439c484390ba210c43480a505ca21bc032806309ee15248af85750f7a21c413d8867055a3ae2433cc7b10023de48898eea90870b944378c870f7a36146cd878d04f6002440b8dfb10ce210c108886c9bf70b9443785c11b0a321c3de8d9b0f1a09ec031805f1efa067c0d181f304da1d826cdc0a5190e1ce63de812705b61ce26c2c0a5190e1ef409387391b0a0b6c3c64d85990e1ef4172886f0aa6205c2a78867108611ec2e0827b0bca1be437b86b7231e13bc30248438892456c4214c8785ca21bc23d806300c20b2c0048801102e3acc37c87030d6e1a64643854f10ce463c2d685a51ed20b0a643c2e510de0b4439c8eb30e061a6437c86b70cde0b2c40082c50f1a002440b80af030a029423d806300c2017c1908c8705f63cc414b819f04f207cc161826d0b4a1d848c781a310cd321e0a08c8698f7029417082cb0e72049c3de40a580ca01846cd8dfb05b61e3416887bd04f60b8440082e5027e361443785c100c2) (q (ReplayFast.packedGroup 6 0xe444cf46a18e3e0c4a32dc5a91b2d0e4617382dd05c607a400980ad00f60eac010817d02320e443918efd0b4e0e944a983cb1ba50e46009802102321f4c6978d350a523d542ac86670cb500e601c8f23133d00e601c8391196d159605a80b70b0112b605a80b70b0202d401181e1011a325404584ad193214944444391872214a443c85290ad222221c8c0b50046078464b4379843e02d401181e1016e022c2c08379072212b429487c5112a0c3c3f244ad991e159464c4391993a15946584379816a008c0f0808d195a31e464a8705055a1f1201cc039016a02340448379072212b21bcc0390d420de43c480b7011a02247fe84b3016a022c18d8317059e36bc440884f107e22643f7876f06a207dc64f46a1816a023404484af09560e462d385ab0a96076c18d43798f1202dc0468025002602241bb8379071e12cc22b84a921fa134a01cc14f0a4632dc05b80b5015a0234045889f007217643f781db159e0b448af88090b5a0c041618cad193a324469e8409066e3d5423d88648073227c2918cb70f9e2b3c404830700721e7c13d8391033e18221c8c0390116021c64686ed04da08b201cc08d195a0cdc204808b193a021c63687cf05260b6c10f874318ee049c1c886a10d4a18547a58f55192207940f38c8d19ca00e40c481a6959f0b2c38f49a998d2322410c8c9a93430bac655499f913215a4440499b9972149c6494953816e02d40a785809277022c650808d196a32e42b288991eca222244ec4390bde0d841fe84710dce3382015c02b00520a4243fc1db04da07cc1688dbb045a16342c380d9226a005c03d446789720da42338cee90eb00a422e8163071d21c611880d1013506ce27d81b319dd21be17b81b7045521b618090f722650a061408101052d1b6e2e38127060e0c7c361869483db0c040f691328c3f187c36d418d830e063414a41d1830e0742434c5c31ef640b2433d0330be921967b38390819b0f4c1ea80cd071b0fcc1c6485b89e241723cac5c30f290f6642d859d0b420f6405f47078b6a16dc38348618ade2eb242ec3070dc1216e2ce85a100c2019424d42498492161242ac57f0b0d033606980cd07a921462ec82c290970bf4756831f03ea4052386c0170e192116892802c84931094124484383e601e4174427f84fe0a5a420c44f22c120f62db8d76906f171c7d585f8813b17bc117403f807e0272419ccfd096a20c602783a0902f0c3c14182ec8fb703b407884a68faf022c1278f9083a714a412181d28f7b175c27f87a100591ede5b08acf061e29da3d8c0c300d91e6e127820883ff10540ff475f89720e9a361c67b0d860acc3aec599090d1d666f48cca8e0b1c1471885251c711c1629485271d211bb6440876f03461e7a32ac027023104ae074812a88270fac209420583360812002c5290009141e1e2847681ef03dc09e4413882642ca226c01508990bbe14182ee889b00a41ba441b805600a414886f0880303cc09b42b588360d04801405b80b2016c15a426985ea09a411542d381d604e20d0c1091ba9032616989a7019226742e087b1127606844c485550aa626844d18cdd09ee3be40cf904b12a645b48b58de08343100432a81a1089a0b4c4d380c9133a22ac4bd8eb30e061a64380863b0df21adc3d8893b0756370c1908323133608ec28384b1062203f40a380330c03031c382806c8a0f1954200844d0b56146c28889a0889b0b4c4d380c9133a22ac3d8893b0b820e5e0828fa883431ec449d82d3134e1004064899d03422684238819f1d661be433783968343195445581a10596254a0d0c2d3134e153c3d8893b0dda06940d085070192267409387b1127609ec16989a70b821d743ac8eb31b921bdc33b82b504863fa432990730896113430046ed8f6224ec1698fc9134d195632a82e112f51956064899d05a6269c20080790f36267c75982d112a61bdc75a909d1351100616989a70802268c2a789a106c6266c1a480c9133a182e3058ee888031ec449d840105a6269c32a895306c626842888fc88cab10041aa83650ebe1d6c88f85d90b6e114425887b70b621e3407686ea88030d24200899a8b7701447f881c4880303244ce82d3134e1c6c4d443979f32259a064c2d3134e03242eb89a30a9e26842d28475033e176c4a985bb0f62412c49d40c981921ec449d82d3134e26242aa89a10aa6268c4d485bd1df2067c66e904b1f52254c07e86eb1bc1032616989a70eb61d7c37689a30a9e16fc4d0908f0f7a0e5c1c980c90802267c3eb835708b619523ebc51b217616ac0168655825e126425d9094880310fc7f08fbf209103263de839705a6269c37689a30b7e153c4d087b1127622ac3eb899b02121f6c08e83c71d7e31d46b680c920c234fa064c0c9075600cc0368ff30c3235ac32a8401085d1f6e3d8893b11561f5c4cd810905a6269c7b084708faf1ec449d82d3134e113c1b18471074a067c07e8fa88f7b0b4c4d386ed1346153c4d0908f0f621d6c3af87bd11561f5c4cd844f06c6459c24d8ee507491ef603c83d306ae116c3de47d78f6224ec08482d31eda269a376c39b0dda272203bc44100ee0f523e8c05103891bb616989a70f6224ec27b8ef90a96067c0ed8fc912a50b4e169822913390b4e3d8893b0fa2266c17382d31156254c08485cf0dda26a23e8c7b112761f444cf8efd0b4e) (ReplayFast.packedGroup 6 0x39d2633c43f181316142128f5c97671e5c3cc856f144e12dc21d8ba7849213b2424c8491d252c562eb849a95ff15a484f4acf821a2d123cdc79b04592b2e0dd8ef91fda3f421fac3f510510926124858c95130b44162811c892f089424b4a73893603ac8824899824e2262532c569132928ce78782b0942b0c3c4ba4a1385061bba507c50b0ddd016602c8057028926a634c9132934f347478d49a1909e140477a80170231267e21484c120f9266e1b0847092ef01c40aa411b802e009c08d49639436254e50983511429253e1528d5a927724ec083810d117924ee48681051465236625983fc86a70bf41878b2a866b0ec41a98334919b03c47c448cb8ade15ac601483d85ea20f2461c0e71ff5227e023809a913304140a190d51e0d22560388256836b117c22e81b4911f297c538488983723e0a440c2fd0f290d5e8c1908f188a0d5c85d4879a05a3c347bc432d86d60cb2437c39b10cb076c2a445458bce050c27ec63b0e010e7627e839d0a89213e01480190231150e2a18d0119d6083467c48498ed60eec65b4847889e3e7a41fc10d1e6e11aa41dc4b3105316e48bf480d86be1d7a404c3630d0e0e923f7c5a519751fae5d3856f17b91f962b78ae48fa715bc58047cf9e1a3c523e2c56916091ede78d83070f631c0c75c86990aea40c418f47ad8ade2a220d0c27b034245f2350c1bb1df11a3e20281790d350e461c886a1060e0c3c46645438a8639141098e108a8708641078e0a8a770fb469b80191fdd07460e880330d1d074e1f084b3094d027e29d85430b6100361568529076e12040e9800d013d1e9e2a0842320051e7e07a91288d1f3d34036457b8de2353a120c24103fa1a3c2bd476f99b61e4a3b5c76b19660ed4744476b875a0ec466147598ade28aa3a3c56f11551d0e136886e8e5b1edc58a82fd15751c9655b8b5d05fa2c42391c71f14ea0c3c566471f860e0c0453147198f6e0c1c1808a648e0b1a944a78963061e261a352d14f12c20bf44bb46a18722236447443918722232a345d1151811181e7588ab68ac729cc1878aca8ab72d0c0868a0e895b15bc4d344a9909204343cc43cfa1921faa011c02304610f260258706847f138c11f4391918623121c2c301060e2982061c0c3017d0de607c8162866f03648c24317860e44aa0c4caff154e0bf45a64121889243bc23140e987723a4a056c44f211100be01782eb031203a2017c013004200bc3c48120805f00bc0c4831701d202b46d78182862f06240468089095e12a42708e8b01d106262598751018500be01783170f3100be3c487d3031200bc2b18848805f3f9c01743178fa6158c0c443139d623bfc75642eb810e022c6e641c59ad234e20c4c08d010e02243038db2829712e41b4917480730d8c18640238026008c01c40e98e9e1dac06440c587921632048c7591c5d00e613681c4805f00bc44c8039018612cc04840c3816e02340449148805f00bc05b80250dbd00e601780b7004a1b7c3a88038816b09b42c340918ad620fa01cc83f0ad62262017c0e9058a03a401782dd0fdd00be074871f005e0b74404402f805e02d401181e101d2087c01c8089063a0c4c06182dd0f9e0bf42e682eb02960244062889e829703a416d803900ce02b404381bd054a22042a8882921fa061466f40c381d200bc16e888e805f03a416e852301d200e4043808b0fde0b143e7814b0a92062438f876f0d42202417e889903ee33cc01780c3011a022c72483851c8d0626043808b036e079c116414b81d20b14043808b1b9a1f3c3f7871f0ede20242ba8899113e07dc40b8fb51ef103a601c81890f5a00e40c480e91b5e2022074c337007206243cf808701160de41368391045a22042c680e9111e154441484390ade20fa074c7ef063a02d42ec81db0cb60c5c8b882d1029603a43a14387805e156c3d886670c310cde01c8189079e00e40c484ad066e16342f7879f0f9e202405a808d0042004c04487ef06260bf43c484a9109e04841c3810d1a6512b66ec8379807206243d643378072062440642eb9b9614a46de418985ce06220fdc27d108d06260fd80ad02fa06220fdc2cf0e3d06260098021023207ec0c48f230d150626033913b031107ee0098021023234e20c4c0b5010e02243a38f2305c61c9418c872d060e36c2074c0ad01160224082817d1a4e34c41758d32818b149c436409180ae0234043807d011602247118dbd19da38ac6c18e291c0a0624061802f01d20edc19b8612807302447918039095a0e440fd809101162264447876f018a1fbc0fb83790b1a0b440f781c308e1031601c84ad07221dbc0f481e5018912b60488f23079f09b43d641fb8122404c01c4091807202440fd81eb1df10de66508529191d07ee3508039012207c405b80b50b0212b41bc893a81231a8404840c5810e022c4d480c518ce083463540c5841e084c645409180720234043807d0116022438f86a50e0a1c643e788991012087c3f7872305fa31f464e8c6d195a329463b81f903f60314204833702e203a41e780911ea11c1601c80b7016a1c142c08586895b02d405b858100460784256899a86f30de425688888e47022c0448ca1134231fa256c52909591c1627b85d10a96079477c46ed83e63be40f046a58d4a07bc35746a5913220ec1c8c08701161e9a01cc39100711a8605a86a08723))) (q (q (ReplayFast.packedGroup 6 0x129c3408eb509762a6c176855f0bf50fbe17b80e10fb617dc24b89df0ad20b3c54d8fe707de28a61148a6893bf2a5c4f383ef14c51ba626686fc892f17dc3ed86e913be15a410185ef01c20bdc091849704522a9a4efc0e108ae0bdc2f782cf04f6056414b87251187125c10184a68e4b043457945f78bee0bd417b8d988bef1f6c2f780e108ae0bd42fb84a709761a2413d87250ad22d04568810d061e230a392c27b0e461c94461cf211e2917de3ed86e905ea17dc344ca750ad229e22fbc2f5092e2b342b48ad0892f17240af85ef07be115c1878f950d121c5478a85f7097615d42529039092d1f6e17a87db10832d742b48b648fb7038417b82f50fb615a43918bd3149a2adc0868f6a8fb70bdc07082cf17b608a483746e985ea0bdc1e780e10dd22edc2b48b350e972e945158aef1522043413d82fd21ad1ba617a82f7079e03842f786e914da2cb45018ac504f6043418782970cda3ad47bf8f151f2a12ec7fa46e985ee0f3c070826b150a277c52d83ef821a07ea135c74b040712ec0484159860e1724336866f1d6a1a4c2fb831f01df15d47c640e184520384739826a81c309ac22b85ef118603841688ee1048e3a8417b85ed17d621040b8865701de00dc130858681c309ac12385ef07be115c89782f705ea0ba467a86e907422fac461815902ae00740d783ef07d60984070822d040602fa135c5ef14521bac46180fd061a0d54114826b079e0bdc17a87db15da2b9c59bc56915d52bb61e78aed05ea2cdc59881fb176d2cde7d086750e060f3c22b85691a56432481d8bb895db0bdc5128acb8ad20b3a514c26b0bde424c22b88c31492113418848418dd6115c2ed8841093603ac0b847db94522bb459b81fb178109ae2f782f71da60d74135908b0dd109ae2f78ed306d20d7417b86eb02e2230c86487da84c3098413580c28dd3115c8978cf517d6289c1668e14879f2b2c1e783e30dd645ac2f780391186432424bc457092e048a11bc2370dd10f3e5658ed318020f8c22b85ef1dce292419d83ce98032b2c1f1908b037611c41b38e8b04da38943cd85868533377414c4725821a2cf2391c7230e492f3e1668e3695972b2c2b7856b05ee08a41678c011fce2f3a636c5ed093616c41d18c118a6e161a3a5c4570bde048c3a584a4959717bc22b83a1182213445654c118bde115c09182251d823a2a5f5c0e721512ece0af8cd48f270c043c94acb87c6115c2f783a10dd642cc4614aa793f22bc47f38b0e8b4716a42d185af0c69295607a813c94a716b42d485af03364572524c163095529161878f9a947b170c2de8aa6946b15a45c44a27821e044c016471b89621c6a43ac5c720c502b62db80ac87bf0f7c43a4a1f818e18ca4fdc5ab13f51e5e2cf8796873b175c1ce435989720d623d0c5d70f41251e2ef8946941b12c46084833889e20ca1c6c0d3071927ee22e90c493d716e489849478b7a2faa45fc28d213122ce19c8343062111de09a847707f122560268f1882e3046408e804f211904ae0b8812a866f056419b484980960cec1f783748f3310cc2be839920511dae3b588491d0d1e5e2d285ad11291c4e49284df8ae222ca08ac11519e90b3e1678a0d09be294c52a89fb0db744cc7d98f1a8cb312f4389454585fa2eca26fc229147a3bf41678a0d09be29142ea8a5513d6139e25e809089af049c2a242cf8db6137c5228a55059e28f425e84d6859f139c5248797059e19642d584f70b4a348c636849508463d7421c901e8cb3196480f42cf859e27ac26f8a451f8e109c2f48eb08f2f137c5228a5509ce29242da8a1f0f2e251c17a85f10966289c65f842a8f2f137c5228c6d14aa0b3c4f587990f2e27ec51e830f097a31e23ccc4b320391e5e52a82cf13d617246918575024627ec0af8e7a859f139c5248d23059e0bd47e3841915950b3e80f8a5509ce29241678a5318da348c2ba84df148a1e5c3cc84b310ee227445f8a3d1e7639b245fc4570bb616d409184a5044a3dd4696849f0a6e337477c80512239139e17088bf05c6294c82d84df148a20f47e38a35084e041c2734c799e6a2952636c4bb18d931de1eb8dd707a931b626f8a4518da295226bc4df148a135c7594c7586c2320a636cf1b09af0cac380857509ad2ece141886281ef03dc74e8472949f0d541d0486d86c23b4a38dd08d0826304226fc71b09be0b9c45f44df93f6137c6368a0c8db70b8c52944df94aa2ecc50f8c75149e171426f8a53045228f41c1886d0aea161c12a86db1e4627aa63ac14f0e37294c26fc4df18ea0f8c38d901e98e7378466e471b89be1c6c51a8cf118e51c6e38d83e31766287c26f90c7147a42a40a9874b844a3f6c24e471b98da283452a89fb06021e5c3cc86bb0d6e1c043a58fad086a09c438d4c6d895e137c6368c758dfa289a636c3e3203e15bc76f85b5149131ae0838f10976710fc26f8ba7895e139238dc7970f323f842c68587143e110c21a8553017e15fc52744df974e10ec51384df146a10fc50f834b1766294c2668a550e3628f226fcba709be42343758451082631a607384aa974f16145d38425096e1e5c3cc8c690b192e9e3cb8799174d31a6138901e98cf0da466e4bb384522eca604c34919b92ece0a78a3d18ce287c4358bb314921abc604843518d207ac2c34c699dfa17540a78a4f070644e41718a0d1ede) (ReplayFast.packedGroup 6 0x9ec821401b9dfa0b7416640118b7e3cbc008801d001219bc35b801b0dae1cbc40d851b08e2145c76185ab033e3b541f4829b0212204200dc011069216fc00e806500be006c397873b07aa1ea41b18427014a1ccc7748eef0f761cda00dc5bf003a02bc032801b0dda1ea415146ed8012206c4088369101e12342b991008a2f007405780650547018c0c28de31bea14a4700401b86920adc00484610bca006c3d4916308761bf425d86ed1059006e00e80af00c2017c0c2913b08d5004639880110a2e006a094c2fd22a63ab200dc6d700360024151856f101d006e00e80af00c2017c76c817d227d004600e80af00c2017c00d801102fa04a236bc06500be0f4a151c5b90ebe12e415185f08a2f153c2788d2b0df21b5c1a485170ade15c42b4819f0012019402f875507aa208a3aac75b0eaa1e1c17b8f828eb71fdc21c875a8e630074032805f0e5e0f5421c8730803b0b4400e46ed8dee1c0c75a869906460954433401d8ff602e402f801d1c9a1ffc0dd826d0dd91ffe3fd916522011fee16d87f180ca017c1ea843f0fe11fde1368ece8fe30b340328061001e38dc24e47a980ca017c87e47318ade1cc2394c4af09d10e4e25a84e4856f0adc40542c793a6364a15bc2c70ffe08a440385bd0e5202941c98427056e12ec77742c7858e1ca64ff87f6858f0b1c3d4847b0176029426984bd1bfe201c3f88520858f27f438086c70df21adc3fb80af14520b1c0be872910be1fec5198d09014928ce25a8d04945311ec3fb800f13ff10fc1c9c05f072527f623d87f700be27f4007843f072527f61648f1b100d27c65c6856d1321168e12685a293db2b942b9896c93bf3e1c06381468a9b0da425c854c88db16dc888846d1129064627d819108e9258e125822a8e73258c518834b144903a61d780e8875b3a3474b83ad1d450a6639c810d053127662ed849b1de216bc22c48458b8228f2188ceaf0621116622c884493a73a0c2408e7488bf289c1d2445d8b62117c22e802c83fb062c11e81fc800308e406380010c0124865b68ba1069e2ec2488c5b71b49230e7588eb71ef10e8e1d18ecc8b53334c6a8820f1aad034625b843b0b1a0fe4068832e87ef16a42d68546865f0fe419783f6895b12b45da8573139512b62b884ac9183274c870489d8ae215bc064486d9f3e16ac677483994660c823edcb5b0ad22d8a3e7cb1d0ad62c9a3c9c7c51601194604a8f5f0ca11d86572856b16091d2e18b8ae28e4b2b9c2b58b0c8c9715ac512459386020f7a0d5c64b0355134608288d2899b1a8459e4497884e3a2a246c1bb04da11c42c3908b0b1a0e343cd43df86423ecc7d643cf961e15a458b40fb826603ea1d1d1271de10e4e03283d50fed09860d781b90059076622783e882b30c8434986950cde1bec63741318262041c0828a368263244408688c082470bf4177409f8246133417b82610262027c26881590bb6115c2f7912f179e126c13883930b1a161c2208e5d01860f840ec84ab06f20b0a130c1310246056422b85ef044a09847fd41319df6027a070c55f03f9027e17a82f702b2048c26680e10bb6115c098849b0bde027c7fd865706822f3c268912f07c209c42c68587087a15fc061409f8bb6115c2f6837900e2449c04f80371f72161a130c5db0bda43247ed8d730572126a113c91d0ad224820b1c90b0ad2243a070c2f702b203841e785ef07463c7c1ef82271b76058c7fd88390b26125c2b4887f0cae098400c8e250ed62dba130d0c90245058e09184d1099a056422b826102c50f7e0ac812309a21334070845705ee0bd42f7826107be128c52443df830204740e242618bde0bdc5e782610bb600a4099828f18d90e8e09184cd05ee038408e8159179e176c22b85ef225e17b41ef83a30d4222fc392876109361d2c1bb911f005a0fec251848c8ec304cc016874b837221fa392c1590746089c43f43a38bde0f7c09184cd05ee05645e784d105ea0604070811d0bb6115c89785ed0746126c11281331ff60ae468f81c5044e20e404b8725188a34e46ef8df10a2a329a392cdbb07da20e43b546038ad22efa2fdcfe71749164e2f7878d0751048e22b85ef02b2048c11285928bef180c3c9409f8bda027c16144979a962ed45cf8f6d144912562ba80b487df3d1c5a9426b86923b4a123c67303db18ec3638147077e13720acc0e105ee0bd40f6824704d608a41f7827b092a0564086829682b319d40ac87031d622c6a24acaf71f162bd21f7c9ff1f1627f2176c725059d09ae56389f1021a08a47b68ad2848f07b41f782f50bde03841e782f704d6125c123830f165a280c176810d09761f3c7d0424783da0bd417b80e107de09ac24b830f0506115c1ef82470d4217ec2d2886d07463bc42fb84948bf73b2c1f745f789760494370449794222b3c5a282291eda2d9a135c1ed07de0bd42f780e1079e115c89782f705fa09ac17684bb09a213345e787610e960f7c44e822905d206ec3508ecb0746328c0978ef085db048c0af82251f023b34829426b845207b417e82f704d6359c52b426b83da09ac22b85ef118507b617a82f703da276c4ec89ef22661a5437d82291e3627b20f6c0e103da29747f38a2883db03840f68a9d1fce08a456041ed85ea03840f68a6f021a08a47b68a7a83db0384180827d08ae17bc0fd810d03da0c840af86930d22)) (q (ReplayFast.packedGroup 6 0x91c03a837d058a2b2a1bec2c5149907b65a38555164101d603a81ed059b2d1c2b48b4883db07b403a83ef048f076c16641ed908201d6168807503da091c2de837d0aaa13b4476437d8db62bea123cf1b0e0218ec2de81db059a091c2aa8a34848f076c48e810522ee05640a1827905f6091a166cf1b0dee1afc75a85bd0a4221d425e82fb059907b603a837d03da12165f3855517050df65fb8555171507b616880751d661c042e080a309da2e4408281ec825b2dec2aa8bd2814724a42aa88f680eb0b4403a8f1b0e061a647b483ab014604b2113c10522ee050c13c8246825b3c6c38186990e0218ec37c866f0b7a148c1548321061604b42768569123104b62ab89150dba0414140862d025a050a051cf1b0e0218ec37b86bf1d6a16f41d58523090a028c113837d0aea12721bec5bd0d7e076c43283f706fa214409284870b3245da24eceb906021f12051c557123a199c08286191f52051c4ef80a2890b076c43a84bd059b15d443283f706fa2144092848880eb0b4403a82fb02b20c8434a86fb1d66041448d4075a1d60b440ed802f090a019c03a85ff10a2049416687a91d661c0431d81450ad224c2242c49d05a20b343d481db0b823acc7c386f90dee095433786bf03e6067c14a859904f221440928401090a12ec0cb42cd92522f9c16685c1020a3d823d4c56917dd1ab613e819f1f39127624e8f848cc72cac2aa8b5c8a232bfc11e449d8596127220ac41512ed127633182d1058a2b2c838849d12361444468466385a20b140c08461023a352c69c45118a22269a0d2c1a5034608ec300460d82120b7e2f28fa90fea1be4289859905bd127675986f90d6e1272276c1050a223ea224ec50f1dd10446088802c87b729345e9892900be2c4216cc5ab0a8d0b0e2ec84470b5616bc8af82c306fa04942434171895e16dc32e86eb02e203b43c69110859b3acc380863b0b8243ac0ed802f1f0e09540f9806700ea05142ff8247824a2142120c3011d7108f6873898083fb04141238296831712f4400417b979a3f9c52340bb81762e62095c0030f5d02ee2b6899680071fdc3fd80031e361bdc17780ba81c305ec25b40038ff61fdc2e18f1b0df21bdc340867701c20c3c141881f1d7237241588f95102e057c095818b03ea071c09284110976170c2b8856f0ad207f412086630a4613c43568a1307b6111c23e8003094e195c259849d16d104ae34088170abe2e32070c0e10fee1fec78d86f90d6e19bc56d8ad70f8227cc2b8896505b2233c083846b06a220ec56a40e181c21fdc3fd8f1b0dee0bbc40740e1862e1ffc2e185e50df21bdc340867709da04fc4038eb9101e0a0c7ca88170c1a0ac40c5823d10163e2c58f8571059a0384789812a89db1ffc2e185e50df21a0418b8807101e0ba440b81f50e861ea225bc43b096e13b2407cf8b1585202e7c58b22900f359c59547ff9506296436d8a6a8ff71fc45c847f78fae29fa3f8c56917351f5e2b48a8085df0c3c75a8f7f05de3c5202ac12700a90bbe25d82ef0e97057c0cb4353821a1c2a18bc31714d60c5c1a98ac2862f1d2c17e831715051ef60cd82068f77111c8bd47af81722e3a3cfc79f15b51ea63d4857112f2265c7d389648f532c8c5c78fa715b51bce22786f28f3f2e3c5bf88f1143617048bc4787816605f23c1c1790cc900ae015897688db286c6538f6c80130024236431180120c423b4c00913b11176004845c88b3002422c445f8012117a3afc0091129098600482608eb700245134249801209223aac0091fbd06d600481b48e77002446646f380121bca2bdc0090af51cde004911c8e67002462240c38012030a398c0090f791cbe00487d68ddb00247c8435780120d5a36bc00919ed1a8e004914c8517002414545ff8012447a2f4c0090d4509c60048270880f0024203440f8012103a1a2c0090689145e0048e5c84cf0024133450980123b4205fc009017d00b6004802c8a0b002475744099abe358c2408d2080d701ac6e143d5821a041c45c4231812e08c21bfc573132102960528b6a863304141bf42cd8b82112414182cd0a0a143c2cd42cd8b8211242f086f90d6e284c2848ee8856f15b45cc413793e203962b88a6481772b6c2b48ade80c3109c03040af815e2dac2b48b6e817315a45cc40af8ade02962b58b8c80cb2a0c826899880c70cf425240619e2e1372006c79f026d002600682e3001201843f8400980123e4a030c2d700190026006800905c20b2c16b872f0f5e1de43c1405f82121da200fc2a70b5e332200ec4b1074d006e77e85a7199100461908405019608ec0bc800f8cca15cc310400d801e0024032805f00220034416889107a60f543d491890b06104c05c400d801e002400687a91f26207403180650a9215d400482b711863ae407287ae801b003c00e8009015e0194031806100be061400d8f93103a152470b8e011af632146fa857506563ae4206800c8037029400780bb00ca018c02f801f07aa109c21c801b0a920f842c180b9803a02bc0c2800f0012019402f8e17190a37d46fc8deb081217fa00dc88b0bd23c6a008c009029e20743d4801a801f00240088efd0ba602e441687a905ba003a05cc0b900223bf42ea83190ba6007400482b700ca018c030801b0f521cbc3d78813060e049c6c18d8f0a523652008c0110012209c3d485168547) (ReplayFast.packedGroup 6 0x146c27d875a84e316d401782410a360d6c1b6908f03ba1da2120c4f90745077675f8db70b0906c621e8431017d02965b085531655024e01f802f0bb2337477c84f700a2024c052916b215a07741fb40a5807e31cc04980a5007d024e01f8cdd1df2014427b85b5005e024c66e8ef900a200bc1ad85ff00a213dc2da802f03621162052ccdd09ee0d6c8b64093812645ac2278736812716d41b9833d0f420b041ce406b9fae0e2202fcf1b0e061a6437c86810602269c7138fb6807f0b44052805f007e0b2c03585df0126183419f852100ea09c4162826d0b0e1e7c2ba855304810cfe227883319fa076403a844d06ea046419f89ea84830904585427184e2154c1bf8b6a84e313044e340a58aaa153c01f805f059601ac03a82d107fa024e0178a330f0e1d547f0403f84e2017c052843f20f20b4403a803f058a352c08e8cd307ae421c83889af01262e7a1ebc8ff012622ba01fcc1f007e0f5a138c05f014a41e403a889c814b09c4309855300be01d4052461380d609c45e68fe7058a291a306cb570aa62c8a241c7e308763f4c06843fd8ade2db21e8c5551de50e262b58bb086170ad47c783fc8503271c2b68bfa84ff1d5479580be83173bd488d405f87a2062c1658b4f00be1832019ceb30e061a64190830b06121c0431d86f70d7e1be433785bf020a45dc140814713be3ea413f85990066184c1c58389098a120a306c60d123a2fdc08281fb160113b63aa81f280bf0f440c584ed0aa62e1402f86dd175615ac5f9418b89da16fc2a983d10596062c5ae8885110600462f287030d321c0436384d909ba00447c3400f8c46003a0c5c18b09da16fc3a0418b80be13b42a983d105962c8c316818b168d18b67508b310ad62d62306c2c514810f6e25e885f0ce2136202fc3d10596017c5808bf70db62d3a02fc4ed0b7e0f44168805f058a0f6a02fc55300be183436d87e1001d183630682c51175183636d8af120e2235202fc5bf0596238c5668b3d00be0b1450444ed87a201ac58583d100d60b2c5ab86db17fd13062b98bb087a301ac2a783d10cc601ac2a782d107a2130449682710e52251c27644c18eea24b21e8c54f00d61304168891f04e218345e4862d123e16f42f287010c761ec42b78105175a051c21c8ff706be019c15a83d08c1b153c03585bd0c1a18b2260c2d104e215542a7806b09821f1406d800f0f52062c48b47c581b6003c4868fe7058a22f2260c2d10a9e0b2c03588e5098216f427647b19d422182394cea10e511ea6750856f12011dd65eb90710cc51ca62b78bba8dbb10e41af8c828ccf448c86e4663858a2942316c2c5148513061628a0a84e301ac2a78555172e01ac2aa854f15ba15542a7806b05962c941808eb90ae215d405a899280b300bc138400f9e361c0431d80590e061a6436385bd09b213747c38321098613040658309001d09c6138858c8c33227c119453988463c12290cb910aa62ffa20ec197083a13f622884b118d112de017826710aa02fa113c02f044e4642242c5b708a216c21fbc5b70a0a1cda1cfc433088202fa08bc8cb022d0e661a48ee8822f17ec5154111822e04421cbc4b908a614143ad836b074d0df622180be8583150429c8b150582347a0d2c83108e501d6017837c80d70b2c03a806b058a05c412386db03490df621d81598dfa092425b406b82b201aa0f6cb1f0aaa2cf2035c0750cc6076c035837d00d615d419584bb08ae15f40ed87a10afe176401784990eaa02fc15c81ec82b305640ed806b06fb15241cf802f0eaa161a161c02f0afa15fc3aa802f017e110c2c641638b12070c0f9415980d6076c01785750afa15fc0ac832b02c602fc3aa84bb0f4207b622b8cd9006e17ac2c684a5087a3fba0b1c06b0aea0cac25d816282b315f403a806b05a2076c01780a320e204b42db844f058600dc0ac8851026607b4398415981460bec0828158858715f40ed87a1005e17fc0f6c02f210242343aa90ae82c70ae43ba407780a242ba03ac06b03b600bc1cd886f06fa15fc03b80be80d70b2c0358163058a01d40b8d0c1141101d6165816300d60b14123807502e215d475c8301034b27cc2aa89f882c70b2c03581a50cc601d40ed82d1072e07b42ba8163086a1e1c39441ed9e361bdc35f81ed0b7a176475c82fb058612bc25284a7026a10048c5439783b612ec19585750a9210840b142278afe02fa0d2c06b059601d40ed82d1034a089c2ba817182e2058a113ceb906020bec78d87010c7616f411388d50aaa233a16fd10d121d06960518485020a056417d85c11d6613f41134171886a16120b1c1db0bb20fdc2a385490b3e25da035c06b059601d483c82c5206d01ae0b182cb00ea41e416882c50bb205c403585bd1fce2cf44be88dd03460e5a035cb4511d22d345ae8987159e068c0354163859601d4168843f058a17640b182fb034a1ec478d4163873216f40ed82cb00ea0b4416285d91e361c0431d81710a42058c11382df122914862ec82cb00ea0b1416881db073205c478d87010c7616f47968163844e058a1ccc2cb00ea0b4416285d9034b0eac0b883991d661c0431d85c1093a0b7c48981051f0e05640a381a51f510b7e08682de893b24a46358bd28733246c8388bc486fb15f41cc8548848f28842aa8a4c80eb01d412382c51cfd091e03a8247058a0b3c2b48a3a848f))))) (q (q (q (ReplayFast.packedGroup 6 0x89e4618fc920a1078e2b682ce81f3161c0f180f882ef0be466e84f70b6a175c43b841b09660f5a06cc0d9044e05dc123cb790ada262a113c6a100c905de06c80651df206f466e82730b1a109c6918575033e0d240198177044e00cc0968fc91442285c7368a1881f31614283854881b30194350806500663be406c82730b1a109c6918575037a423c0cf80f9048e3f5c8124247847e3f245168a2f1cda28e207cc06519ba16342098ef900a213dc01985d701f108fe4aa856d1535036603286a100ca3be40cf8cdd069200cc0de827301b2089e7eb812d03db3f2480f40d980ca3374139858d0826348c2bf857d0066089c2d3853f04e61634691857f0afa3be466e805104fe3b9c8908a4901b217bc0f6422780ca337477c81bd09ee16d4019841b04fe0f5a0f6c3730672152465e857d0afe160c11f831b066105de2eb80651df2337402884f70066423c0de82730b1a104c07c412d82ee299c09682ce82ef15b44a68933025b09f414c40f98b6a00bc22b845d08360a441eb80f9071d028e1ce822a80cb00cc0328845064a19c40518b9114fe05dc59186dd0bc9028e338832500ca00cc0518227152e04b435181ec844f0194338822717ce12747f382db048d089e03283250ce2028c3948033108a09b42f286f90e021adc3a086c5218e089c5a78fd716611d067c58b468e5300cc550826d1d661be438086b70d8a431c5548fd71515028e0bb82e105ae028a351c26d044d19c601985df0aaa000a192c671064a1a8c8348f8b04790c9616b867100ca00cc4228663206e179437c866f0f8243920d0cb5d18062734588817183ee0c4a051c03317ce04b412380a303422ada032c32502e2019404f86ed836e09b43a182331b76092c0f946dd8e061a6446185751f1a43ea192c2db02e1089e7a788c282ef46447e3857d064a198406e822682e305c40968fe7048d05c636e86ed1f16019436e81770dda2cf40b88f1b0df219bc3e046ed80661b9e4f38fe7152d05de04f81768dbb019404f80330aaa05dc3eb8f8b1e361be433781ed0f8205c20bbc02f23223f1c137857f064a1bb4198406582ee0192367c5550d4700cc331417785ae00cc2ef80030aaa05dc35189811f4e25ba351c0330bbe000c2aa856d16b21a1e7d38b0c82ef00cc2ef80030aaa198a032c177048e41a4019855500c919c62aa80e48c6315f469141778ce205dc07286308ce305dc2aa8631a06e00cc331827b0b7a352c3fa4177827e148c019863105c2039450d817714fd18c609f8523006615541708663206e05de78d86f70cee3ad437c866f08f609ec7e48297047a3de471791371dd605dc89e86311b81198e4ac856d156518b67fc81f284ff00bc13f44eb9316154c4d840c99c8603242b58984886b116c290403f86ba00fa1fbc36300f2330467341bfa11e06fc01643d58a0a0f5204cc4f909f6044201fc4f706de0fda019c03f006602647f08275087e408c0178fbf086a0b441658f5d084a126e0be84ea886b09d43cc80be813300fc246809887ab1d6c66440998066026416282cb06af0be432441c58c262ee42b989ce82932e4c2b68992813300fc246809920c2126a04cc03f0066026424182cb058a126c22181bf0c5a161c0a4843522720f540df80a10a3616b42d2917105a22a24200817d038905262da802f0bb60d5c09987330a360ae40a4462d886a00bc3aa449b807e00cc04c8483058a126a309c56b0ada032224dc47107ab0d241ea40998bb2337427b81db18e60d6c04c90ac87ab0f5480f810d20490d5e2ed843b0935026677c8cdd00a213dc2da802f0d4500ce04c8033007e00bc1ab802921560d8c30984b106190f561ea86f91e3640aa04cc03f091a0b1404c461388e207bc6734099806600fc04c8547a03e13067f3902488c70f54797445fa03e2ebc81589a71dde45044b5443d9d723cbc1fec66f0d6e11ac88c43d58d6e11ac8124389a04a400480f427186c60e220fec5e50df21adc2358fa9200a0b3a0efcf3f08c5058e2ec857f03be151a052c3fd145502661b08f71133610e47698093a2de236404c86e71c1100ce049827105a2117c1628033014a45540b1882b172e2e2c41785bf0021058e2a9843d125a2fe436786fb185e07f2019c03f05a2024c138845f0302423c01781630f9e13041ea916b22ce141401685210c2623bc40c8815143200cc5be46139e361c0436386f90c82136400784bd11d90f561ea88ef16e641c450c43d5823a3c6c37c8641001e23ac1ea8d3889370cf4120849b0a360ce41eb44c19e361be43208b87001e23ca0b1c03f05a2024c138845f0302423c0178553098245ac8b38505005a148412b8df502c60edc64245218bb645ca260c181023a24ec69c445f84e6451c691443d8aa62fe42158bba88632ddc7f38a1c87fb15ac16743d78a3639e423a43a389a63fcc5064183a246060a1ced01b045d099e1338330864b0bec1928f4f1d710e268b5802f0a3616ac27d845e857b11d41b7873284e3024c01f82d104e20dfc8b782cb03020b14544838902c644fc20082bd074607cc0dd858d087a0e721d1c27504da0e7604c81c482c707bc03d81e903e211c4891816287130e242a9890d117a3cb448b4389917223b479688ea86ff0da43438f9e84e3024c01f802f211e45bc1388133005a1ccc19fc35b0a350b068b583690a9a) (q (ReplayFast.packedGroup 6 0x68642180ff04a208b40f080171c49060e007826d03061632066c505019a046401683550621033606684728307003c001802f016a15fc1cf40cd949e1d6a064c26d036e08cc3a185b914a60fd415340b384da1a840dd8ed31fa202cc07f8fc7079607ca059c84301fe08aa02cc00f00060324059844100b10326064800f1df6000a064c00f000603242198fc704da033429c85888193003c24680c8822f09b417b81830e85032600780030342032477d80cd801e177c01980cd05ee0ba2066c00f022e09b401980a3019a060e07f81b70c59045e007826d019a16e417b8743036e294c30c82a6819b177c01982e88193003c00181a10192060c0668003001e00cc42282db04da177c2c385750b02094408b8842819b000c0078183019206840078033108a0b6c05a8575019a045e0cf81c51d72045a0e2c0330e4615bc287856903fa2e8c08682ce819b003c05a800300f209b40f981d70a8203343cd41838192000c03c843918ee000c21c802f04ca02fa0aec96303e503260078003034209b404f81c50192028c7f6812f816a003a064c00f000601e416d809f038a41e4136802f087216248838c830aea060c7f683490456067c130812f02ba03f401990b70bca10f437c80c907f9071603c826d005e1f2c1cd843921be033466688890466079439841a1a0f20bd41708281007300bc01c919082ff1c6439640758b7e01d20bdcfdb08260f4a064c0330e46153c38c400f800605ec007843f0b1a408c7ae84230192448c21282730935032621f8f04801f05ec001800f034207148154039a27205fa007c00302f606840e28033216e091c1b18ec308e2067c01c82710066179437c864100060eac0648baf03da184c00788c88073091c00181a106c611c40cf8ec302f6199c0e28033216e00bc691827305c216342138433227205fc2f7803908bd091e001817b034227240e2c4391d4212e41af830b1fed06860d0902b03420c6c019817b216e03247c585e50e061a6401986132266299a0d0c31b02f6000c0198325038a06842a78247157506860d08ab6838b000c0bd832508720c6c01981c4864b10e44cd809386c2024a18dc2d7000643b418d8745033e0e2218dc00321da2722133c2510b0d05fe0bf8266860b0d941aa828a85232ce417e8aee850318c425b4247850221020e2c2470a2105ee0bd873f038909e635b8ee92049091e3db8226838b091c0e28003006609e4140ceb113921bdc21c8eb5050209542c485751ef243a40d042819d621c0c34c90fb063e06842b8870484f300cc1134247838a1442113c22712b215a44ae42278ada15c455941c585ae05ee001817b1ee2407c001817b1ee242ac260417b9392000c32e805fa07e3f62004c9550ae22a5a001c009000605ec02f823d0012000c0bd84830006017c004817b029216fc16b81c50ada1d5c3a9898f002225e20e2c82510422e240088b2680bf0024001805f02f700cc0b8c2f70e8606dc13680ff046607cc16d8dba80eb17042e18aa280d72ee40b88a8c80bf002402f85530389017e03a8227048e154c0018009037a0b6c16b818104f2377a001c05f091a01ac001405f80d608f40bd837f00bd05ee09b806b801201ac2aa8553148e12342a9817a82e3268c599817115d101ae140848d00d60024246820b0aa6036c2aa803310e62ac41e885c304f645dc0328290858710ec1b48fd71f963b1a140c05f048e00242a99167211e00bc28281c51f3e017a123c5530aaa0024140405f848e017c00482c316ee153c2468b748587091c02f80090862153c246846c85330434832406b8aa615540048bfb04da01aa148c92305c2183202fc2470012123402f4247852243341488fe7048d0a462a9800902f6154c0048fe709d615b45ea42278aa60024019822684ff2a042b6895084f3170c2f287030d321be4340827904fe3e9c4b8427f8ada04a4589427996be15b44c14227957215b44ad417b859e15b44a2405f8aa615540bd400980be1a8400480038066177c001405f844e002402f8c67047909be27e86ea847b08f44c4856b132908f62b6857316dd089e004813682ef371485c40659d621c0c34c87010d8e170c1908303060a3e1c26e842d08521992004c00900ca00bc13685870b1a04b62be857f06f9019600486a100c903e62db86f2815b36ec0f94065801201942aa80330e4602d42ba8eb900662d746b38ab680cb00240328009232215fc7e3857d04de0bd40d78209045e034c25b4065a32215f47e382691e7a034c222809704963eea004c05f00ca02b466e8ef900120b0c07c400999ba45ac77c802f09ee175c0048cfc815b019477c81bd00ca3be40cf805f09ee42840f680650066017c27b90a1025a02b4032805f09ee42848b5845109620e8c2be8177094a105c210902882ef3f6c7f79028815b13dc8508ef9033e02b413c817683bf113c25884ab06f21212096ca910ae62582032c0650066155433187231ace08f2032c2d70d9e09cc81b85c30aaa3f242f286f90d02161c2ba80650ada08546018817161901964e6896f061e3ae202fc0650d42019477c81bd00bd036654a8d091525017e06c80651df204b40cf8033127a3f245378a5d12aa017c54e412d80ca1cfc09641779e363e7480f412d80ca03640198ef9033e33741a48177108a03e42ba812d044e077c7e48449147d) (ReplayFast.packedGroup 6 0xc03a85e10dee19dc4878bc3019b1514579401f8df21adc5a088e710be2d22008c01d002203340f380c9039a007c00180750bc21be435b8ec3069243fc74b827f03da15b4774895683db2a4c1c18a98839b000c0f380c900ea178437c80cd003a1adc0e58569118e217c55041cb8ad22a5a097c4490b8604ba066c0cd1d621be435b81e7003e072c76183490ada3ba423581071159072e00f80cd1d621be435b85690ada22bc42f89ba83530e0c6c340cd83ce032400e80110006007c0668ec321fe3a5c2b6898b13560e0c4d840cd803a3f6400fc1e7019205c4008c003019a079c064801f0022089c0c3c1bd1335004606680110ad62a1a008c003019a079c0648011003e01d42f086f90d6e072c113401f8526082c0db826d0e8603fc70f8e3f1cce061c11c81cd0ca618542b481a88023007c00181e7019201d42f087030d32033400e856b06462a1412a87b90f6a0eac7eb8011152903360f380cd03da12340de899b0ada15ac4ce41ed803e0334001856911022bea066c01f003a079c06480cd1d621be435b800303da072c2248eb10df2170c1238283142608442798922848f15a446a41ed85be10e43db891283970e6476141c98ada2282097c4f504220e0c29a82ab1b0d03360018127027636aa00fc003003e29c400e8a6f118a42d42f086f900d71adc42f401f83da007a01ec56b165d007e85a80030bc21be435b801d0bbe0ba400f8ec30692123409d8dab0586049c77488dc803f000c00e90b50bc21be435b82d3003e0d242b48b471dd22cf200fc5df00063a3417490b50bc21bfc35381cb0a220a4c10581b704da1d0c70f8e6701fe00f412c8e3f0cd20724327401d80d6007c00e812f019a2afc36d8a66819b04bc00e806b075607b403a80030bc21be432085b70ad215ac545835f019a091c75e40cd8f7e03345544247886e0fa420184a1072504be344801d80d6007400fc5df05d206f4051401d803a007c823801f003a01ac1d581ed00ea15a4097856d0ec61d9c00889c2825f0074035801f048e408200fc06b075607b403a82eb025e2d64492887d10f6007c0088bf2825f007428881ed00ea01ac00e82eb0756000c2f087030d321c0431d832306420c0c26f8003024e135c0a280310ae2180200fc12f0006049c6d5401d8bbe000c0f6806b003a0ba417b81b7199e04e400f829f0ad2238c0938304803f06dc17b80750bc21c0c34c86f90d020afc2b4801f1096235200fcccf0272049c00f81811af9007e00f80fd09ad0afe1d580750bc21be432082bf0ad2215c0668bdc839713d42bc81ca803b079c17b81b7199e04e400e9103060b0afc0c08d7a803b01ac0db82eb05ee3e9c00e80fd0615007615387e9060a0072185c00309ae235a175c0031692220457e42c38ada25fa14fc569168d07f616790a703fa3f24780819f01fa119c2b9829e80d7079c175830b037a026403590be83ef15ac85e40a18ae62572035c2c3061606f404c82eb03da01d400185e1014201ac2b58b1c80d706f404c81ed000611d484787970ad601ac562820712f62cbc0fb83831ca1028638186990ad606f404c800322ce028484782071102259c19182550a850b0e00181d7061606f404c82eb058608f204cccef02960262161c1ed00ea000c2f086f70d7e19dc19282c31692239c88183830342122424385950a6217cc5b242c380060b0c440914112e5026604c8466864b2fa44958b5f0a8a2c4a185c2eb044e0bac185831ba08e15a40018311910215b44b7430b85d61444001888112e615c458642eb8bbe0ba40f6817085a715a45ab42bf85ee192214fc7791205095e12b83430741090627b824084cb16ac13241ad81ba06b2145c4f9067d0a2615f8a5480bb114c1ac400780ba001a140c5cf0d8500161db800484e300d419a4265868e074a125c0dd07b1090e8138fc8846315ac50141fd800642942f341ed8192079e2ef82e8839f041446341af81fa051a064c2db0191069e0018abf16ca220458c41838b5e0a7c0d7411b89fa0f84073841c81930b5c0f681a705d607f40f381b705ee073c0c182a7023603220c1c1830461069e0f681fd034e175c1cd84ff01930bdc3a180c904ca08220d3c24303da0b140db820b0526148c00183150e86092c0d3424383da0b140f386a1199a04e43a1824b04e1069e71f8e851c3e3a340c38243007a069c2648fe884630bdc2dc8a5304620a2a130c34f069a23e20fec1ed05ee1bb20f3c1ed05ee06dc0fe8260839f06dc12581e7039d09c618a80031b5638fc74282ad0e4615a47d1426184da05746dd823283fb19740fe424786be11441f441fd83da06dc17b874304da092c31641ed8e7e0b6c0f6415988761d440ac41ed85ae07844e487e30ea23f5c2be875483c3000c0ebc1811c0106be1ac828902220cb414541a1824e1d744314183872a196a097c13905a6115466440cd8c46004202cc5e51f0e1be412a8641208a08ca01cc0fd0039003e49488c7060e238a001c0330006003c02c8183007209b43a1811708723fdc2c48f451fd9028e1b184708073003c136858d0006003c83c8183088210cc05182e105ea00e2051c0030872003c136818300b216dc01985df005e123409781a1037206bc28280a30bde027c06684731dea177488840a3801e000c0c1826d087204bc22084331fda028a0e2c2390c01))) (q (q (ReplayFast.packedGroup 6 0x178c381869919962efa04cc56f0d0d021e2468fe5003f007c00180870ada1a943ca4087891a000c00f85690e461e5200fc01105b6007a032c4b90229007e00f80650006026404388470b86178437c866f0319026624680878276000c032801f0972113c04c84728047022c0438023045d007e00f8eb10e061a640978ccb205504be00f806502ee04bc2b58eb10df21a0404f87030d3207044258ccb15dd04be097801e82ef12340c1856902ee192a0c1ceb10df219bc37580fd1e0e3f52059c09f0165007e00f848d200d04be2b48fa70ad62b9a032c10100c901e61b18e7d0749019603c81b700ca01ae3a8848d01a10196032807900d600440db81cd030607842e180030bc61be435b856d127a24fc0978c091dd107862e180030bc61bdc33b86f90c8209ec02d856d1fce262c0d789ac839b123403c41b780f206dc03280790b86000c2f186f910d2067c2b6856b08e212341a48279133904be2e180030bc61bdc35f86ff0d4e15b449e8945025e24e20dbc48d203d019603c8011034e01920d9c4d9176605a2032c06500d615ac7d389f480cb01e42e180030bc61be433788691e0e067c07e8065024733242d5847480cb170c035800310d2067c03c80a30bc61be43378f0701fa119c2589151019a057c2e185e30df21a0409186f70cee09ec2b5856d00b62b543ec806515c901e603c85c300d6000c2f187030d3215a42ef832105fa2a9a0bbd011202d01e603c806b0b86000c2f186f90cde15a40bb81b71e0e1eec83941778ad2170c00185e30dee3ad42ae85611ef20c4c588407980d601e40bb85690ada04dc3b389c30ec601920bbc20b00f201ac2b4817717ba215c42c806516fd05de2b485c30006178c37b8eb502ee06cc0dbcfa713f106ce2e185e30dee19dc37c864104f6016c2b481b31f4e2c020d9c20b035f188c0324177970a42745c8407980d6000c008813f075601e432e89c9041609b42e18cc71cce031c31986170cd6096c181823902ee3f520d5c14b03660e5c7cf41a782960b02035c10100d501be847916722d60f52035c06b0b86000c2f186f90cde1234037818d8ada0632068c0d10fc63f5c20f8754831b24dc3e0897c80df000c037806b0b86178c37c866f031a16ac229845508ea067c0df902d0f010636337856b19923e7c07e8f07140501ae080806b0277000c2e185e30df219bc2b48a090f822cf2035c003210a170c03540998b86178c37c866f013101be037810185b60042037c06f000604ec0d385c30bc21bdc35f86ff0d4e1be435b8101140e28045028ee9025e0d2466e8a0a8203140c2e185e10dee1bfc35386f90cde3c1c816819f007615b477c87c102022c7c59d87fd167e13d41c1818d20b9069e09d81a70ad6280c2b683691da624da0d3c5030006170c2f086ff0d4e1be433786f71e0e40b407e819f08ce3be4783803b0ada15ac58e87f9165e2ccc27a838320ba04040c6c535089617f40c681aa8277000c2e185e10a221bdc75a856907de2d1c1368b5d10ea12f408bc5751e4a3bba037c011000601bc08b813b030710e463a413b8b86178437c82310cde1f0480c4117a1560fda037c0110006144408b820b075604fc03c826d1ae2331c733803100de031c12f411781fa170c001806b8bc61be4337806a819b11448968196819315a4841409981fa01ae2b48f07141100762b488ba8023000c008801d14f214746a6401d83c20074035801103ed01ae21d875101a23f5c3f18fbf04ea107c05f401d8022000c2468f590ad22adc38f8d4c802300740088f8b034d01664e2842b1349004602c80110006170c00e85e10df21adc473898500d62d04083846b069215c47618b5880d7004400e898500b214440de847106d2390a02cc0110006170c00e85e10df219bc1678f0703fa3ec2008c01d002202640f3806b036e027c2e18f8b17b624c4083805880d7079c0db80990022027c1368dd90b8603240c1806b054d03262e1801d0132123400185e10e061a64665906a8133000c2e1801d0bc21be433788e70e6a0b3c2468b590ade20ec59a40758e9605aa00ec5c303ce00740de8471069203242468075000602642b6856b019a120c0eb40cda04a118c08388aa813306f404c856d0ad622044b3407583ce00740de8471069212342e180750006178437c856d0d6e25f43e688a680eb12340de8099003f15b48ab401d86360074064807502e100762b4801f1d621be4337801d08c2000c6a58f07110227e200fc01d0006170c2b485e10df21adc00f88e3020e11ac0668b23069620ec59840cd8ad2007400f80c900eb09b46708116803f000c2e185e10df219bc47190db1411007600e8003003e15a44408af080d703f402c401f9e9200760f38003003a007c2b48310803f144400ec0c902e203240088ea1022d004600e8011003e2a6c4648c6b1549007e0f380c900ea004400e80030bc21be435b801f00d62f0c48c810708d60d24761406b83ce007c0de8003019201d400885e10dee19dc00e806b2196182a035c90f019a2d0200fc011003e26fc008801f0e26000c0f380c900ea178400e86f9003e01ac7ec401f803a00440f380c9000601d42f0801f039a000c03a85e10e0218ec37c81b705ee09b43a180ff03e638fc033813b1b560aac1568e8503da168c48c81af054d07b622481270dde24ac2788924839b) (ReplayFast.packedGroup 6 0x1e2401d847084570f9c0b7403d807a2d22108c3010bee221c75d855f059d07e624681f883fb090423a41f980de151a01dc44f06ba14841b7835d0075046e13786eb211a0cec08d41f789a6452c212858a83db113c67a81a5109e148408c41e78cde42420f0c4191fd9077608681cd8b22394c2f041c18e8a00420dec2cf151e1cd4481417f8c3e3b22091c123062e0e0c0bf41b792a21f0449c41b1822a227c0588208835f1bc4053c195014d06a607e854c8097012c13141a783621622037c2c500dd061e8848c7682e32f947948bd0825f1c343788500812b00b439d80eb093101be097806f0e7e02540b8412f85ba0b5c0088bbd05ae0b7403781bd00221a2c23a84f90e7e11c418a82db030e077405d8e851cea04bc1db81c3195d01be16b82dd00221a2c0d3806f035e07d43a189d680df069c16b82dd00221a2c0db81a90e8607d400883210d261a0440b806e836f0b5c16e8011079d069e16b82dd034d06be58d8ac10cfe3ab2094c129070a158a0d5d00b1fc506a616b801105ba230204ac1bd133616e417b8ed31d96422c1b385ab0b4a098c04a8114834f00443ed418d8ade241a037c06f157906266ba81ff0b09060e0c18ca9076e39aa0c1c3bd075e32aa0bbc04500f505ae1ee80368297052c18783071589052e52d830114d9032606489d0827715a4603412f9cea3a041d98e8482532c245aa82fd155d048e0c4888f061e297c56440e9875a03a474483b31d0d0456438822a82171d3c39341038022230206bc0d7046504061c08e3281b315bc47e4087810e24ba068c92f0ad62412064c56d180d02ce2b489268143309c24c409b813602841dc83bb198d028666183bd1d45026e7468e89077e32ca04cc04f06ed025604d80b10c69021e2b688b480eb0794856406f8ad22ad2032c85f020e40f202cc63d028d00ee39985ff1a5100e60fc82fe803f09b40ed80ad04650046080801f00760b3c01c801100de069c7f38a9a8073007c01d8ab3007229e42b78a8f157e000c7d687030d3210ec37e84bb064641fc354403980220b6c02c806f003e00ec0088003059e3f9c54d836900f2067c01c8f3080b3007c01d8aad002229e40378ab300b2019454d83e30f8e1f2400185e71a9a1be438087030d6e1b1c34c84dd09b20c8c20281790476032c347862b0d62197c5339133085e3d042654065955a000c0328aa50b823bb425e8abe80b301bc1f1801f00762ab453c82cf0ae23f9c54d87c70f92000c2f38d4d0df21c0438186410d8e1a6426e84d90646101406584bb02f208ec7e0861d00b2042c30d807480df00ec00f8a8f0142123401d801f17c500ee01d806f003e021c37481f680df004416d801f00de15b404c8087891a021a037c0110076021c0d3801f0ad61ecc03740878ad2007c53a8003156e1c8c1ef40798296119c677805b821e044c399403b80220b6c02d801f007627947f38a948077016c01d801f0ada25547f3893280770254105805b00f2007c00185df0bce1c0438186c70d32021c01d87730eee136405984dd1a9a0c8c20289dd085a08ec3c1403b8006007c01d805b00f202547f380870bce1c0c34c87010d8e1be4320820b07c6177c3da87b901660c8426c8a7d09ba0c8c11d8179097610142168fc10c3a0164085861b02d6057c6c8409580b601e401d801f0022000c0648095152a27947968a9e819315b400f805b013325544998f2d12ad02562f387030d321c0436386f70d7e1be435b83e3027e021c04a87730eee27844f18f291dd21364081834909ba35341918405097e337411d80cb13d2189c0d48620812b02547f38a92812b179c38086c70df21adc04a826b1dd1025606c8a9c810f276c7f38a6e80f3016c00f85690dcd016e01d837f0076007c00185e70df219bc2b4856d14ea2aa44f3805b154239cc07e8fbc80b71f0c3df85e70e061a6438086c70b820c8426c8f5709ba08ec20284bf1fd500ee00f81f7091a00ea02cc5e70df21904798809502dd00ee064801f80220b6c01d801f059e09ec00185c300b61c2c07e808710d2067c23384a901a2016201dc01f059e021c281800300f200ec8a0801f059e09ec00185c300b61c2c07e8869033e0164043810d024626ca02cc10100b101e602d801f214500ee2e185e30df219bc81687030d321a04094803a80b3007c02d8087059e170c00185e304f61c2c07e86f90cde40b40cf80990e021b1c02c821b1f0d01667f389b308ce01e402c823c813326147f38b4108ce390a043c5c3010e000c2f187030d32016c00f809906420bf45864099800615c44408972810f144402dc101010e082c00f85c30022000c167827b00b6140c0d580990e160bb401dc5c30bc61c0c34c86f90d0221a413d870b00760bf47568237063d0266008801f010e0b3c02d81ab04f6170c001811480b7007c043809900b60b3c13d85c3000602642f187030d321c2c086832105fa2bca02dc5c30006178c37c82cf04f61c2c07e8869101a016c66484470dde142c343405b859e09ec2e180030bc61bdc33b805b0df2190410585df02563e9c0d78b0481330b3c13d85c300062d6404c811586a62d0204cc09904f6170c00185e30e161be407e866f199240b42238a0e81332b4425c827b0b86000c5a985e30e161bdc07e8eb519ea2d245228b64810f123400f80870132007c04380030b86)) (q (ReplayFast.packedGroup 6 0x38656d81a101c22e440958b2306020c6447882d514fe04dc5c8812b164626a438a84951ef104ae17180e185262e445c7812b0b7a00cc2f1910f1eee1c04381819f01fa1b1c0528ca71352041425c8b2311e233d407082d31a122e120f1c585060616320d0c06f1435028e0dd86ae80b739fc24681e31281002e3c9805b00de27dc3ee807500162c1c0fc8312801701d4051800b03760c5a051c05b0486298202dc31100b60bfc03789f701462c040d0812d0df1028e05180751ee21d82051c033160616fc2f186f90cde016c17f806f13ee028c0cf810d0535028e03789f700b60bfc03a80a3133604b458040a395ca011c3e9405b80b6028c3c941a180663eb458440a380ea3c8c583803300de27dc85580a31606067c2df828280b701bc4fb80750fbe0684580805b09a1068607e8075101a1f9203ac31b00ea2c1c17f8ad903422c0c2a9806f04d1068603a82a705fe1e4c66e83491d8a068218dc2e70f260a9c03a82ff11a601bc4fb81091d560d24769831792da15b458242a7834201d417f810d033e0a9c583807505fe1e4c238834920ca3c8c3ee42a780ea0bfc037800304d307744fb407580ea2c1c3c98ad900de27dc1348a610b86090c58185530bc21be43378fff21220a7a121c06f048627da134c79304d2319c3c986a113d909a603a8b0700661e4c56c8b03054e2be413490d0854f1e4c03a8b07054e1f7c8b58231037d01d63c9822900ea0c4e17388d283f307e411482ff20862be20d0c06f13ed01d657c81f915b23c8c8b58a6100ea2c0c1c1806f13ee0684336873483432be453086770d7e0684171812880eb01d477c43119e462c1a115c0030191054e1658b5a80ef0f8c115406b8ad2235a031c06f0039010e2c18443087e0ca403d8043002e1e6a016c4af00c634140358313062212bc0168029149100b6257806b06260c4425284cf225e054c0aa87550b1a161c207825102360c6c01680151dce45a40f78e32805b423c18b807700590c6e246806b04790c467ba8310862f11c428d84f9037d0c4e228833c862312bc035806321923fbc2744139857204e2124d14508e9018e124806309c24182124c24900c7018c5d3424980c63be4188856504910c462c280638876138c270843f0e36018a160c4f90751018e160806286173f3c197430580de278a0e4c53309b90076167801d059e12340e4430384aa15d46f64279860209e217fcbcb135a12345e3414d829a253a078c11d023203c41d042df80de0462132c55705be156210dc0370b11064661585f082ff17542d98cdd1ee213dc1b682650b6211740c889fa828305040bf413b8c86191c13b869704360a6a064c0c9091a04ec5fe42fd9a9602b409842f7897a1b9443a42ed80de0b3a05fc417017d0bae0378aca85d3005c32a42df806602b212dc25b1291086e10d832285bb42c400842b18b920ac48898f1480eb13dc2e8807485b719bc35b82da825b1adc337812c85a70b4c4c68e9f091a2dfa16dc2970b3241ea169c56d17010b162f18fad0b7e2e5a161ca1512bd0016206800485833fbc2098fc4857f2e545ce8577173101462f78f628097014402541018202026a11cc4bd0e2e21d2015c02b02a900160638239000902f604d84151c6502c605880bc85570a3c77b400b9336002a153c86d00150a7e233800a85073dec14d427980663aea13ac5ff08b109ae4278db880a70a3c029405b9976016c40440cf8aee0b3a01fc049019d00ee846803f007501e603c804684d31e5c87f851a84cb0d6c1b685fe84bf04345ec425b821a26d20fac84f11650176427805c83370d3c51141138892172c2cd40fb826a11dc1fd407383360452029c45b01f5009603980528027004c012837722e9014e04b811306d6014a056c011000601bc2b480ad107a179c37c80ad059e19bc12d8f0705c23ec2056d06d0ad201bc16780ad1f5a1be4340866f04b61f04434819f04d207d440b883d15e5096e7f3883d153509662ba86a9037b12ec37e40ad80de3eb437c866f0dee02b42819037044e1f041778fc2815b15c42b48972814b011c0de822b176e02b401980a5008e06f41158b311f5a0734573422b808e232c2de856b015a08ac01981bd008e178c0e68b0c845706f4052804716b107364d48702807300e413141bd837a15bc30141bd8ade02b401980a51f5a1c0c34c8569166a44cc575412d821a0a6c28a8468815b0044052c0ad107a029207fc42709b902b617082cb000602b4037804701fe352c78081cd152d03fe2b4856f0bf63eb437c866f037902b6001806f1c9602b402385e30df21c0432086c7159629045128d4b04561372056c2cb015a02946d78fc7025a4642056c273014a09a479e907905c203fc056424788e606941d0844d023108de5188f07152d06ae28181aa819b12c40664231805210d2108c41f04c907e63f78efc8343173c0d041b18b8e1962052c047139100fe2da878908a2423445f803e808f3be40054039808e06c2005c211046207e4051874503820aa4037800308e2251c2f086ff0d4e1a7437c86810cde0d240528bbf15de28ac5d48bbb16722dc47cc8fa104fa13d41e08383020a00e429a800b078502964a385e10df219bc052856b163242147d04211891a01bc3a280030462251c0fc915908ea178437c868109621e340af82111eb508c60e081f90146) (ReplayFast.packedGroup 6 0x179a029c01f00420c74008807301b601c4029801f00420c7400884f71df2058c00f8003010a020c7a98f731cad01c600f8021063a004403980db00fa0204041807109de163c2cb81830df219bc340807f0b6a3be40cf824905161cdc1798295036a1dea03fc0210106221488b87e080e3007c010831d002201cc06d80850106159c2ba8071003e008418e82dc80e7007c2df803b0305017600f803b015a15a4095889a8043007c01d805d025601bc3d180210102020c3f98db51e161a0c0cf82770e8a46040398853034620f43b8405d80420174042807f0106123479c908f012a081c67c853b1cad0256001801e80bb007c056803b00b901ce00f8071807604ac442405d8f86170c00185e3003d014e2b5883480771be43208622804301bc3bf80830102008478587d48043067c01088030ad22012010c05300de1dfc00f8fe710da1ff200fc03b003e01c4395806f0efe008402e864304ee1cd479187aa80bb00ec00f80710e5601bc3bf807f020a02040b6403b80760174039806f0e9101ce02e803b004201cc173871c80e7017401d8021010201fc08281670c8609dc39a8f230e9901c6173802080bb0084173805d0ada1cf202ec06f004201743118f230c8e1ddc34b8ccb0f450176040807f020a04ec0b3403b80761fcc311863f1efe36d401d806f0f4500ee00f8081010600ec3f3880506f6221a01dc021003e0204041805d00e201cc3ea877f05e2205c164803a80e7020404188870ef615ac41d87d880e301746da80710ad21f82038c02100ba36d400f87d500fa021404186230c8a191c2b586b30d2e1f647a18ccb01b605fc3d2405d8042021404186850d663d0c0a780da80a720142b587f88043188c31f8f7f00421fb2027c109201d012e08482fe80771eac18087a480730fb469b4023820e0072010cdb50041007e171801f004301bc3ce401f803e1db42b68896803f007c41e884c803f020403f869f0c7e3dfc6da87ec803301bc5034015802a16dc025848d05a2005c00c85db089e06540d7877d026615ec04f806f00450066688804d1a52007c22780970ef9005e00b82d1002a123402585db089e16dc05381af03b201bc02e826d03f1005e00a81b9013e244424682d1002a005c16f81eb0041005e227804b0b6e224c24683751a2100561688019002a3a842ed809f089e16dc00b401f80de268200acea1091a012c2ed809f089e16dc0298d111a520d9400a8dd101f201ca00cc019013e007a00cc039089e0064196809f01a1006604f804b007233f42468f1f0bb6113c2db803b1a5201cc0278019016218d408a403b80760382027c48d0096176c04f844f0b6e34a4097804f00e201ca027c04b1a5212342ed809f089e16dc3b58095003201ca01dc0a5017100e6846804f0075005e00b8038812f04cc16f403b80de00ec08c40738a02029c00bc01700e5012e2d6804b1dae3c7c168809681a309b404a815c812f0344143828f051a04641508097014a147a068cd1100970a3c025828d0dae16b42ed81de80970a3404f804a812f027c2278097065a013413140959b76035c03d405386aa3442013c29500b50086099828f0bb61c846948095182208c200ac5db0266005422d84990076014c39083c5004216dc2f58ccd09460fe4745830a804304cc22d877d0316005609980150042009c2da80d1078e1da2068c03b034e0b440998361014a0b2c791802d030244fc06841a78052005401080270b6a146413a403b80760b44037811d06c602562db85db0266116c3be82aa807702540f58095007604cc14785db22e100ee09985db0e4208c400a870700de116c147803b071a086a01dc5db004204cc3908231012a0b44147811d00760054383845b0042009c3e8844d013e08bc01b824d034d0256168845b02660a3c2ed806f023a16dc237872103da00dc04a81c31ba50256037811d03da04cc2ed87210052008400a8027012a10840ed84ec84ff00cc2f34041874e01040214139a19e04e42d841e388421b7a050c1e3109e0474893844f0141078e0f1811c845b038c07a8e0e813732f487f809a844315a45f441f5821a2f5a0aac1f502a9082610482f503023464110858c84130bd46aa87870bde20a43c485e9080e08b437582e9041102be01680ae84c31b3426e41e3889e29ca08dcfe1087e053c0f88187174d01ae08d806b11a9060e01985e282371234452856d11ad03c6228867d0235010e07883a6805700ac114814f11623c8c17188b7114e228c45685cb060e078c21d8746805700ac25a8503056e0a4c6d0824680570a4c17182b71e4609b405a858d0452140c1b8827f04c216cc1c883151ce2010c20c818303fe14f401542b784da3f5a13fc27f11e90a9e2b480e0850721b4023427f8ada15a44548269891a038209cc0f5027105a6082816880ab01542cc90f0848700b407041498342052407041f9a28e161a0a4cf23091a052466e8471033e07e4134899683f3000c16286f90cde3e6456f856d12c90526246823d029214640cf83491e46123485081f9048609a4001910f0ada2b7a134cf23056d0526791848d05263be43a282f9047a0da40fc814904aa16341f888768487259441f898a83f32e747f38b7a829307e40a48ae11fce2b5a0a4c1490b8a0c040e68ded02560afa0fccb291fce2c7a0d0c0e1091a09fa095c0331f59)))) (q (q (ReplayFast.packedGroup 6 0x314411d825d18660c741a281ad04a204fc6388c42802701c42c6800509220034038843f03ed0036609800500e216d42db800d0026312c62a837107920ce406f83e3182e026483b8c2d185202a461c4013811a00fa006cc59002600fa002cc13000a00fc0068c5900270edc630400d800a00fc6098097000e001405385eb0b6a16dc1b883f30672141c1f1801320ee30e460b8651046a092c619400780e2312a002c07f001a029c21c83ab1826015c03885b50b6e16e462f8c4b18a23164063823b02f2103403e861107a631846668a1f000a01b4003813f188600c42408c33023e1b4460c407f98c2029c038858704a600bc1cf400d814e0f1462a8c6100e2312c609800d0b3a168424c83ab0bd60ccc30b864d00fe0ad4252400d80e2029c2c383c5087e11046098083001a313462b8c6518a6031c11d83330c2e19ac12e831d186a05440c240838576087c055400d814e110421f800d064e30c2006c0a7182601c409283ab02f202bc01a8c4b018e08ec300800d010502be1e28c54815308640a040a780e21632051c5290191027e61285291839025e62a808d877a3182038c5b50b6616dc2dc808d012e30dc08e80711851025e0468624812b14a4115408d84e60b4413685b30b6a040a01fc08d029e00fa046c08d01c202542b48b92812b0254171803e812b027c0518097007e021405a80e10aea15a45408095164d028e5cd808d054d027e791803e812f00fc0428136812b0c1c37a8d78811b021401fc08d012a090c01f80ac812b025c04a809f055201bc051856d029224e2051c149059d027e04680e10006004416b81a10b86178c11e86f90cde027c2b682cf0eca21a204fc939036e40b4783898b033e03f4633829e812f09a404ac08d015a01bc13f86f90e021b1c072856917122e6c167812d16f2005468482d2810308ec0658080811b1ebc24680ba81171cd45314085811600b4114808521a6452c284408b811607ac357408b8b1a053c77e85a50a361abc0f782e70b0e00b489182e3030a028c38485df0a06338c700808b07560e1c642408b8b0e053c01691230b1a3bf42d2851b0826169c89083f10949021e3379180810b02dc269404784422f8424689bd0ada2fa200fd059003e3a9c0dd8b3c803f021417f8b45011612f459d84bb010e2d0c00f8ea700222cf42ed8047133612cc6c88225093d022e043826d1686007c59f8b450b8a021417f81170655021e7538b3d1682028c82b4085805a3aa200fcb4120ae15a42664007803e001a041c01f0715020600f862080fb007c34d4073803e18a2024c01f0cc900fe0378acb015e00fc0d187f114ca0b2c66285690aea2b7c13c8b26807f01bc01f86f904fd00fe3378acb0ad23e6456f4039889212f43c5403792a60d340cd402982120b6a006c00d006e00e401485830816082c0248e6300e6343c6fc872f1caa083401f8e1a80e7082c10c820f1c36064c72a40498092312c2cf820b0a76104c60b8219012a064c61c4049881a102c04284bb00e615040244073812e3f6a024c71b041614ec1ff83410a6e14f403e85af03a6012467480810a5e01cc14e85a91c020b9c17080030ab501f67ed85370a7a16c421c89fa8053104401b80390976102c720820b0a7600a472d8d170426083c71081eb1cd100a625d8411081a102c7208c6307fe3a64105819900fa00a416c87bc80fb082c6bf82b509261ef2014c5a70bae176444681d3005204f201cc4111b5a102c6d1803700ce082c2c180391b1901261278204806f00342028da7081610342028411041612ec7528e9b1d2631741a08049091e124c03e80871ada020c1d58657006e02046fe4087811a3174075875f1c3a021c2d882b9040233ea043c20b08f2396410682131cca05846894083880a31742058e9b08223a9405484bb006237f404085b108f2084472c80f322861b441548d8b1c7501f6202807c809310342028e9308163a6c1a08c5d08223a940548135056a020c3d383ab0a4614f429b8e811c76012403ec1511bf9012662e84010272376c154868d03a239640c98e1c801b1014208800d1d4a003418e8411009202c47014049801a10446d6400d80ce102c105807d001a022c6c68da30073021c6c4820f041a335c6c080490071022e006807d08160ffc04f8e63014e3954045824f1a1a03746fc40a798b60c74107820d1a1e386c0698df902a2334204fc20b0a76027c0538cfe816303747ee40a79cce104c0018e5f077a15c41c3409f881a102c042820b043a14ec2098fdb1a2a341c00183bd0666185c32685590a46025e21c8656812b023c674820f211a02542d480eb0299025662381651b8e01cc0a88de6810f064c871408584163a3c73080851a1608641078e190326393a042c20b0a75003603e840b081a10141ff8da7001a3a4c18e8d7f1d360ad42498e651bfa31741058151010216c423c8e591f4a083c6894081857203d4071400d9d26317429e8537010237f40a8800c81070aec144816a810314dc62e848f006e0ae41168dfc80ff148c132407d880a160c2058e9b07fe02343aa4073a286100415c8d1e80e304c401982fc80bb166441b402780b61f740134053810e24bc24680b280770a9408e804d023203b44278369019900862de84c32129007e02e801f00420c740088053113600ec0954053803e000c02986e30df6) (q (ReplayFast.packedGroup 6 0x44da403d80022c5a019c00112e9009e00089c0804b00044a440218002302a003c001000d005e000801705ea123403884b30a3d005e00088c100022ef4000806f059e004c12f8bd9162e302c00b8bed05962af401e85c908ae12cc04140178002063c58b401386fe00460008bbc801b154401f4007891a147a001c8c10003001c037800100420d5c0014007804e0084019802503ad000600080a50376067c03780128003009c0198e010006009c01980070cba00fc00b802503de331c25c802100de1e1c0aa86ab04120002003c00309720044013865d002e001c04780fb00820b4400640418006197465e803e801b000c00680270066197403d80d51c01001e0138033004a34540378003001a12e402180070cba212413740118006003400883eb04dd009616880268023000c01384b900de0b44021400d8006009c32e8017007e12e4037802506d6069402085a70b5e01fa003c37f0007000c246800680070044001807500420034485806d00660772006c00320e2008403a800d152e020413f40218596009a008c007091a0b4402b40078022000c00382a90382067c7e44011804200444db827f009215b4165801f039a2bca024c27f0596007c3818699226625a2010c23f00233f9c001400780de017a001c093000601bc81b4003841601bc03a80930f1e001c00182cf00922824008856b00423c72024c00700923ae42ba91908093001c049806f00ea000c7d687010c76012417d866105c20b2c369801d1a96279c0f28d49055a050a024c0070126012416580568093000c0528077041601bc03a878f14120044010c07d007e008421d809713f1008603a806f14123eb438186990e021b1c3c785bd00b60724010899f1a9a3e1c184804880fb09b40018fad00de0eac045807d00b5024e246806f004e09fc38186990596024a003c06f059e425c03a848d000d020603a8bd30102007a049c2cf0ada024c49a4099820200fa045c00304b2419a040c1cd15e1004e00180751e3a004c887872480eb15bc0408075166d02061758075015a0294356827e80fb1c0c34c87010d8e136426e8321064610140bc808080eb15a425982eb015a09fc37c8703011601d400a812d00fa2f6a03ac2eb0ad201d4056803301162bf40ee8bc3107a00642c98bee80eb02b413f86f90d6e026401f8f4109660bac38086c70dee1afc33786410e06022c04f856900fa114437580fd1cee3e8414b819f0b3221fc58981b31e4e06f403a407d95e626a403e801e813f027c2b48b18813f15a4056827f0df2026401f86b71e8202b413f86f90cde0bac7d080fd0dd62f6a04cc4391d16022a04bc27f0e061a647db907f04f1022e04582cb0159024e49b91331295022e056827f0e0615a42b885030a2227544d4897281130aa40a5829080f30d2c01f405380a6024c5ad807905c2022a029cb0f00f209f40498b5b17ea025c0298099020a0a5c0448673107a2ed432386bb0d8e2f440b78e1307ca137204cc079012e014c58780890959025e04982e116b50256111886281273014587807903f604348428bd0811b067409d816e8117022c4938105180a2c3c7d0866d0cde0bbc3498ab52266054a045c927020a2f4460284af161e3e846f2866d0ce619bc5f28f7f0c8e1a4c854913302be2d6c317869f00fa085c4e5408984fa041414b86730d8e1aec3238bf502d2057c04481751b2102265fa817102ea065a041c76f1f42057c336860f094d01e60378a4a807b2af458b830f181500661668085007a0b340418b4b004e09fc37c866f00de281c00c88df00f2067c0d4829a810701bc5038b4b1fce007a00cc083169a3c6c37c866f003e041c35b84650b320a5c00c4083804e01bc0198a07020a3cc40cf82830599000600080c080ff000405e407d80023b7a038c0010be101b600688c6804f015c0088745033e015c01680030bce1be4337806f004e004438086c701fe3ce202bc01105ae015c170806d015a01c437c866f1a963db411b406d815a015c03886f90cde01b47d08f0114c501b6056807100da1be2038cf1b0c0d01b602b80ad05c219bc03680710dee3c6a038c071039e0bbc0364071811601aa036cab70ef224a202bc2d7015a250c16b80ad059e000417a856b1e062892022c27b060e182201ac215102d00c61a7803e805f266c21c8f710125004e4658603176d00361548010800f01bc5264005801a051a000c007000a000403881e9018a310c630859f0b3a16cc62c854b014500360148636800f30cc00280010b6616dc2dc80d502b607bc76d807b1b76011409880710bda08cc2f585b50b66064460d8c211846334c2898219139500160018c608003000400680710bd616842c68ce102f612aa000c0050946004c2cf859d005e152c2d98001181e303404a8c14800317b40068013005e001404483ab00e217ac2da85b70b7200d40538441087202fc11a81f30b76082c07380070c0200c460e8191013e000201ac0710b1a004c2cf859d005e152c01a80710b66015c6248c4f012a30ea02bc00d087e00148a5847b002600bc0638057187e30f41388c40806b00c401a80e71845015e0068439075616d40e2820b139100be00680a7087e1104002841700e217ac13380c28027304c0068013014e0f140388587001a11040028c55189630b46308333018e00bc30b85170cd6) (ReplayFast.packedGroup 6 0x15d405980b1013a0c1c13d85c51b7e3bac89b852b024a024425d83210d261bbc2238498816709ec2ba8013060e010405a88af1b7e218a058c013016a26ea057c575015e426c00c4015860e0052057c0130032010403780b5003a245445681a30b0e09540ea40878dd60d54001805702ae021c8018ebf02e60e4c76e408782ae02bc06a8086815f02b432e835522b6055c6a9843f009902b600180571db6014c0ab80dd010d010e01e80430a06089a021c041007a01bc2b4856f016a3a2c2ba842711920b3c54782b7155a0bdc26e8aa50d9a000c014804280f713c400c807b003e11243779034815722b477d88fa815312ec5d340a78042000c07b408f826a21ac25240899d0232bc0478e748037022400d8a90812f108401080032006375c22983a0805f00bc04b4089805e0222052c02f0245003e017800e814700bc094401b805e052a003c01b000d02860178722813f3bf4003409d8ba6001a04dc5d1000d02660178b50812700bc5ac4019805e006200fc02f003d02360178b34811700bc5014087805e05f2042c02f11c501ee01788e080ef00bc4744075805e2822039c02f142101c601788e480db00bc53b4069805e29d2032c02f126d017e017898080bb00bc4534059800e08a40c34057829e001a028c05909b9013601781808097001c1738009023a008c6b64049800e12c422883a106aa000c0a781e3056a2832020c2e7000d00ae010800321fe095a004c041007a00ac024802f05fe007c2738d090d963ad443a8575000e021405a800880930124003402b800e00ac024c06f147200f454e804105ce2264489402b800e0b9c020847b005600b608d80068057001c01e8041010a00b4024890b0ae200aa024c02f007a007c84d80439536001c04281ca805b00bc03785c7003e278400e8307024e00b466584c5098e1a5434886390cf60a0475a814505660abc03f8f7900d20a141228072808301bc0038229005e001c00f8a2d178a00f4549909b05ce242201fc229000d00f67918006806f00dc39c403b87b601944f740338096016a017c2e3000d009e0458260800b042400240259cde39d401f8cae8043008425c8049000d00860038efd0b4e00840038efd0ba23a2c1c6826d016a078404e4021800e000c1d0879100de0b9c13580211dfa1744021832900a1008600381ef1dfa17440214013810a001e01e80210026001a00bc5c70d6a3ca2008c4490b8e1812003c0170022001c00bc021091a01741498025005e01ec25980170ada01040198077010e1c3c01380711df2417c66e40278aee148c22b90751af212ec03a904f0949009602680170ada01bc2468025008200ec013404d85ae005c2b6803d0066009c020802500ee063a01dc10d031e00cc0468056802b09ec2e488388007000c11480208007000c2588cf48007113c00a8003009a00ec1d0404d802a0c341ae810f108e000c246810b037d000e00180f103f9000e001821f01d60af4186801581e2000c2378015009a0ea416085a509f613dc10f875b02220282026c01501d611bc001804d0a36087c399401581e20904237851a80073c8c0018847002a0042001cf1f002a000a02ec06f004900b602e86e0800300040a7802c800301b402f8001005a1a84008406d86d20082016c02d01260d8c32e806c812700b40498369091a0042016c02d0132368404d82e3013e028c05280a709ce01bc1718439015215bc44c82e711b502a61719008814f029c03782e700b6238413d82a90e6a19b433b812910c5029e21c806f05ce016c06c827b060e218c258867903ce11ca052c2e70146027c04d8439013201bc0c688990eb1028e04f809b06ca10e46d082290132028c2b78ba8814708a4171801900de0b9c2588473023203b41018196813f0b8c1148099005a027a02ac4bd060e015204fc085084e01bc173809f01462824526805b14760c1c0d840a39132006484d8be6813f245449488e309ce247204dc229010a0264154802d084e01bc17381c305c6026c04f80a3122a24a4007801d11c6247413d84bd056243646fb81c71a81028e0518a09149a016c51d8307213a01fc09382810e21028e2e6827b113200645f383071072149c87a409f808e2ffc5f88a4712462d5c25e827b024e217204dc00d008e026c496889914a1026e04d8b5100b6426c48f409b897a136c36686cb0cde3ad471788e50e6a025a04ccf2305c600b404c809b04520214213809f156e2a8425e84db0d963ad483a8ab2813f00b404c82e7013608a475f8427001a10e40c0856f150e2a4417b85251be9026e0428aa9001a10e43d64099805a3c8c5558abb0452011c25e842705c629dc26d86cb0daa3ad434c887501de0c8a04bc06f141500b621f809705ce025c6d0806f096a00b421d8246812f00b4049c071001a000201fc3b1007d023e1da803e80d301a401f408b877e00fa041c3b9007d02061de803e80ff0e0c01f4025802e15b42b48025091a000203ec3cd01d200fa029c09b007d012604289c88087339c04c40218042005a01ec017091a00862b48000802f008400b8049007a010c03782cf0dd603f40fd4043807a010c00b8049004244cc349866f23020bb2000c00100a501ee000905480ef000412d407580020b0a038c001019101b6000851e80bf00040d5405780022b4a024c00116c5010e0008bd88083))) (q (q (ReplayFast.packedGroup 5 0x42401a85c50a4600a431b86930d9a1c3c2fa84bb023a0c8c0a18255024a163421384dd155200fc7eb8aa103120dc454580790811003601e856900862afa005c03521e9001e0008041003a001c02d800b0012013408e800d1a76006c040808300a1006e23587850d6e009a006c00100120104011400780020104005801302b20dc4003809f00020474009809b1d1a35846a5800d1275002e0098001008200f400e803f002a016c0058a39007628fa005c00b00b600f400d830514760c1c2b8893f00c23a2a00dc00b0082007402d803d00aa279c11c85710aea02d44994015807e00b2005c00b00ca004c2b880748017002c02d8497016a01cc2ba82f70089002e000801300ea125c0258015001641e40068057005d0056000801f00620d4421b808a801700042818041003a007c83c82b7023a0dc40838d64800f000401b40038012000601e8041000e000426a804c80033e5c6f780010cba006a000c003013e026c000805303e21632000c09f013600ac01085a707423e5c00180011d0a029474b40078016028c0039187013e169c1f480011c01001e00580a3096a017c00580a3015a001a005c07d001602b4375400b80ae01fc001807d00923e5c02381ff0016001c0358024801700640058a9f17be00541728d7880ff000c024918700262f742b88e8b137101f6001804922b6197403e807f230e1faa03fc02100bf021c02f4049809201f67cb8021013e169c1d0806b80023a12012c33700490126024806b00ae12d42728097000e01f404380ac80d701247cb80570006029c846808700560b1c04490d302b605da02fc451074101267cb8dee8037456c00d856f014100d62ba80b5002600f41138015802a01bc067401580fe00542968527006a13c413d82a90b8a148c04685f3055a012437786c109160112024c05f088e000c02484b1011e01ac6cf408d80fe09ec2e2808d0cf21c3c159803f0032024423e85f8812301fc01a85c504f613c442d866d1e0e0a5407e85150b361bac00f408d806a01fc2e2827b09e21bbc3378f0701fa1bac02f407f806a13c413d85c5060e36fc89b812501220c8425d86930dde111c23e80af013a126200ac015006a09ec046807f003e011401884f1022501fe01a808d001a13c413d85c50a46000c00c807f0a6a1b6437784470962023c74b408d806a15dc2ba90390ade0232024c0190892007c37580491d3a3a5c23f8daa80d73a74375405f803e112402240358aee00d40098092808b00fc00c403580260c1c33f805f008a010404a803500d5025602f8045060e09ec2ba803501623e3404a40b1807e2bea02fc5750162004c05a805e8163) (ReplayFast.packedGroup 4 0x7403140178032003e0378007001e005c01f80470892119435e86751e0e00f455d40218082247a00fc00900ae10fc02c8ba6803b010c004827b060e17242b8856f015612f409080390a1a436200dd00f00850036037800c803301bc005400980de004c0208008800300040194017800207d2008c0011219003e0008bd680130004008800f06e2001c08e800900620004004810d1ac10046000800f001200440008041023a352c00783711ac10046000800b00f2015c490400f80ae0564000800b008224ec08e804d1a710036000801f0016001c02b8041007a01c403682a30089002e001800b001e001c006803104f60a62007c00b001a001c00780030002005c01f84f10b9a09ec020801900ee01ec00890790cda40bc02e4019802e112427885cd0032112413d80411a8a166c45b83511df6241a00cc0350d9243e200bc03f0082246c00c803510f2068c2b780aa801f0004005800d0082001c001810921b619cc35d80151c260474026850f1a75002e000800d002600f40208007007e003c00582a3002d002e5f3800b0031003e4948085001e00d48794017803e002c5e9400d802600f4003800d156e00d400d8001007a004c55b8a970082231c084803f15421ae4554843f0152005a00dc001007a004c0068ab700d2001c54b8041118e)) (q (ReplayFast.packedGroup 2 0x1bc003803f0016000c020801c800b004400380050005002e01e8017002601bc00580571561005e001801b001a013c00b401b80ae006400980411245005e03780068023019c02b801f0032005c008803f008e000c1ed806f0003004c04c8bf1000e000400d40118026006400b803f0042010403889230022) (ReplayFast.packedGroup 1 0x2b801900de002400a8003001e000401040038032000c020806f000a015c4964003800601bc0024003801a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25222 : (runProg 6 (evenMask 217) (s25222,get4 s25222 0) p25222).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h44 h46 h54 h64 h78 h79 h84 h92 h93 h108 h109 h116 h117 h120 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u45 := (R u109 Z2295 109)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s25222 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4442,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1049,Z5340,Z1049,Z1049⟩,⟨(R u7 Z1981 7),(R Z5858 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3319,(R (R (R (R Z7484 u16 16) u44 44) u108 108) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4688,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1245 57),(R Z5450 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2207,Z6773,Z2207,Z2207⟩,⟨Z3591,(R (R Z7787 u44 44) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u14 Z446 14),Z4854,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1557,(R Z5566 u93 93),Z1557,Z1557⟩,⟨(R Z2556 u117 117),(R Z6990 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3863⟩,⟨⟨(R (R Z807 u78 78) u79 79),Z5241,(R (R Z807 u78 78) u79 79),(R (R Z807 u78 78) u79 79)⟩,⟨Z1771,(R Z5676 u117 117),Z1771,Z1771⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7211 u44 44) u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4264⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4497 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1113,(R Z5362 u127 127),Z1113,Z1113⟩,⟨(R u71 Z2021 71),Z6126,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3382,(R (R Z7563 u44 44) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R Z298 u78 78),Z4768,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1322,Z5475,Z1322,Z1322⟩,⟨(R u109 Z2332 109),Z6822,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3644,(R (R Z7839 u44 44) u108 108),Z3644,Z3644⟩⟩,⟨⟨(R Z491 u78 78),(R Z4885 u117 117),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5589,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2612 u116 116) u118 118),Z7045,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3986⟩,⟨⟨Z873,Z5262,Z873,Z873⟩,⟨Z1813,Z5712,Z1813,Z1813⟩,⟨(R u121 Z2952 121),Z7278,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4554,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1145 7),Z5397,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2075 120),Z6426,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3452,Z7637,Z3452,Z3452⟩⟩,⟨⟨Z334,Z4797,Z334,Z334⟩,⟨Z1381,(R Z5508 u127 127),Z1381,Z1381⟩,⟨Z2409,Z6873,Z2409,Z2409⟩,Z3718⟩,⟨⟨Z548,Z5201,Z548,Z548⟩,⟨(R u65 Z1698 65),(R Z5613 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,Z7095,Z2658,Z2658⟩,Z4042⟩,⟨⟨Z908,Z5283,Z908,Z908⟩,⟨(R Z1839 u44 44),(R Z5752 u127 127),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u57 Z3021 57),Z7332,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4346⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4614,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1209 84),(R Z5424 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2136,(R (R (R Z6694 u44 44) u108 108) u116 116),Z2136,Z2136⟩,⟨Z3521,(R (R Z7714 u44 44) u108 108),Z3521,Z3521⟩⟩,⟨⟨Z386,Z4831,Z386,Z386⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5530 u93 93),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2489,(R Z6940 u16 16),Z2489,Z2489⟩,Z3800⟩,⟨⟨(R u14 Z602 14),(R Z5221 u127 127),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1750,(R Z5646 u127 127),Z1750,Z1750⟩,⟨(R u54 Z2726 54),(R (R Z7148 u44 44) u108 108),(R u54 Z2726 54),(R u54 Z2726 54)⟩,Z4226⟩,⟨⟨Z969,Z5317,Z969,Z969⟩,⟨(R Z1920 u117 117),Z5802,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7417 u16 16),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,(R Z4399 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4464,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5346,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1990 7),(R Z5868 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3333,(R (R Z7508 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4696 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1270 121),Z5457,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2214 u44 44),Z6794,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3596,(R (R Z7808 u44 44) u108 108),Z3596,Z3596⟩⟩,⟨⟨Z456,Z4859,Z456,Z456⟩,⟨Z1562,(R (R Z5571 u93 93) u127 127),Z1562,Z1562⟩,⟨(R u54 Z2566 54),Z7016,(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3875⟩,⟨⟨(R u1 Z817 1),Z5247,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1779,(R Z5689 u117 117),Z1779,Z1779⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R (R Z7234 u44 44) u108 108),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,Z4276⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4508,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1123,Z5371,Z1123,Z1123⟩,⟨Z2035,(R (R Z6154 u44 44) u108 108),Z2035,Z2035⟩,⟨Z3388,Z7598,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z306 7),Z4772,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1341,Z5488,Z1341,Z1341⟩,⟨(R (R u109 Z2345 109) u125 125),Z6848,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3658,(R (R (R Z7851 u44 44) u108 108) u116 116),Z3658,Z3658⟩⟩,⟨⟨Z514,(R Z4893 u127 127),Z514,Z514⟩,⟨Z1640,Z5596,Z1640,Z1640⟩,⟨Z2623,Z7054,Z2623,Z2623⟩,Z3998⟩,⟨⟨(R Z886 u20 20),(R Z5267 u127 127),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1817,(R Z5724 u127 127),Z1817,Z1817⟩,⟨(R u121 Z2957 121),(R (R Z7287 u44 44) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4576 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1165 71),(R Z5404 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2086 57),Z6506,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3458,Z7654,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z341 7),(R Z4809 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u92 Z1424 92),(R Z5512 u93 93),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R Z2423 u45 45),(R (R Z6880 u44 44) u108 108),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3757⟩,⟨⟨Z573,Z5206,Z573,Z573⟩,⟨Z1712,(R Z5621 u117 117),Z1712,Z1712⟩,⟨(R Z2662 u116 116),(R Z7105 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4191⟩,⟨⟨Z932,(R Z5299 u117 117),Z932,Z932⟩,⟨Z1851,Z5769,Z1851,Z1851⟩,⟨(R u57 Z3031 57),Z7347,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4355 u117 117)⟩⟩,⟨⟨⟨Z159,Z4654,Z159,Z159⟩,⟨(R u84 Z1219 84),(R Z5429 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6719,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3547,(R (R Z7729 u44 44) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z398 1),(R Z4837 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u92 Z1443 92),(R Z5537 u93 93),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R Z2504 u128 128),(R (R Z6955 u44 44) u108 108),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3825⟩,⟨⟨(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R Z5225 u93 93),(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46)⟩,⟨Z1755,Z5654,Z1755,Z1755⟩,⟨(R u62 (R u54 Z2777 54) 62),(R (R Z7154 u44 44) u108 108),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z4235⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),Z5322,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R Z1946 u46 46),(R Z5807 u117 117),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z7438 u16 16),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4474,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u54 Z1080 54),(R Z5351 u127 127),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u7 Z1997 7),Z6006,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3351,(R Z7520 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u14 Z265 14),(R Z4706 u127 127),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R Z1282 u93 93),(R Z5463 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2233,Z6809,Z2233,Z2233⟩,⟨Z3614,Z7822,Z3614,Z3614⟩⟩,⟨⟨Z476,Z4866,Z476,Z476⟩,⟨Z1574,(R (R Z5576 u93 93) u127 127),Z1574,Z1574⟩,⟨(R u54 Z2573 54),Z7026,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3883⟩,⟨⟨(R u65 Z840 65),Z5252,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1791,(R Z5697 u127 127),Z1791,Z1791⟩,⟨(R u57 Z2940 57),Z7259,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4290⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4526,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1127 u118 118),Z5376,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u120 Z2059 120),(R Z6314 u16 16),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3427,Z7612,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z321 71),Z4779,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1363 u28 28),Z5494,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6855,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3689⟩,⟨⟨Z529,(R (R Z4900 u117 117) u127 127),Z529,Z529⟩,⟨(R Z1656 u128 128),Z5602,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2634,(R Z7070 u16 16),Z2634,Z2634⟩,Z4006⟩,⟨⟨(R u84 Z894 84),Z5272,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1822,Z5738,Z1822,Z1822⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7298 u16 16),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4326⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4586 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1174 71),(R Z5411 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R Z6586 u44 44) u108 108),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z3498,(R Z7671 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z363 71),(R Z4817 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R Z5517 u93 93) u117 117),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u109 Z2438 109),Z6895,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3762⟩,⟨⟨(R u92 Z578 92),Z5210,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨Z1729,Z5633,Z1729,Z1729⟩,⟨Z2669,(R (R Z7114 u44 44) u108 108),Z2669,Z2669⟩,(R Z4200 u93 93)⟩,⟨⟨(R Z941 u20 20),Z5305,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1867 u116 116),Z5777,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z3046 121),Z7377,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4670 u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u120 Z1224 120),Z5434,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2183 u108 108),(R (R Z6727 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3566,(R Z7774 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z422 65),Z4843,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5545 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z6971,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3837⟩,⟨⟨(R u7 Z716 7),(R Z5230 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1759,(R Z5662 u127 127),Z1759,Z1759⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R (R Z7168 u44 44) u108 108) u116 116),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z4251 u127 127)⟩,⟨⟨(R u92 (R u84 Z1013 84) 92),(R Z5327 u93 93),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1961,Z5838,Z1961,Z1961⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R (R Z7464 u16 16) u44 44) u108 108),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,(R (R Z4418 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4487,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1088,Z5356,Z1088,Z1088⟩,⟨(R u71 Z2013 71),Z6102,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3359,(R (R Z7548 u44 44) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R Z294 u78 78),(R Z4716 u117 117),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5468,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2238 u108 108),Z6817,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3619,(R (R Z7829 u44 44) u108 108),Z3619,Z3619⟩⟩,⟨⟨(R Z487 u78 78),(R Z4872 u117 117),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R (R Z5583 u93 93) u117 117) u127 127),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2596,Z7037,Z2596,Z2596⟩,Z3966⟩,⟨⟨(R u65 Z849 65),(R Z5257 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1797,(R Z5703 u117 117),Z1797,Z1797⟩,⟨(R u57 Z2947 57),Z7272,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4300 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4535,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1135 7),(R Z5381 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2068 120),(R (R Z6386 u44 44) u108 108),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3434,Z7622,Z3434,Z3434⟩⟩,⟨⟨(R u71 Z328 71),Z4787,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u92 Z1370 92),(R Z5499 u117 117),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u126 Z2391 126),Z6868,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3710⟩,⟨⟨Z543,Z5196,Z543,Z543⟩,⟨(R u65 Z1689 65),(R Z5607 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2652,(R (R (R Z7078 u16 16) u44 44) u108 108),Z2652,Z2652⟩,Z4022⟩,⟨⟨(R u84 Z902 84),Z5278,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1830,(R Z5743 u117 117),Z1830,Z1830⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7314,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4331⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4599,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z5419 u93 93),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u121 Z2123 121),(R (R Z6638 u44 44) u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3505,(R (R Z7678 u44 44) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4825 u93 93) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u92 Z1432 92),(R Z5525 u93 93),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z6920,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,Z3786⟩,⟨⟨(R u92 Z586 92),Z5216,(R u92 Z586 92),(R u92 Z586 92)⟩,⟨Z1743,(R Z5639 u117 117),Z1743,Z1743⟩,⟨(R (R Z2691 u20 20) u56 56),Z7138,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,Z4209⟩,⟨⟨(R u84 Z948 84),(R Z5313 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1893 u45 45),(R Z5784 u117 117),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u121 Z3059 121),(R Z7386 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4379 u93 93)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4676,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1235,(R Z5439 u117 117),Z1235,Z1235⟩,⟨(R Z2188 u108 108),Z6758,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3574,(R (R Z7783 u44 44) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z430 65),Z4849,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1547 u78 78) u93 93),(R Z5552 u93 93),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨(R u121 Z2541 121),(R Z6980 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3859⟩,⟨⟨(R u7 Z725 7),Z5235,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1763,(R Z5668 u117 117),Z1763,Z1763⟩,⟨Z2838,(R Z7196 u16 16),Z2838,Z2838⟩,Z4256⟩,⟨⟨Z1038,(R Z5334 u93 93),Z1038,Z1038⟩,⟨(R Z1974 u118 118),(R Z5846 u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R (R Z7475 u16 16) u44 44) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4447,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1050,Z5341,Z1050,Z1050⟩,⟨(R u7 Z1984 7),(R (R Z5859 u117 117) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3321,(R (R (R Z7485 u16 16) u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4689 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1248 57),(R Z5453 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2210 u44 44),(R Z6787 u16 16),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3593,(R (R Z7791 u44 44) u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u14 Z447 14),(R Z4855 u117 117),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1558,(R Z5567 u93 93),Z1558,Z1558⟩,⟨Z2560,Z7003,Z2560,Z2560⟩,Z3864⟩,⟨⟨(R (R Z808 u78 78) u79 79),Z5242,(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨Z1773,(R Z5679 u127 127),Z1773,Z1773⟩,⟨(R u120 Z2914 120),Z7218,(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z4266⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4498 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,Z5363,Z1114,Z1114⟩,⟨(R u71 Z2022 71),Z6138,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3384,Z7569,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z302 7),Z4769,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u92 Z1326 92),Z5476,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u109 Z2336 109),Z6823,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3645,(R (R (R Z7844 u44 44) u108 108) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R Z492 u78 78),Z4889,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5592,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2613,Z7047,Z2613,Z2613⟩,Z3988⟩,⟨⟨Z882,Z5263,Z882,Z882⟩,⟨Z1814,(R Z5713 u117 117),Z1814,Z1814⟩,⟨(R u121 Z2953 121),(R (R Z7279 u44 44) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4562,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1146 7),Z5398,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 Z2076 120),(R (R Z6434 u44 44) u108 108),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3454,(R (R Z7639 u44 44) u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z335 7),(R Z4799 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1393,(R Z5509 u93 93),Z1393,Z1393⟩,⟨Z2411,(R (R Z6874 u44 44) u108 108),Z2411,Z2411⟩,Z3719⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z5202,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R u65 Z1700 65),Z5615,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,Z7098,Z2659,Z2659⟩,Z4044⟩,⟨⟨Z910,Z5292,Z910,Z910⟩,⟨(R Z1842 u44 44),(R Z5757 u117 117),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u57 Z3022 57),Z7334,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4347⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4616,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u120 Z1212 120),(R Z5425 u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z6698 u44 44) u108 108),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3525,(R (R Z7719 u44 44) u108 108),Z3525,Z3525⟩⟩,⟨⟨Z387,Z4832,Z387,Z387⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z5531 u93 93) u127 127),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2495,(R (R (R Z6942 u16 16) u44 44) u108 108),Z2495,Z2495⟩,Z3805⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R Z5222 u93 93),(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨Z1752,(R Z5648 u117 117),Z1752,Z1752⟩,⟨(R u54 Z2729 54),Z7149,(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z4229⟩,⟨⟨(R u84 Z997 84),Z5318,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1924,(R Z5803 u117 117),Z1924,Z1924⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z7419 u16 16) u44 44) u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4403 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4466 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1076,Z5347,Z1076,Z1076⟩,⟨(R u7 Z1992 7),(R (R Z5871 u117 117) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3337,(R Z7510 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4702,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1271 121),Z5458,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2215,Z6795,Z2215,Z2215⟩,⟨Z3608,(R (R Z7812 u44 44) u108 108),Z3608,Z3608⟩⟩,⟨⟨(R u14 Z457 14),Z4862,(R u14 Z457 14),(R u14 Z457 14)⟩,⟨Z1563,(R Z5572 u93 93),Z1563,Z1563⟩,⟨(R u54 Z2567 54),(R (R Z7018 u44 44) u108 108),(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3880⟩,⟨⟨(R u1 Z823 1),Z5248,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1787,(R Z5692 u127 127),Z1787,Z1787⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7242,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩,Z4278⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4509 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1124 u118 118),(R Z5372 u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2041,(R Z6162 u116 116),Z2041,Z2041⟩,⟨Z3390,Z7599,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z317 7),Z4773,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1355,Z5489,Z1355,Z1355⟩,⟨(R (R u109 Z2346 109) u125 125),Z6849,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3663⟩,⟨⟨Z515,(R Z4894 u117 117),Z515,Z515⟩,⟨(R u92 Z1644 92),(R Z5597 u127 127),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2626,Z7057,Z2626,Z2626⟩,Z3999⟩,⟨⟨(R Z887 u20 20),Z5268,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1818,Z5732,Z1818,Z1818⟩,⟨(R u121 Z2961 121),(R (R (R Z7288 u44 44) u108 108) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4319⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4582,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1167 71),Z5406,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2097 57),(R (R Z6518 u44 44) u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3488,Z7661,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z344 7),(R Z4812 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5514 u93 93),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R Z2427 u45 45),Z6885,(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3758⟩,⟨⟨Z574,(R Z5207 u127 127),Z574,Z574⟩,⟨Z1723,Z5623,Z1723,Z1723⟩,⟨(R Z2663 u116 116),Z7107,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4192⟩,⟨⟨Z935,Z5301,Z935,Z935⟩,⟨Z1857,(R Z5770 u117 117),Z1857,Z1857⟩,⟨(R u57 Z3032 57),Z7363,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4655,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1220 84),Z5431,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6720,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3550,Z7769,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z415 65),Z4839,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,(R (R Z5538 u93 93) u117 117),Z1461,Z1461⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z6957 u116 116),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3830⟩,⟨⟨(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R Z5226 u93 93),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46)⟩,⟨Z1756,Z5657,Z1756,Z1756⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R Z7159 u44 44) u108 108),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u92 (R u84 Z1007 84) 92),(R Z5323 u117 117),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1951,(R Z5810 u127 127),Z1951,Z1951⟩,⟨(R u126 Z3205 126),(R (R (R Z7440 u16 16) u44 44) u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4414 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4478,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1082,Z5352,Z1082,Z1082⟩,⟨(R u71 Z2007 71),(R (R Z6014 u44 44) u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3352,Z7533,Z3352,Z3352⟩⟩,⟨⟨(R u14 Z267 14),(R Z4707 u127 127),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1288,Z5464,Z1288,Z1288⟩,⟨Z2235,Z6811,Z2235,Z2235⟩,⟨Z3615,(R (R Z7823 u44 44) u108 108),Z3615,Z3615⟩⟩,⟨⟨Z481,(R Z4867 u127 127),Z481,Z481⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R Z5577 u93 93) u117 117),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2576,(R (R Z7027 u44 44) u108 108),Z2576,Z2576⟩,Z3885⟩,⟨⟨(R u65 Z843 65),Z5253,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1793,(R Z5698 u117 117),Z1793,Z1793⟩,⟨(R u57 Z2941 57),(R (R Z7261 u44 44) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4294⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4530,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1128 u118 118),Z5377,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u120 Z2062 120),(R (R (R Z6334 u16 16) u44 44) u108 108),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3428,(R (R Z7614 u44 44) u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z322 71),(R Z4780 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1364 u28 28),(R Z5495 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R (R Z6859 u44 44) u108 108),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3696⟩,⟨⟨Z535,Z5193,Z535,Z535⟩,⟨Z1659,Z5603,Z1659,Z1659⟩,⟨Z2635,(R Z7073 u16 16),Z2635,Z2635⟩,Z4010⟩,⟨⟨Z897,(R Z5273 u117 117),Z897,Z897⟩,⟨Z1824,(R Z5739 u117 117),Z1824,Z1824⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7301 u16 16),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4328⟩⟩,⟨⟨⟨Z87,(R Z4587 u127 127),Z87,Z87⟩,⟨(R u71 Z1175 71),(R Z5413 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),Z6590,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3500,Z7673,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z364 71),(R Z4819 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5519 u93 93),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R Z6897 u44 44) u108 108),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3763⟩,⟨⟨(R u92 Z580 92),Z5211,(R u92 Z580 92),(R u92 Z580 92)⟩,⟨Z1738,(R Z5634 u117 117),Z1738,Z1738⟩,⟨Z2674,Z7119,Z2674,Z2674⟩,Z4205⟩,⟨⟨(R Z942 u20 20),(R Z5308 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5778 u127 127),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u121 Z3047 121),(R (R Z7379 u44 44) u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4368 u127 127)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4673,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5436,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R Z2185 u108 108),Z6742,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3569,Z7776,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z424 65),Z4844,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5547 u93 93) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),Z6973,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3840⟩,⟨⟨(R u7 Z719 7),(R (R Z5231 u93 93) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1760,Z5665,Z1760,Z1760⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7176,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z4253⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z5328 u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1963,(R Z5839 u117 117),Z1963,Z1963⟩,⟨Z3231,(R Z7468 u16 16),Z3231,Z3231⟩,(R (R Z4419 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4490,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u54 Z1089 54),Z5357,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u71 Z2016 71),Z6114,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3372,(R (R Z7553 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4719 u117 117) u127 127),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5469 u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2239 u108 108),Z6818,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3620,(R (R Z7833 u44 44) u108 108),Z3620,Z3620⟩⟩,⟨⟨(R Z488 u78 78),(R Z4875 u127 127),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5586 u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z7038 u16 16),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3967⟩,⟨⟨(R u65 Z854 65),Z5258,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1799,(R (R Z5704 u117 117) u127 127),Z1799,Z1799⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7274 u44 44) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4306⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4540 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1137 7),Z5384,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 Z2070 120),Z6406,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3437,(R (R Z7623 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z329 71),Z4793,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u92 Z1373 92),(R Z5502 u127 127),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2401,Z6869,Z2401,Z2401⟩,Z3713⟩,⟨⟨(R Z544 u79 79),Z5197,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u65 Z1692 65),Z5608,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2655,(R (R Z7080 u16 16) u116 116),Z2655,Z2655⟩,Z4026⟩,⟨⟨(R u84 Z903 84),Z5279,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1831,(R Z5746 u127 127),Z1831,Z1831⟩,⟨Z3018,Z7320,Z3018,Z3018⟩,Z4334⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4602,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5420 u93 93),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2125 121),(R (R Z6658 u44 44) u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3506,(R (R Z7684 u44 44) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z368 71),Z4827,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5526 u93 93),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z6926,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,Z3789⟩,⟨⟨(R u92 Z589 92),Z5217,(R u92 Z589 92),(R u92 Z589 92)⟩,⟨Z1744,Z5641,Z1744,Z1744⟩,⟨(R (R Z2692 u20 20) u56 56),Z7139,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,Z4210⟩,⟨⟨(R u84 Z952 84),Z5314,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1895 u45 45),(R (R Z5785 u117 117) u127 127),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u121 Z3060 121),(R (R Z7388 u44 44) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4386 u93 93)⟩⟩,⟨⟨⟨Z189,(R Z4677 u117 117),Z189,Z189⟩,⟨(R u57 Z1239 57),Z5441,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,(R (R Z6760 u44 44) u108 108),Z2189,Z2189⟩,⟨Z3575,Z7784,Z3575,Z3575⟩⟩,⟨⟨Z436,Z4850,Z436,Z436⟩,⟨Z1553,(R Z5553 u93 93),Z1553,Z1553⟩,⟨(R u121 Z2542 121),Z6983,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3860⟩,⟨⟨Z803,Z5236,Z803,Z803⟩,⟨Z1764,(R Z5671 u127 127),Z1764,Z1764⟩,⟨(R Z2848 u56 56),(R (R (R Z7198 u16 16) u44 44) u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4259 u93 93)⟩,⟨⟨Z1041,(R (R Z5336 u93 93) u117 117),Z1041,Z1041⟩,⟨(R Z1975 u118 118),(R Z5853 u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7477 u16 16) u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,Z4430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4455 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1072 u117 117),Z5342,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1986 7),(R Z5862 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3323,Z7492,Z3323,Z3323⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4691 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1250 57),Z5454,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2212 u44 44),(R (R (R Z6789 u16 16) u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3594,(R (R (R Z7792 u44 44) u108 108) u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u14 Z452 14),Z4857,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1559,(R (R Z5568 u93 93) u117 117),Z1559,Z1559⟩,⟨(R u54 Z2561 54),Z7010,(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z3866⟩,⟨⟨(R Z809 u79 79),(R Z5243 u117 117),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1776,Z5687,Z1776,Z1776⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R Z7223 u44 44) u108 108),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩,Z4270⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4499 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1116,Z5367,Z1116,Z1116⟩,⟨(R u71 Z2023 71),Z6142,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3385,Z7572,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z304 7),(R Z4770 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u92 Z1328 92),(R Z5477 u117 117),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R (R u109 Z2342 109) u125 125),Z6830,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3649,(R (R Z7845 u44 44) u108 108),Z3649,Z3649⟩⟩,⟨⟨Z493,(R Z4890 u117 117),Z493,Z493⟩,⟨(R u92 Z1637 92),Z5593,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2619,(R (R Z7049 u44 44) u108 108),Z2619,Z2619⟩,Z3992⟩,⟨⟨Z884,(R Z5264 u117 117),Z884,Z884⟩,⟨Z1815,(R Z5716 u127 127),Z1815,Z1815⟩,⟨(R u121 Z2955 121),(R Z7281 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4570,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1148 7),(R Z5399 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2078,Z6470,Z2078,Z2078⟩,⟨Z3455,(R Z7641 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z337 7),Z4800,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5510 u93 93),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2418,(R (R Z6878 u44 44) u108 108),Z2418,Z2418⟩,Z3722⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z5203,(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R u65 Z1701 65),(R Z5616 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2660 u116 116),Z7101,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4046 u127 127)⟩,⟨⟨Z915,(R Z5294 u117 117),Z915,Z915⟩,⟨Z1845,(R Z5760 u127 127),Z1845,Z1845⟩,⟨(R u57 Z3029 57),Z7337,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4352⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4618 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5426 u93 93),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6702 u116 116),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3545,(R (R Z7723 u44 44) u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z389 1),Z4833,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u92 Z1439 92),(R Z5535 u93 93),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R (R Z2501 u108 108) u128 128),Z6950,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3806⟩,⟨⟨(R u14 Z657 14),(R Z5223 u93 93),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1753,(R (R Z5649 u117 117) u127 127),Z1753,Z1753⟩,⟨Z2735,(R Z7150 u116 116),Z2735,Z2735⟩,Z4230⟩,⟨⟨(R u92 (R u84 Z998 84) 92),Z5320,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1937,Z5805,Z1937,Z1937⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7428 u16 16),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4404 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4468 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1077,(R Z5348 u117 117),Z1077,Z1077⟩,⟨(R u7 Z1995 7),Z5978,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3339,Z7513,Z3339,Z3339⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4703,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1276 121),Z5459,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2226,Z6797,Z2226,Z2226⟩,⟨Z3609,(R (R (R Z7813 u44 44) u108 108) u116 116),Z3609,Z3609⟩⟩,⟨⟨(R u14 Z459 14),Z4863,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1565,(R (R Z5573 u93 93) u117 117),Z1565,Z1565⟩,⟨Z2570,Z7022,Z2570,Z2570⟩,Z3881⟩,⟨⟨(R u1 Z825 1),Z5249,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1788,(R Z5694 u117 117),Z1788,Z1788⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R Z7244 u44 44) u108 108),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩,Z4286⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4510 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1125 u118 118),Z5373,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2048,(R (R Z6218 u44 44) u108 108),Z2048,Z2048⟩,⟨Z3422,(R (R Z7601 u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z318 71),Z4775,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1358,(R Z5490 u117 117),Z1358,Z1358⟩,⟨(R (R u109 Z2347 109) u125 125),Z6850,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3670⟩,⟨⟨Z519,(R Z4897 u127 127),Z519,Z519⟩,⟨Z1646,Z5598,Z1646,Z1646⟩,⟨Z2632,Z7062,Z2632,Z2632⟩,Z4000⟩,⟨⟨(R Z888 u20 20),Z5270,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1819,Z5733,Z1819,Z1819⟩,⟨(R u121 Z2962 121),(R (R Z7289 u44 44) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4320⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4583,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1169 71),(R Z5407 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2099 57),Z6522,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3489,Z7667,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z361 71),(R Z4813 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u92 Z1426 92),(R Z5515 u93 93),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u109 Z2428 109),Z6889,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3759⟩,⟨⟨(R u92 Z575 92),(R Z5208 u93 93),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1724,(R Z5624 u127 127),Z1724,Z1724⟩,⟨(R Z2664 u116 116),Z7109,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4195⟩,⟨⟨(R Z938 u20 20),(R Z5302 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5774,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u57 Z3033 57),Z7364,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4362⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4658 u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5432,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2171,Z6722,Z2171,Z2171⟩,⟨Z3563,Z7770,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z418 65),Z4840,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5540 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2506 u108 108) u128 128),Z6962,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,Z3833⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R Z5228 u93 93),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1757,Z5658,Z1757,Z1757⟩,⟨(R u62 (R u54 Z2781 54) 62),(R (R Z7163 u44 44) u108 108),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z4247⟩,⟨⟨(R u84 Z1008 84),Z5325,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1954,(R Z5812 u117 117),Z1954,Z1954⟩,⟨(R u126 Z3206 126),(R Z7455 u16 16),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4415 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4485,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u54 Z1083 54),Z5353,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u71 Z2010 71),(R Z6022 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3353,Z7540,Z3353,Z3353⟩⟩,⟨⟨Z270,(R Z4708 u127 127),Z270,Z270⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5466,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2236 u108 108),Z6812,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3616,(R (R Z7827 u44 44) u108 108),Z3616,Z3616⟩⟩,⟨⟨Z482,Z4870,Z482,Z482⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z5580 u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u54 Z2579 54),(R (R (R Z7032 u44 44) u108 108) u116 116),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3886⟩,⟨⟨(R u65 Z845 65),(R Z5254 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1794,Z5700,Z1794,Z1794⟩,⟨(R u57 Z2945 57),(R Z7263 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4295⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4531,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1129,(R Z5378 u117 117),Z1129,Z1129⟩,⟨(R u120 Z2064 120),(R Z6338 u16 16),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3430,Z7615,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z325 71),Z4782,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1365 u28 28),Z5497,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2386 126),Z6863,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3707⟩,⟨⟨(R Z540 u79 79),(R Z5194 u93 93),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u1 Z1663 1),(R Z5604 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2637,(R Z7075 u16 16),Z2637,Z2637⟩,Z4012⟩,⟨⟨Z899,Z5275,Z899,Z899⟩,⟨Z1825,Z5741,Z1825,Z1825⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R (R Z7303 u16 16) u44 44) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4329⟩⟩,⟨⟨⟨Z88,Z4594,Z88,Z88⟩,⟨Z1182,(R (R Z5414 u117 117) u127 127),Z1182,Z1182⟩,⟨(R u121 Z2119 121),(R (R Z6614 u44 44) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3501,(R (R Z7674 u44 44) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z365 71),(R Z4820 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u92 Z1430 92),(R Z5521 u93 93),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2454,Z6911,Z2454,Z2454⟩,Z3764⟩,⟨⟨Z583,Z5212,Z583,Z583⟩,⟨Z1740,(R Z5637 u127 127),Z1740,Z1740⟩,⟨Z2680,Z7122,Z2680,Z2680⟩,Z4206⟩,⟨⟨Z943,(R (R Z5309 u117 117) u127 127),Z943,Z943⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5779 u117 117),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u121 Z3048 121),Z7383,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4674,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5437,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R Z2186 u108 108),(R (R Z6744 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3570,(R (R Z7778 u44 44) u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z427 65),(R Z4845 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1541 126),(R Z5549 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2518 57),Z6976,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3854⟩,⟨⟨(R u7 Z722 7),(R Z5233 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1761,Z5666,Z1761,Z1761⟩,⟨Z2825,Z7182,Z2825,Z2825⟩,Z4254⟩,⟨⟨Z1023,(R Z5329 u93 93),Z1023,Z1023⟩,⟨Z1965,Z5841,Z1965,Z1965⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R (R Z7470 u16 16) u44 44) u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R (R Z4420 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4494,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u54 Z1092 54),Z5358,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u71 Z2018 71),Z6118,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3373,(R (R Z7557 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z296,(R Z4730 u127 127),Z296,Z296⟩,⟨(R u92 Z1316 92),(R Z5472 u127 127),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R Z2240 u108 108),Z6820,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3633,(R (R Z7837 u44 44) u108 108),Z3633,Z3633⟩⟩,⟨⟨(R Z489 u78 78),Z4883,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1606,Z5587,Z1606,Z1606⟩,⟨(R (R Z2608 u116 116) u118 118),Z7041,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3983⟩,⟨⟨(R u65 Z856 65),Z5259,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1805,(R Z5707 u127 127),Z1805,Z1805⟩,⟨(R u121 Z2949 121),Z7275,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4307⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4546,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1141 7),(R Z5386 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 Z2072 120),Z6418,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3439,(R (R Z7627 u44 44) u108 108),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z332 71),Z4794,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u92 Z1375 92),(R Z5504 u117 117),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2407,(R (R Z6870 u44 44) u108 108),Z2407,Z2407⟩,Z3715⟩,⟨⟨(R Z545 u79 79),Z5198,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u65 Z1694 65),Z5611,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2656,Z7083,Z2656,Z2656⟩,(R Z4035 u117 117)⟩,⟨⟨(R u84 Z905 84),Z5280,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1834,(R Z5748 u117 117),Z1834,Z1834⟩,⟨(R u57 Z3019 57),Z7323,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4342⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4603,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5421 u93 93),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z6674 u44 44) u108 108),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3517,Z7699,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z369 71),Z4828,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5527 u93 93),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R Z6934 u16 16),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,Z3793⟩,⟨⟨(R Z594 u108 108),(R Z5218 u117 117),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1746,(R Z5642 u127 127),Z1746,Z1746⟩,⟨(R u54 Z2720 54),(R (R Z7141 u44 44) u108 108),(R u54 Z2720 54),(R u54 Z2720 54)⟩,Z4211⟩,⟨⟨Z958,Z5315,Z958,Z958⟩,⟨(R u109 Z1899 109),Z5796,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R Z3069 u127 127),(R Z7405 u16 16),(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R Z4394 u93 93)⟩⟩,⟨⟨⟨Z194,(R Z4679 u117 117),Z194,Z194⟩,⟨(R u57 Z1242 57),Z5444,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2202,Z6770,Z2202,Z2202⟩,⟨Z3579,(R Z7785 u116 116),Z3579,Z3579⟩⟩,⟨⟨Z440,Z4852,Z440,Z440⟩,⟨Z1554,(R (R Z5555 u93 93) u117 117),Z1554,Z1554⟩,⟨(R u121 Z2547 121),Z6986,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3861⟩,⟨⟨(R (R Z805 u78 78) u79 79),Z5237,(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨Z1765,Z5673,Z1765,Z1765⟩,⟨(R u120 Z2857 120),(R (R Z7200 u16 16) u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4260 u93 93)⟩,⟨⟨Z1046,(R Z5338 u93 93),Z1046,Z1046⟩,⟨(R Z1976 u118 118),Z5855,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3317,(R (R (R Z7479 u16 16) u44 44) u108 108),Z3317,Z3317⟩,Z4431⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4462,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5343,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1987 7),(R Z5864 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3326,Z7506,Z3326,Z3326⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4695 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1265 121),Z5455,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2213 u44 44),(R (R Z6791 u16 16) u116 116),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3595,(R (R Z7799 u44 44) u108 108),Z3595,Z3595⟩⟩,⟨⟨(R u14 Z453 14),(R Z4858 u127 127),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1560,(R Z5570 u93 93),Z1560,Z1560⟩,⟨Z2564,(R (R Z7012 u44 44) u108 108),Z2564,Z2564⟩,Z3868⟩,⟨⟨(R u1 Z814 1),(R Z5246 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1777,Z5688,Z1777,Z1777⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),Z7232,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩,Z4274⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4506,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1119,(R Z5369 u117 117),Z1119,Z1119⟩,⟨Z2030,Z6146,Z2030,Z2030⟩,⟨Z3386,Z7582,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z305 7),Z4771,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1339,(R Z5480 u127 127),Z1339,Z1339⟩,⟨(R (R u109 Z2344 109) u125 125),(R (R Z6835 u44 44) u108 108),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3656,(R (R (R Z7849 u44 44) u108 108) u116 116),Z3656,Z3656⟩⟩,⟨⟨Z503,Z4892,Z503,Z503⟩,⟨(R u92 Z1638 92),(R Z5594 u117 117),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2620,(R Z7053 u16 16),Z2620,Z2620⟩,(R Z3996 u93 93)⟩,⟨⟨(R Z885 u20 20),Z5266,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1816,Z5718,Z1816,Z1816⟩,⟨(R u121 Z2956 121),(R (R Z7283 u44 44) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4571,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1163 71),Z5403,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,(R (R Z6478 u44 44) u108 108),Z2083,Z2083⟩,⟨Z3456,Z7653,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z340 7),Z4807,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u92 Z1423 92),(R Z5511 u93 93),(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨Z2420,(R (R (R Z6879 u44 44) u108 108) u116 116),Z2420,Z2420⟩,Z3756⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R Z5204 u117 117),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R u65 Z1704 65),Z5619,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2661 u116 116),(R (R Z7103 u44 44) u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4048 u127 127)⟩,⟨⟨Z917,Z5298,Z917,Z917⟩,⟨Z1848,Z5768,Z1848,Z1848⟩,⟨(R u57 Z3030 57),(R (R Z7339 u44 44) u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4353 u117 117)⟩⟩,⟨⟨⟨Z141,Z4650,Z141,Z141⟩,⟨(R u120 Z1217 120),(R (R Z5427 u93 93) u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6717,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3546,(R (R (R Z7728 u44 44) u108 108) u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z392 1),(R Z4834 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5536 u93 93),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R (R Z2503 u108 108) u128 128),Z6953,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3823⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),(R Z5224 u93 93),(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨Z1754,(R Z5652 u127 127),Z1754,Z1754⟩,⟨(R Z2745 u61 61),Z7152,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4231⟩,⟨⟨(R u92 (R u84 Z1001 84) 92),Z5321,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u54 Z1940 54),(R Z5806 u127 127),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R Z7430 u16 16) u44 44) u108 108),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4470,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1079,Z5350,Z1079,Z1079⟩,⟨(R u7 Z1996 7),Z6002,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3341,(R (R Z7518 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z247,Z4704,Z247,Z247⟩,⟨(R u121 Z1277 121),(R Z5460 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2230,Z6806,Z2230,Z2230⟩,⟨Z3613,(R (R Z7819 u44 44) u108 108),Z3613,Z3613⟩⟩,⟨⟨Z470,(R Z4864 u117 117),Z470,Z470⟩,⟨Z1566,(R Z5575 u93 93),Z1566,Z1566⟩,⟨(R u54 Z2572 54),(R (R Z7023 u44 44) u108 108),(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3882⟩,⟨⟨(R u1 Z827 1),Z5251,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1790,Z5696,Z1790,Z1790⟩,⟨(R u57 Z2939 57),Z7258,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4289⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4511 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1126 u118 118),Z5375,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2053 u56 56),Z6270,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3425,(R (R Z7608 u44 44) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z319 71),Z4778,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1362 u28 28),(R Z5493 u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u126 (R u109 Z2377 109) 126),(R (R Z6852 u44 44) u108 108),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3679⟩,⟨⟨Z523,(R Z4899 u117 117),Z523,Z523⟩,⟨(R u92 Z1649 92),Z5599,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2633,(R Z7069 u16 16),Z2633,Z2633⟩,Z4002⟩,⟨⟨(R u84 Z891 84),Z5271,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1821,(R Z5734 u117 117),Z1821,Z1821⟩,⟨(R u121 Z2963 121),(R Z7295 u16 16),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4584,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1171 71),(R Z5408 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2112 121),(R Z6526 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3491,(R (R Z7669 u44 44) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z362 71),(R Z4814 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u92 Z1427 92),(R Z5516 u93 93),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u109 Z2429 109),Z6892,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3760⟩,⟨⟨Z577,Z5209,Z577,Z577⟩,⟨Z1726,Z5632,Z1726,Z1726⟩,⟨Z2668,Z7112,Z2668,Z2668⟩,Z4196⟩,⟨⟨(R Z940 u20 20),(R Z5303 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1866 u108 108),(R Z5775 u117 117),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z3034 57),Z7371,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4364⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4666,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u120 Z1223 120),Z5433,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2180,Z6725,Z2180,Z2180⟩,⟨Z3564,(R (R Z7772 u44 44) u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z421 65),Z4842,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5541 u93 93) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2507,Z6965,Z2507,Z2507⟩,Z3835⟩,⟨⟨(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),(R Z5229 u93 93),(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46)⟩,⟨Z1758,(R Z5659 u117 117),Z1758,Z1758⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R Z7167 u44 44) u108 108),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4248⟩,⟨⟨(R u92 (R u84 Z1010 84) 92),(R Z5326 u127 127),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z1957,(R (R Z5813 u117 117) u127 127),Z1957,Z1957⟩,⟨(R u126 Z3209 126),(R (R (R Z7457 u16 16) u44 44) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4486,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u54 Z1086 54),Z5354,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u71 Z2012 71),(R (R Z6086 u44 44) u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3357,Z7546,Z3357,Z3357⟩⟩,⟨⟨Z292,(R Z4715 u117 117),Z292,Z292⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5467,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2237 u108 108),(R (R Z6814 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3618,(R (R (R Z7828 u44 44) u108 108) u116 116),Z3618,Z3618⟩⟩,⟨⟨Z486,Z4871,Z486,Z486⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R Z5582 u93 93) u117 117),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R Z2584 u58 58),(R (R Z7033 u44 44) u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3955⟩,⟨⟨(R u65 Z847 65),Z5256,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1796,(R Z5701 u127 127),Z1796,Z1796⟩,⟨(R u57 Z2946 57),(R (R Z7268 u44 44) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4298 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4534,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1132 7),Z5380,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2067,(R (R Z6342 u16 16) u116 116),Z2067,Z2067⟩,⟨Z3433,(R (R Z7619 u44 44) u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z326 71),(R Z4783 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1366 u28 28),(R Z5498 u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 Z2388 126),(R (R Z6865 u44 44) u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3708⟩,⟨⟨(R Z541 u79 79),Z5195,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u1 Z1672 1),Z5606,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2651,(R Z7076 u16 16),Z2651,Z2651⟩,Z4014⟩,⟨⟨(R u84 Z901 84),(R Z5276 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1828,(R Z5742 u127 127),Z1828,Z1828⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7308,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4330⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4597,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1203 u20 20),(R Z5417 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6618,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z3503,(R Z7676 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4822 u93 93) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5522 u93 93),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z6913 u44 44) u108 108),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3776⟩,⟨⟨(R u92 Z584 92),Z5213,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨Z1741,Z5638,Z1741,Z1741⟩,⟨(R (R Z2689 u20 20) u56 56),(R (R Z7124 u44 44) u108 108),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z4207⟩,⟨⟨(R u84 Z947 84),(R Z5312 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5782 u127 127),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u121 Z3058 121),(R (R Z7384 u44 44) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4372 u93 93)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4675,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u120 Z1228 120),Z5438,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2187,Z6755,Z2187,Z2187⟩,⟨Z3572,Z7782,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z428 65),(R Z4848 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1544 126),(R (R Z5550 u93 93) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2535 121),(R (R Z6978 u44 44) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3858⟩,⟨⟨(R u7 Z723 7),(R (R Z5234 u93 93) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1762,Z5667,Z1762,Z1762⟩,⟨Z2836,(R Z7193 u16 16),Z2836,Z2836⟩,Z4255⟩,⟨⟨Z1032,(R Z5333 u93 93),Z1032,Z1032⟩,⟨(R Z1971 u118 118),(R Z5842 u127 127),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7474 u16 16),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4495,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u54 Z1095 54),(R Z5359 u117 117),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u71 Z2019 71),Z6122,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3375,(R (R (R Z7562 u44 44) u108 108) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z297 u78 78),(R Z4732 u127 127),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u92 Z1317 92),Z5474,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2241,Z6821,Z2241,Z2241⟩,⟨Z3642,(R (R (R Z7838 u44 44) u108 108) u116 116),Z3642,Z3642⟩⟩,⟨⟨Z490,Z4884,Z490,Z490⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5588,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2611 u118 118),Z7044,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3984⟩,⟨⟨Z864,Z5261,Z864,Z864⟩,⟨Z1808,Z5711,Z1808,Z1808⟩,⟨(R u121 Z2951 121),(R Z7276 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4308⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4548,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1143 7),(R Z5389 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2073 120),Z6422,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3451,(R (R (R Z7628 u44 44) u108 108) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4795 u117 117),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1379,(R (R Z5505 u117 117) u127 127),Z1379,Z1379⟩,⟨Z2408,Z6871,Z2408,Z2408⟩,Z3716⟩,⟨⟨Z546,Z5199,Z546,Z546⟩,⟨(R u65 Z1695 65),Z5612,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2657,(R (R Z7091 u44 44) u108 108),Z2657,Z2657⟩,(R Z4036 u117 117)⟩,⟨⟨(R u84 Z906 84),(R Z5281 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1837,(R (R Z5749 u117 117) u127 127),Z1837,Z1837⟩,⟨(R u57 Z3020 57),Z7326,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4345⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4608 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5422 u93 93),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z6690 u44 44) u108 108),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3519,(R (R Z7708 u44 44) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z370 71),Z4829,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u92 Z1436 92),(R (R Z5528 u93 93) u117 117),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨Z2482,(R Z6937 u16 16),Z2482,Z2482⟩,Z3799⟩,⟨⟨Z599,Z5220,Z599,Z599⟩,⟨Z1749,(R Z5643 u117 117),Z1749,Z1749⟩,⟨(R u54 Z2723 54),Z7145,(R u54 Z2723 54),(R u54 Z2723 54)⟩,Z4212⟩,⟨⟨Z961,Z5316,Z961,Z961⟩,⟨(R u109 Z1902 109),(R Z5801 u127 127),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z3071,(R (R (R Z7407 u16 16) u44 44) u108 108),Z3071,Z3071⟩,(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4686,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1244 57),Z5448,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2204,Z6772,Z2204,Z2204⟩,⟨Z3589,Z7786,Z3589,Z3589⟩⟩,⟨⟨(R u14 Z441 14),Z4853,(R u14 Z441 14),(R u14 Z441 14)⟩,⟨Z1555,(R (R Z5558 u93 93) u127 127),Z1555,Z1555⟩,⟨(R u121 Z2548 121),(R (R Z6988 u44 44) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3862⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5238,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1768,Z5674,Z1768,Z1768⟩,⟨(R u120 Z2858 120),Z7209,(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4263⟩,⟨⟨Z1047,(R (R Z5339 u93 93) u127 127),Z1047,Z1047⟩,⟨Z1977,(R Z5856 u127 127),Z1977,Z1977⟩,⟨Z3318,(R (R (R Z7483 u16 16) u44 44) u108 108),Z3318,Z3318⟩,Z4434⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25222 ok25222)
