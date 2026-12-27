import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s29038 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116561923440716) (lf 90117) (lf 90117)) (node (lf 12282405043) (lf 9150548936441364922432) (lf 12282405043) (lf 12282405043)) (node (lf 6510288981) (lf 7674539163777948139528) (lf 6510288981) (lf 6510288981)) (lf 3195173)) (node (node (lf 647199) (lf 7527136367765052981292) (lf 647199) (lf 647199)) (node (lf 4094124061) (lf 9150593984532266614870) (lf 4094124061) (lf 4094124061)) (node (lf 15504007331) (lf 7674737324360576057356) (lf 15504007331) (lf 15504007331)) (lf 3375457)) (node (node (lf 1269787) (lf 7822338320538517733428) (lf 1269787) (lf 1269787)) (node (lf 4765294601) (lf 1130522263121756172) (lf 4765294601) (lf 4765294601)) (node (lf 7584194605) (lf 8560262121186212380714) (lf 7584194605) (lf 7584194605)) (lf 102265050841116)) (node (node (lf 1368103) (lf 963870381855916086) (lf 1368103) (lf 1368103)) (node (lf 7583965201) (lf 1130507971886301232) (lf 7583965201) (lf 7583965201)) (lf 16712130743) (lf 1080949679992815644))) (node (node (node (lf 1597587) (lf 123159664394326) (lf 1597587) (lf 1597587)) (node (lf 12148162724) (lf 8486457149184428113996) (lf 12148162724) (lf 12148162724)) (node (lf 52232909840411) (lf 7674701293364533772296) (lf 52232909840411) (lf 52232909840411)) (lf 3244337)) (node (node (lf 12013707411) (lf 954857685043019820) (lf 12013707411) (lf 12013707411)) (node (lf 12953575611) (lf 8855473106447699329120) (lf 12953575611) (lf 12953575611)) (node (lf 65428391780391) (lf 7969741119849947774998) (lf 65428391780391) (lf 65428391780391)) (lf 3342703)) (node (node (lf 15944730714125) (lf 8486466143189543338036) (lf 15944730714125) (lf 15944730714125)) (node (lf 7047159817) (lf 1130507970141470742) (lf 7047159817) (lf 7047159817)) (node (lf 62129856716849) (lf 7674728344649111994430) (lf 62129856716849) (lf 62129856716849)) (lf 7822194192156302082076)) (node (node (lf 102266125508770) (lf 1080963973644107830) (lf 102266125508770) (lf 102266125508770)) (node (lf 963886882651390098) (lf 1044939575007182910) (lf 963886882651390098) (lf 963886882651390098)) (lf 892989) (lf 117659287601196))) (node (node (node (lf 13221601413) (lf 136354877866086) (lf 13221601413) (lf 13221601413)) (node (lf 1107989974220161190) (lf 1035940071595622476) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510338135) (lf 8191327221019652587528) (lf 6510338135) (lf 6510338135)) (lf 3522881)) (node (node (lf 99516339626131) (lf 8855446056262632734764) (lf 99516339626131) (lf 99516339626131)) (node (lf 6644392003) (lf 138003608412254) (lf 6644392003) (lf 6644392003)) (node (lf 9076870068535266394310) (lf 7969849208440028119066) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506553)) (node (node (lf 4228112407) (lf 7822257256844736544822) (lf 4228112407) (lf 4228112407)) (node (lf 44535388921869) (lf 1130522264061280282) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 8560181070686570725444) (lf 974947) (lf 974947)) (lf 9150395794262824747036)) (node (node (lf 96768634470564) (lf 9150539925943575281722) (lf 96768634470564) (lf 96768634470564)) (node (lf 990910679573102740) (lf 1130517869235929162) (lf 990910679573102740) (lf 990910679573102740)) (lf 3260675) (lf 12080463924))) (node (node (node (lf 1155085) (lf 7527091331768779194412) (lf 1155085) (lf 1155085)) (node (lf 34638576115739) (lf 8486511196778003169364) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101321437) (lf 8559955859918876213260) (lf 15101321437) (lf 15101321437)) (lf 3391829)) (node (node (lf 84023517546408279781031942) (lf 9150404814656219037748) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14295867589) (lf 1130525561388253192) (lf 14295867589) (lf 14295867589)) (node (lf 61030211084387) (lf 7674701309857208188966) (lf 61030211084387) (lf 61030211084387)) (lf 3539327)) (node (node (lf 12013838499) (lf 9150449851752004452406) (lf 12013838499) (lf 12013838499)) (node (lf 990906280989720716) (lf 1130514568285077542) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1126035161941164210) (lf 8560289163674697580624) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 7527136358968959959068)) (node (node (lf 62126769446957) (lf 8265060184905422045248) (lf 62126769446957) (lf 62126769446957)) (node (lf 118211661586583) (lf 5682227753418909384712) (lf 118211661586583) (lf 118211661586583)) (lf 3211535) (lf 117660227125306)))) (node (node (node (node (lf 548871) (lf 126457528238156) (lf 548871) (lf 548871)) (node (lf 12550856883) (lf 1080969471202115648) (lf 12550856883) (lf 12550856883)) (node (lf 123709622509781) (lf 7305658325498614562824) (lf 123709622509781) (lf 123709622509781)) (lf 3260711)) (node (node (lf 5435957261) (lf 8486367059599694495788) (lf 5435957261) (lf 5435957261)) (node (lf 4094074925) (lf 9150666042126304673878) (lf 4094074925) (lf 4094074925)) (node (lf 15637979301) (lf 7969930265536739541004) (lf 15637979301) (lf 15637979301)) (lf 3514795)) (node (node (lf 85231410240267290920763402) (lf 918833287144243252) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7047159879) (lf 1130494775867523092) (lf 7047159879) (lf 7047159879)) (node (lf 7584211051) (lf 7674728336952530599984) (lf 7584211051) (lf 7584211051)) (lf 117658213859356)) (node (node (lf 10847144912192639614982) (lf 9150548930943806783542) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15034097868) (lf 1130522265537675312) (lf 15034097868) (lf 15034097868)) (lf 2039929) (lf 9150593952646429409308))) (node (node (node (lf 872488965) (lf 136353804124246) (lf 872488965) (lf 872488965)) (node (lf 1499191) (lf 8265105227498765598796) (lf 1499191) (lf 1499191)) (node (lf 1558297154224209946) (lf 7305793433487435923464) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3178809)) (node (node (lf 14161207443) (lf 8855392013067104190508) (lf 14161207443) (lf 14161207443)) (node (lf 1581121) (lf 1080990361923174502) (lf 1581121) (lf 1581121)) (node (lf 108203214755541699262988326) (lf 7305766419586253045782) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3482023)) (node (node (lf 10537361549) (lf 1035926877187555380) (lf 10537361549) (lf 10537361549)) (node (lf 58829979623499) (lf 1130522263792844822) (lf 58829979623499) (lf 58829979623499)) (node (lf 13577312605488510795824) (lf 7674737351848366751806) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 774704904928591900)) (node (node (lf 26941055131661) (lf 7896071256936496496698) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544308434414017740820) (lf 1130514570298343492) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 7986864223) (lf 11543593004))) (node (node (node (lf 7231862348606289805445) (lf 6862999537914772619308) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 9076653868811560468630) (lf 1117004865827848268) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376054815) (lf 5682263784414951669772) (lf 6376054815) (lf 6376054815)) (lf 3342663)) (node (node (lf 12147925125) (lf 9150620983040286703660) (lf 12147925125) (lf 12147925125)) (node (lf 15235326147) (lf 1130485978969063432) (lf 15235326147) (lf 15235326147)) (node (lf 9076870068535266164902) (lf 7969759141945038684196) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391869)) (node (node (lf 1843357) (lf 8486340043499488362550) (lf 1843357) (lf 1843357)) (node (lf 114912724082885) (lf 1130494776941264932) (lf 114912724082885) (lf 114912724082885)) (node (lf 679987) (lf 8560226106682844512324) (lf 679987) (lf 679987)) (lf 7896026204447548293148)) (node (node (lf 1450155) (lf 1080966172667232314) (lf 1450155) (lf 1450155)) (node (lf 48934106488855) (lf 1130534361910591562) (lf 48934106488855) (lf 48934106488855)) (lf 3482023) (lf 105565330604086))) (node (node (node (lf 81000833945388945089052676) (lf 819749697295401004) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11584834534455804051482) (lf 1035944469642133588) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101305049) (lf 6272631652368769122316) (lf 15101305049) (lf 15101305049)) (lf 3539285)) (node (node (lf 118209782145171) (lf 8486340042399976734772) (lf 118209782145171) (lf 118209782145171)) (node (lf 954875284410613892) (lf 1130485979237498892) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61030076801099) (lf 7969876236634862157862) (lf 61030076801099) (lf 61030076801099)) (lf 868363)) (node (node (lf 8338730055520019054755) (lf 8265060179407863906358) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449747535) (lf 1130534359494672422) (lf 7449747535) (lf 7449747535)) (lf 2023543) (lf 8486367050803601473564)) (node (node (lf 1369155862660481040) (lf 9150503900445091135552) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 8191327264458147414166) (lf 7674476113383164837896) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195157) (lf 12483117114)))) (node (node (node (node (lf 286739) (lf 117661971955796) (lf 286739) (lf 286739)) (node (lf 12550824083) (lf 8855446067257749012544) (lf 12550824083) (lf 12550824083)) (node (lf 15101272279) (lf 7674611221371986198536) (lf 15101272279) (lf 15101272279)) (lf 3195179)) (node (node (lf 1204243) (lf 7822338316140471222316) (lf 1204243) (lf 1204243)) (node (lf 35738356244535) (lf 1117015860944044122) (lf 35738356244535) (lf 35738356244535)) (node (lf 15168209060) (lf 7674701299961603538964) (lf 15168209060) (lf 15168209060)) (lf 3506535)) (node (node (lf 85232590957989897410068490) (lf 954862083089530932) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 7047094341) (lf 1130517865612050452) (lf 7047094341) (lf 7047094341)) (node (lf 7449960527) (lf 8191246178216592326704) (lf 7449960527) (lf 7449960527)) (lf 10469851164)) (node (node (lf 1400875) (lf 1080963973643976758) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 1130534360165761072) (lf 5839167571) (lf 5839167571)) (lf 13872496543863466164312) (lf 1116978477548781596))) (node (node (node (lf 1409392645) (lf 16107044954) (lf 1409392645) (lf 1409392645)) (node (lf 34638307680295) (lf 1035940071327088716) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101304989) (lf 8560172030501967134728) (lf 15101304989) (lf 15101304989)) (lf 3359035)) (node (node (lf 1220629) (lf 9150548925446248644652) (lf 1220629) (lf 1220629)) (node (lf 1441187619047702576) (lf 137998105485324) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 131407277777095) (lf 8191210135125922136086) (lf 131407277777095) (lf 131407277777095)) (lf 3424627)) (node (node (lf 10537312397) (lf 8486511179185817124916) (lf 10537312397) (lf 10537312397)) (node (lf 99740291179273090748661770) (lf 1130494776270176282) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789224625) (lf 7969903271426765963326) (lf 132506789224625) (lf 132506789224625)) (lf 6862999529118679597084)) (node (node (lf 59926672416805) (lf 864793390150582330) (lf 59926672416805) (lf 59926672416805)) (node (lf 117112149942421) (lf 1130531062973005892) (lf 117112149942421) (lf 117112149942421)) (lf 210014640652382) (lf 102266661453876))) (node (node (node (lf 581639) (lf 810742496966901804) (lf 581639) (lf 581639)) (node (lf 8120705077) (lf 8486466160781729382484) (lf 8120705077) (lf 8120705077)) (node (lf 1835231) (lf 6493920523659648335884) (lf 1835231) (lf 1835231)) (lf 3244363)) (node (node (lf 117110136348821) (lf 7084369478396991160372) (lf 117110136348821) (lf 117110136348821)) (node (lf 14161633475) (lf 1130496974085505032) (lf 14161633475) (lf 14161633475)) (node (lf 7584161895) (lf 7969849213937586257956) (lf 7584161895) (lf 7584161895)) (lf 3506557)) (node (node (lf 1335331) (lf 7527136373262611120182) (lf 1335331) (lf 1335331)) (node (lf 121510062301381) (lf 1130525563267301412) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023635) (lf 8560226107782356140102) (lf 2023635) (lf 2023635)) (lf 8855256896282189807644)) (node (node (lf 1400999) (lf 8855473085556978401338) (lf 1400999) (lf 1400999)) (node (lf 103367511405016791359471638) (lf 1130534362313244752) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3211529) (lf 12214550582))) (node (node (node (lf 112711552966797) (lf 7527109346167288709164) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015911211163) (lf 1117009263874359380) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859683) (lf 7674638245168773726220) (lf 1859683) (lf 1859683)) (lf 3359067)) (node (node (lf 14563860629) (lf 7822284277342989189172) (lf 14563860629) (lf 14563860629)) (node (lf 127008023044291) (lf 1130496974353940492) (lf 127008023044291) (lf 127008023044291)) (node (lf 13355938164705535475754) (lf 8191327237512327004198) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 1008911876090232839)) (node (node (lf 99517413499043) (lf 9150503894947532996662) (lf 99517413499043) (lf 99517413499043)) (node (lf 6375989319) (lf 1130512369530224682) (lf 6375989319) (lf 6375989319)) (lf 8121147447) (lf 8486421093999130017820)) (node (node (lf 16174686381) (lf 8486457142587358347328) (lf 16174686381) (lf 16174686381)) (node (lf 9076798001593970114710) (lf 6124994647185017716744) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277079) (lf 116561118134336)))) (node (node (node (node (lf 1204357) (lf 14227947604) (lf 1204357) (lf 1204357)) (node (lf 4094074901) (lf 1080969471202246720) (lf 4094074901) (lf 4094074901)) (node (lf 16711885013) (lf 7674638242969750470664) (lf 16711885013) (lf 16711885013)) (lf 3391789)) (node (node (lf 3422773267) (lf 918828889097732140) (lf 3422773267) (lf 3422773267)) (node (lf 4228341815) (lf 131948912394330) (lf 4228341815) (lf 4228341815)) (node (lf 61029942616103) (lf 8560226080294565445652) (lf 61029942616103) (lf 61029942616103)) (lf 3441003)) (node (node (lf 12483526811) (lf 8855392017465150701620) (lf 12483526811) (lf 12483526811)) (node (lf 7046995977) (lf 1130493676490096662) (lf 7046995977) (lf 7046995977)) (node (lf 1974385) (lf 8560262124484747264048) (lf 1974385) (lf 1974385)) (lf 6715389547731715719196)) (node (node (lf 10994736881380184383498) (lf 8855446061760190873654) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 14295916739) (lf 1130514569895690302) (lf 14295916739) (lf 14295916739)) (lf 136905708339416) (lf 102266124582956))) (node (node (node (lf 11074084997) (lf 131956428636256) (lf 11074084997) (lf 11074084997)) (node (lf 100617327796375) (lf 8486511192379956658252) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008927826794610844) (lf 8560181037701221892104) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3211583)) (node (node (lf 10182981046450943836164) (lf 1080958476085837868) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4765294659) (lf 138000521404464) (lf 4765294659) (lf 4765294659)) (node (lf 127008828350631) (lf 7969930271034297679894) (lf 127008828350631) (lf 127008828350631)) (lf 3408249)) (node (node (lf 990878240020267148) (lf 8855473082258443518004) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1671371) (lf 1130511268944838682) (lf 1671371) (lf 1671371)) (node (lf 1085498367650955440) (lf 8781623061066245931070) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 8264952078723155656732)) (node (node (lf 97318390292621) (lf 8486421110491804434490) (lf 97318390292621) (lf 97318390292621)) (node (lf 990910679573217476) (lf 1130522267014070342) (lf 990910679573217476) (lf 990910679573217476)) (lf 3187075) (lf 117659824472116))) (node (node (node (lf 106507) (lf 8855247897879028072492) (lf 106507) (lf 106507)) (node (lf 171531867521076) (lf 1035944469373599828) (lf 171531867521076) (lf 171531867521076)) (node (lf 1585320401457315920) (lf 7453151215494289850380) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457357)) (node (node (lf 10256632915856606773254) (lf 819754094268170292) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 5704884293) (lf 1130512367248523272) (lf 5704884293) (lf 5704884293)) (node (lf 16712016103) (lf 7969930278730879074340) (lf 16712016103) (lf 16712016103)) (lf 3408255)) (node (node (lf 3422904355) (lf 8265006136212335362102) (lf 3422904355) (lf 3422904355)) (node (lf 990906280989769924) (lf 855775196517744678) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2056371) (lf 8781623065464292442182) (lf 2056371) (lf 2056371)) (lf 8264979100320919928860)) (node (node (lf 1958055) (lf 9150666026733141884986) (lf 1958055) (lf 1958055)) (node (lf 122610110881943) (lf 1130534363252768862) (lf 122610110881943) (lf 122610110881943)) (lf 3178765) (lf 131953610063926))) (node (node (node (lf 112161730035853) (lf 8486340038001930223660) (lf 112161730035853) (lf 112161730035853)) (node (lf 1126002723126591642) (lf 1117010363385856086) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1892579) (lf 7969849200743446724620) (lf 1892579) (lf 1892579)) (lf 3490139)) (node (node (lf 1777813) (lf 8486367063997741006900) (lf 1777813) (lf 1777813)) (node (lf 126458200121538) (lf 1130512367516958732) (lf 126458200121538) (lf 126458200121538)) (node (lf 7584194667) (lf 7674728333653995716650) (lf 7584194667) (lf 7584194667)) (lf 1117015860944044043)) (node (node (lf 12148121765) (lf 8486457137089800208438) (lf 12148121765) (lf 12148121765)) (node (lf 6510223437) (lf 1130525563669954602) (lf 6510223437) (lf 6510223437)) (lf 7986798679) (lf 8265105201110486532124)) (node (node (lf 1466419) (lf 963875879414054976) (lf 1466419) (lf 1466419)) (node (lf 66526426882133) (lf 7674521149379438624776) (lf 66526426882133) (lf 66526426882133)) (lf 3277083) (lf 126456722931776))))) (node (node (node (node (node (lf 155653) (lf 117661435084876) (lf 155653) (lf 155653)) (node (lf 12550840499) (lf 1008911876090445888) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769429) (lf 7305649318299359805448) (lf 66526963769429) (lf 66526963769429)) (lf 3162407)) (node (node (lf 9961593097067841011718) (lf 7822284272944942678060) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 4362575925) (lf 8855473100950141190230) (lf 4362575925) (lf 4362575925)) (node (lf 15638225093) (lf 7969885229540465754124) (lf 15638225093) (lf 15638225093)) (lf 3408225)) (node (node (lf 50029725442067) (lf 918833286070501428) (lf 50029725442067) (lf 50029725442067)) (node (lf 5973352519) (lf 1130525561656688652) (lf 5973352519) (lf 5973352519)) (node (lf 7315497005) (lf 7231979457584931782704) (lf 7315497005) (lf 7315497005)) (lf 105563585773596)) (node (node (lf 1324087979878400006) (lf 8265105215404137693238) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 101553901350691461298487312) (lf 1130512369932877872) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16577781975) (lf 1116978477548650524))) (node (node (node (lf 1597603) (lf 126458199326806) (lf 1597603) (lf 1597603)) (node (lf 12148162708) (lf 954875278302806092) (lf 12148162708) (lf 12148162708)) (node (lf 50033349713947) (lf 7969849198544423469064) (lf 50033349713947) (lf 50033349713947)) (lf 3309873)) (node (node (lf 14161191059) (lf 8265096202707324796972) (lf 14161191059) (lf 14161191059)) (node (lf 12953575607) (lf 1080987063388291168) (lf 12953575607) (lf 12953575607)) (node (lf 61029808136231) (lf 8191102048734865047574) (lf 61029808136231) (lf 61029808136231)) (lf 3375473)) (node (node (lf 1279055281468424212) (lf 8855401024664405458996) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 12101532535098593296452) (lf 1130512368188047382) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 62129454063665) (lf 7969876249829001691198) (lf 62129454063665) (lf 62129454063665)) (lf 7895981168451274506268)) (node (node (lf 1417261) (lf 1116992771199942710) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 1130531062570352702) (lf 1744981) (lf 1744981)) (lf 208914994790460) (lf 11543461932))) (node (node (node (lf 11074183301) (lf 16107044970) (lf 11074183301) (lf 11074183301)) (node (lf 1107989974220161174) (lf 8855473095452583051340) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6376087639) (lf 8560262102494514708488) (lf 6376087639) (lf 6376087639)) (lf 3547567)) (node (node (lf 117110136283283) (lf 9150593961442522431532) (lf 117110136283283) (lf 117110136283283)) (node (lf 13356277955) (lf 138004682154094) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394278) (lf 8191210137324945391642) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3187075)) (node (node (lf 6375596055) (lf 7896044233139708969014) (lf 6375596055) (lf 6375596055)) (node (lf 12249124497688531386436) (lf 1130525562596212762) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 974931) (lf 8781541999571487998020) (lf 974931) (lf 974931)) (lf 6863008536317934354460)) (node (node (lf 96768634470540) (lf 9150548933142830039098) (lf 96768634470540) (lf 96768634470540)) (node (lf 1761367) (lf 1130522267282505802) (lf 1761367) (lf 1761367)) (lf 3285391) (lf 131953475846196))) (node (node (node (lf 24740152582149) (lf 7822239236948668891180) (lf 24740152582149) (lf 24740152582149)) (node (lf 34638576050203) (lf 1008922871877861460) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025179345) (lf 8781316788803793485836) (lf 123710025179345) (lf 123710025179345)) (lf 3424597)) (node (node (lf 12282159251) (lf 7084387492795500675124) (lf 12282159251) (lf 12282159251)) (node (lf 117111747289221) (lf 1130531058946473992) (lf 117111747289221) (lf 117111747289221)) (node (lf 61030211084363) (lf 7969849215037097885734) (lf 61030211084363) (lf 61030211084363)) (lf 12080021511)) (node (node (lf 15235063971) (lf 7822338321638029361206) (lf 15235063971) (lf 15235063971)) (node (lf 5436465227) (lf 1130517866820010022) (lf 5436465227) (lf 5436465227)) (node (lf 991349) (lf 8781650092559614853200) (lf 991349) (lf 991349)) (lf 7822284264148849655836)) (node (node (lf 62125695672337) (lf 8486421113790339317824) (lf 62125695672337) (lf 62125695672337)) (node (lf 122609976533143) (lf 6124949611188743929864) (lf 122609976533143) (lf 122609976533143)) (lf 3244303) (lf 12482986042)))) (node (node (node (node (lf 155659) (lf 13691076684) (lf 155659) (lf 155659)) (node (lf 12282388643) (lf 1116998268757950528) (lf 12282388643) (lf 12282388643)) (node (lf 136903762043093) (lf 7674593206973476683784) (lf 136903762043093) (lf 136903762043093)) (lf 3309863)) (node (node (lf 3288473609) (lf 864785693569187884) (lf 3288473609) (lf 3288473609)) (node (lf 4094074909) (lf 1035951066443415642) (lf 4094074909) (lf 4094074909)) (node (lf 15571108036) (lf 8560226075896518934540) (lf 15571108036) (lf 15571108036)) (lf 3408231)) (node (node (lf 85232590831888008332066826) (lf 8855355988668131672116) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5973270537) (lf 1130496974890811412) (lf 5973270537) (lf 5973270537)) (node (lf 7584211047) (lf 7969876242132420296752) (lf 7584211047) (lf 7584211047)) (lf 10469720092)) (node (node (lf 127005875298467) (lf 1008906378532306998) (lf 127005875298467) (lf 127005875298467)) (node (lf 16107839692) (lf 1130525564072607792) (lf 16107839692) (lf 16107839692)) (lf 8121147497) (lf 1035913683316555804))) (node (node (node (lf 1409359877) (lf 15033172058) (lf 1409359877) (lf 1409359877)) (node (lf 4228309031) (lf 8486466156383682871372) (lf 4228309031) (lf 4228309031)) (node (lf 1558295504352788506) (lf 7674728314962298044424) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227961)) (node (node (lf 12013756563) (lf 9150539918246993887276) (lf 12013756563) (lf 12013756563)) (node (lf 35738356260913) (lf 1117019159479009382) (lf 35738356260913) (lf 35738356260913)) (node (lf 108203214782563847118569510) (lf 7453340372176197894166) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3506545)) (node (node (lf 14832345243) (lf 98963160776756) (lf 14832345243) (lf 14832345243)) (node (lf 58829979639883) (lf 1130525562327777302) (lf 58829979639883) (lf 58829979639883)) (node (lf 13577312604388730732592) (lf 7969885257028256448574) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 8855211860285916020764)) (node (node (lf 59926672416811) (lf 864793389076840506) (lf 59926672416811) (lf 59926672416811)) (node (lf 12544308436063486509076) (lf 1130517868833275972) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 7986864191) (lf 131952938975276))) (node (node (node (lf 73735) (lf 7084360466799689891884) (lf 73735) (lf 73735)) (node (lf 4362526773) (lf 9150666036628746534988) (lf 4362526773) (lf 4362526773)) (node (lf 105784551419033653416149022) (lf 6051198665889813790732) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3408201)) (node (node (lf 14295408773) (lf 1080958476085968940) (lf 14295408773) (lf 14295408773)) (node (lf 13624729795) (lf 1130488177992351752) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 7969786163542802956324) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3416479)) (node (node (lf 15101075613) (lf 837769593363054646) (lf 15101075613) (lf 15101075613)) (node (lf 121510062301387) (lf 1130496975964553252) (lf 121510062301387) (lf 121510062301387)) (node (lf 13651122103079349665842) (lf 8560262135479863541828) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 8264961085922410414108)) (node (node (lf 1450151) (lf 1116994970223067194) (lf 1450151) (lf 1450151)) (node (lf 52232641372183) (lf 972891876573773904) (lf 52232641372183) (lf 52232641372183)) (lf 3514795) (lf 112162400469046))) (node (node (node (lf 81000834017446539126980612) (lf 8855256905078282829868) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11584834534455803985946) (lf 8855473099850629562452) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 15101305041) (lf 7969732107153134878732) (lf 15101305041) (lf 15101305041)) (lf 3359063)) (node (node (lf 117659959222418) (lf 8855274923874838855732) (lf 117659959222418) (lf 117659959222418)) (node (lf 1630279) (lf 1130488178260787212) (lf 1630279) (lf 1630279)) (node (lf 61030076604459) (lf 7674737338654227218470) (lf 61030076604459) (lf 61030076604459)) (lf 837764092583575559)) (node (node (lf 1351717) (lf 8486421108292781178934) (lf 1351717) (lf 1351717)) (node (lf 5302214727) (lf 1130500274902138922) (lf 5302214727) (lf 5302214727)) (lf 991351) (lf 864776897476165660)) (node (node (lf 11216124835161333661712) (lf 7896161332227578953792) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 9076798002144061571222) (lf 7969624018563054534664) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227925) (lf 131953878499386)))) (node (node (node (node (lf 548883) (lf 14227816532) (lf 548883) (lf 548883)) (node (lf 6863008549520194945170) (lf 9150593972437638709312) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16711885015) (lf 7010555456314998652936) (lf 16711885015) (lf 16711885015)) (lf 3244331)) (node (node (lf 1543675923) (lf 918828888023990316) (lf 1543675923) (lf 1543675923)) (node (lf 4362592315) (lf 126450951569498) (lf 4362592315) (lf 4362592315)) (node (lf 15570862244) (lf 8191210134026410508308) (lf 15570862244) (lf 15570862244)) (lf 3539303)) (node (node (lf 102814874558611) (lf 8265096207105371308084) (lf 102814874558611) (lf 102814874558611)) (node (lf 5436383241) (lf 1130525562193559572) (lf 5436383241) (lf 5436383241)) (node (lf 13503521126143666995278) (lf 7969930285327948841008) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 131951865233436)) (node (node (lf 58827831877675) (lf 1116992771199811638) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107603027) (lf 1130511271360757822) (lf 6107603027) (lf 6107603027)) (lf 136905708339416) (lf 9150666010240467468316))) (node (node (node (lf 4630618117) (lf 16643981402) (lf 4630618117) (lf 4630618117)) (node (lf 34638307581975) (lf 112157300310092) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832804045) (lf 8781532959386884407304) (lf 14832804045) (lf 14832804045)) (lf 3391803)) (node (node (lf 46732801122323) (lf 1008900880974168108) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953575601) (lf 137999045009434) (lf 12953575601) (lf 12953575601)) (node (lf 135805324288199) (lf 7305793441184017317910) (lf 135805324288199) (lf 135805324288199)) (lf 3506547)) (node (node (lf 14832345237) (lf 1008905279691817012) (lf 14832345237) (lf 14832345237)) (node (lf 99740291233317385855918090) (lf 1130496975293464602) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132507124957392) (lf 7969930293024530235454) (lf 132507124957392) (lf 132507124957392)) (lf 7084360458003596869660)) (node (node (lf 90673421238059478307651620) (lf 8855301948771138011194) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510599237829) (lf 1130534361507938372) (lf 121510599237829) (lf 121510599237829)) (lf 210014640652350) (lf 105565196386356))) (node (node (node (lf 1122313) (lf 8264952087519248678956) (lf 1122313) (lf 1122313)) (node (lf 171528109342772) (lf 963886875604074580) (lf 171528109342772) (lf 171528109342772)) (node (lf 15034212566) (lf 7010429357724455305228) (lf 15034212566) (lf 15034212566)) (lf 3260747)) (node (node (lf 117110136283269) (lf 7527091336166825705524) (lf 117110136283269) (lf 117110136283269)) (node (lf 15235375299) (lf 1130500272620437512) (lf 15235375299) (lf 15235375299)) (node (lf 8121032807) (lf 7674737337554715590692) (lf 8121032807) (lf 8121032807)) (lf 3539325)) (node (node (lf 2617548835) (lf 7822284278442500816950) (lf 2617548835) (lf 2617548835)) (node (lf 114912724033677) (lf 1130534359360454692) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 8781587036667273412678) (lf 2023603) (lf 2023603)) (lf 9150404801462079504412)) (node (node (lf 1564843) (lf 9150620990736868098106) (lf 1564843) (lf 1564843)) (node (lf 103367511432038939215052822) (lf 1130531064315183192) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3227913) (lf 123157516910646))) (node (node (node (lf 94568470126724) (lf 7896044227642150830124) (lf 94568470126724) (lf 94568470126724)) (node (lf 1126004372998078634) (lf 1035945568885227606) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7181492323) (lf 7969786150348663422988) (lf 7181492323) (lf 7181492323)) (lf 3391835)) (node (node (lf 1237129) (lf 7896071253637961613364) (lf 1237129) (lf 1237129)) (node (lf 14362927298) (lf 792710508083281932) (lf 14362927298) (lf 14362927298)) (node (lf 13355938164705535279146) (lf 8560262118987189125158) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 1008911876090232843)) (node (node (lf 11611185315) (lf 7896161326730020814902) (lf 11611185315) (lf 11611185315)) (node (lf 7449731143) (lf 1130514568553513002) (lf 7449731143) (lf 7449731143)) (lf 974951) (lf 9150503880653881835548)) (node (node (lf 16174817457) (lf 954868681233039424) (lf 16174817457) (lf 16174817457)) (node (lf 1777753) (lf 6272568599774962565128) (lf 1777753) (lf 1777753)) (lf 3293463) (lf 117660629778496)))) (node (node (node (node (lf 1335429) (lf 131955623329876) (lf 1335429) (lf 1335429)) (node (lf 3557072917) (lf 1116998268758081600) (lf 3557072917) (lf 3557072917)) (node (lf 16711950553) (lf 7231979435594699227144) (lf 16711950553) (lf 16711950553)) (lf 3457325)) (node (node (lf 5570256915) (lf 8855355984270085161004) (lf 5570256915) (lf 5570256915)) (node (lf 4228341791) (lf 136347495776346) (lf 4228341791) (lf 4228341791)) (node (lf 57731273252903) (lf 7010456384819777716246) (lf 57731273252903) (lf 57731273252903)) (lf 3457387)) (node (node (lf 102265051635858) (lf 9150539922645040398388) (lf 102265051635858) (lf 102265051635858)) (node (lf 7047159889) (lf 1130494776001740822) (lf 7047159889) (lf 7047159889)) (node (lf 62129856946225) (lf 8781623053369664536624) (lf 62129856946225) (lf 62129856946225)) (lf 6862963500321660567580)) (node (node (lf 10994736881380117200906) (lf 9150593966940080570422) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14295916691) (lf 1130517868430622782) (lf 14295916691) (lf 14295916691)) (lf 16712007896) (lf 105564659515436))) (node (node (node (lf 13221568645) (lf 136354475212896) (lf 13221568645) (lf 13221568645)) (node (lf 105015642742935) (lf 1008918473831350348) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 8781541966586139164680) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 10537312403) (lf 1116987273641672748) (lf 10537312403) (lf 10537312403)) (node (lf 5033730115) (lf 138001460928574) (lf 5033730115) (lf 5033730115)) (node (lf 135805726941383) (lf 7010510430214329516058) (lf 135805726941383) (lf 135805726941383)) (lf 3424633)) (node (node (lf 2080595991) (lf 1116991671688314932) (lf 2080595991) (lf 2080595991)) (node (lf 1663170) (lf 1130512368456482842) (lf 1663170) (lf 1663170)) (node (lf 132506722107568) (lf 8781695118660283990078) (lf 132506722107568) (lf 132506722107568)) (lf 8486313007608072929308)) (node (node (lf 95119232770189) (lf 9150503897146556252218) (lf 95119232770189) (lf 95119232770189)) (node (lf 990910679573217428) (lf 1130525565549002822) (lf 990910679573217428) (lf 990910679573217428)) (lf 3195139) (lf 12080332852))) (node (node (node (lf 221195) (lf 9150395803058917769260) (lf 221195) (lf 221195)) (node (lf 1531963) (lf 116555346821204) (lf 1531963) (lf 1531963)) (node (lf 193520556818520) (lf 7674512144379207122956) (lf 193520556818520) (lf 193520556818520)) (lf 3490125)) (node (node (lf 10256777031044682629126) (lf 8264961099116549947444) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 117111747289283) (lf 1130514566271811592) (lf 117111747289283) (lf 117111747289283)) (node (lf 136905372803303) (lf 8191327236412815376420) (lf 136905372803303) (lf 136905372803303)) (lf 3441023)) (node (node (lf 6644129827) (lf 8486367065097252634678) (lf 6644129827) (lf 6644129827)) (node (lf 936861435992506508) (lf 1130507971215212582) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1859795) (lf 8560226109981379395658) (lf 1859795) (lf 1859795)) (lf 8486340029205837201436)) (node (node (lf 1958079) (lf 7822338327135587500096) (lf 1958079) (lf 1958079)) (node (lf 135804250415303) (lf 1130534363923857512) (lf 135804250415303) (lf 135804250415303)) (lf 3195149) (lf 136351656640566))) (node (node (node (lf 918828892453707908) (lf 837764095804915756) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4362575931) (lf 8486511197877514797142) (lf 4362575931) (lf 4362575931)) (node (lf 1859779) (lf 8191210129628363997196) (lf 1859779) (lf 1859779)) (lf 3539291)) (node (node (lf 14563844233) (lf 864790091615698996) (lf 14563844233) (lf 14563844233)) (node (lf 5436399685) (lf 1130514566540247052) (lf 5436399685) (lf 5436399685)) (node (lf 7315742797) (lf 7674737340853250474026) (lf 7315742797) (lf 7315742797)) (lf 94568469331996)) (node (node (lf 11611185285) (lf 954863183674900534) (lf 11611185285) (lf 11611185285)) (node (lf 7583965261) (lf 1130531061228175402) (lf 7583965261) (lf 7583965261)) (lf 7986667575) (lf 8486466129995403804700)) (node (node (lf 3691421747) (lf 8265105220901695832128) (lf 3691421747) (lf 3691421747)) (node (lf 6510288983) (lf 7969669054559328321544) (lf 6510288983) (lf 6510288983)) (lf 3391773) (lf 12885770304))))) (node (node (node (node (node (lf 286725) (lf 13690945612) (lf 286725) (lf 286725)) (node (lf 12148170915) (lf 1035933474257322048) (lf 12148170915) (lf 12148170915)) (node (lf 8120901717) (lf 7674584199774221926408) (lf 8120901717) (lf 8120901717)) (lf 3211559)) (node (node (lf 1140957193) (lf 864785692495446060) (lf 1140957193) (lf 1140957193)) (node (lf 4362575917) (lf 9150621006130030886998) (lf 4362575917) (lf 4362575917)) (node (lf 15638225061) (lf 8191246158425383026700) (lf 15638225061) (lf 15638225061)) (lf 3440993)) (node (node (lf 50031738724379) (lf 8265060178308352278580) (lf 50031738724379) (lf 50031738724379)) (node (lf 7047094343) (lf 1130534357749841932) (lf 7047094343) (lf 7047094343)) (node (lf 1957999) (lf 7969849220534656024624) (lf 1957999) (lf 1957999)) (lf 112160655638556)) (node (node (lf 1324114368157466630) (lf 8486466144289054965814) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 132506252353741) (lf 1130514568956166192) (lf 132506252353741) (lf 132506252353741)) (lf 16577781943) (lf 8486511165991677591580))) (node (node (node (lf 106663500726404) (lf 14362165334) (lf 106663500726404) (lf 106663500726404)) (node (lf 99517749035156) (lf 9150539935839179931724) (lf 99517749035156) (lf 99517749035156)) (node (lf 1558297154224275530) (lf 8560145008904202862600) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3424565)) (node (node (lf 10403111059) (lf 8486457131592242069548) (lf 10403111059) (lf 10403111059)) (node (lf 12819325111) (lf 1117015860944126048) (lf 12819325111) (lf 12819325111)) (node (lf 108203214782563847118798918) (lf 7305703369191469744150) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408241)) (node (node (lf 1279055281468375052) (lf 9150548929844295155764) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12101532535097922191368) (lf 1130514567211335702) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 13577312605488510992464) (lf 8560172060188781084734) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 8264916049926136627228)) (node (node (lf 26941055131685) (lf 9150666024534118629430) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544308436063486623812) (lf 1130534361105285182) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2056413) (lf 123156845821996))) (node (node (node (lf 13221666949) (lf 16643981418) (lf 13221666949) (lf 13221666949)) (node (lf 1107986125593821334) (lf 9150621000632472748108) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6376087631) (lf 8781623031379431981064) (lf 6376087631) (lf 6376087631)) (lf 3227975)) (node (node (lf 12147990677) (lf 1035922479409578028) (lf 12147990677) (lf 12147990677)) (node (lf 13624713411) (lf 1130480481410842632) (lf 13624713411) (lf 13624713411)) (node (lf 8781695141208057757862) (lf 8560226083593100328986) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3219847)) (node (node (lf 6375858207) (lf 837769592289312822) (lf 6375858207) (lf 6375858207)) (node (lf 12249124496039062568972) (lf 1130531060154433562) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974899) (lf 7969903274725300846660) (lf 974899) (lf 974899)) (lf 7084369465202851627036)) (node (node (lf 95119165653132) (lf 1035930175722438714) (lf 95119165653132) (lf 95119165653132)) (node (lf 52232775721031) (lf 1130525565817438282) (lf 52232775721031) (lf 52232775721031)) (lf 3318163) (lf 136351522422836))) (node (node (node (lf 42334217805837) (lf 819749696221659180) (lf 42334217805837) (lf 42334217805837)) (node (lf 32439015923739) (lf 8855446078252865290324) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101321433) (lf 8191029985643268849676) (lf 15101321433) (lf 15101321433)) (lf 3473749)) (node (node (lf 14429642899) (lf 7527109350565335220276) (lf 14429642899) (lf 14429642899)) (node (lf 13758931077) (lf 1130534357481406472) (lf 13758931077) (lf 13758931077)) (node (lf 61030211084331) (lf 8191210143922015158310) (lf 61030211084331) (lf 61030211084331)) (lf 12080021515)) (node (node (lf 12013887651) (lf 7896125297933001785398) (lf 12013887651) (lf 12013887651)) (node (lf 5436465223) (lf 1130522264866586662) (lf 5436465223) (lf 5436465223)) (node (lf 958549) (lf 8781695128555888640080) (lf 958549) (lf 958549)) (lf 864776896402423836)) (node (node (lf 62126769446929) (lf 918839884214009920) (lf 62126769446929) (lf 62126769446929)) (node (lf 135804116066455) (lf 7231754255613330292744) (lf 135804116066455) (lf 135804116066455)) (lf 3260687) (lf 123157785346106)))) (node (node (node (node (lf 286731) (lf 131955086458956) (lf 286731) (lf 286731)) (node (lf 12282388627) (lf 8486511185782886891584) (lf 12282388627) (lf 12282388627)) (node (lf 14564384981) (lf 7969741112153366380552) (lf 14564384981) (lf 14564384981)) (lf 3326247)) (node (node (lf 5435957257) (lf 8855301941074556616748) (lf 5435957257) (lf 5435957257)) (node (lf 4094009373) (lf 123152416637018) (lf 4094009373) (lf 4094009373)) (node (lf 15571108004) (lf 8560262104693537964044) (lf 15571108004) (lf 15571108004)) (lf 3424615)) (node (node (lf 85232590957989897477251082) (lf 9150503893848021368884) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 7047012361) (lf 1130500273425743892) (lf 7047012361) (lf 7047012361)) (node (lf 7584211023) (lf 7674737344151785357360) (lf 7584211023) (lf 7584211023)) (lf 123155772080156)) (node (node (lf 15503646887) (lf 1035927976699183158) (lf 15503646887) (lf 15503646887)) (node (lf 16107962577) (lf 1044931878425788464) (lf 16107962577) (lf 16107962577)) (lf 8121147481) (lf 8855473069064303984668))) (node (node (node (lf 2483101701) (lf 15435874394) (lf 2483101701) (lf 2483101701)) (node (lf 4228309015) (lf 9150548943038434689100) (lf 4228309015) (lf 4228309015)) (node (lf 15101305045) (lf 7969876220142187741192) (lf 15101305045) (lf 15101305045)) (lf 3277113)) (node (node (lf 14161240211) (lf 963864884297777196) (lf 14161240211) (lf 14161240211)) (node (lf 4362592305) (lf 9150666050922397696102) (lf 4362592305) (lf 4362592305)) (node (lf 128108608643271) (lf 7674701301061115166742) (lf 128108608643271) (lf 128108608643271)) (lf 3359091)) (node (node (lf 86322065875085) (lf 1080962874132348980) (lf 86322065875085) (lf 86322065875085)) (node (lf 58829979607107) (lf 1130534358420930582) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192074449) (lf 8560181067388035842110) (lf 132507192074449) (lf 132507192074449)) (lf 9150359765465805717532)) (node (node (lf 24741897609229) (lf 8265006138411358617658) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510599237843) (lf 1130522266879852612) (lf 121510599237843) (lf 121510599237843)) (lf 7986733119) (lf 136350985551916))) (node (node (node (lf 188423) (lf 7527082324569524437036) (lf 188423) (lf 188423)) (node (lf 8120623157) (lf 963886874530332756) (lf 8120623157) (lf 8120623157)) (node (lf 15034212566) (lf 6124985642184786214924) (lf 15034212566) (lf 15034212566)) (lf 3457353)) (node (node (lf 14295670933) (lf 1116987273641803820) (lf 14295670933) (lf 14295670933)) (node (lf 14161600707) (lf 1130493675550572552) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 7231979450987862016036) (lf 1908841) (lf 1908841)) (lf 3441021)) (node (node (lf 1843393) (lf 8855274924974350483510) (lf 1843393) (lf 1843393)) (node (lf 114912724082829) (lf 1130507971080994852) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056439) (lf 8781623064364780814404) (lf 2056439) (lf 2056439)) (lf 8486322014807327686684)) (node (node (lf 1564849) (lf 9150593969139103825978) (lf 1564849) (lf 1564849)) (node (lf 103367511432038939215151174) (lf 1130522267685158992) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3383707) (lf 116560447045686))) (node (node (node (lf 95118293049477) (lf 9150404810258172526636) (lf 95118293049477) (lf 95118293049477)) (node (lf 11584825526706189451290) (lf 9150621005030519259220) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101272273) (lf 8191102043237306908684) (lf 15101272273) (lf 15101272273)) (lf 3424599)) (node (node (lf 1237141) (lf 9150422829054728552500) (lf 1237141) (lf 1237141)) (node (lf 6912925767) (lf 1130493675819008012) (lf 6912925767) (lf 6912925767)) (node (lf 58830516477995) (lf 7969885243834116915238) (lf 58830516477995) (lf 58830516477995)) (lf 837769590141796359)) (node (node (lf 1315075282931302404) (lf 918834386655871030) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 6375989323) (lf 1130507971483648042) (lf 6375989323) (lf 6375989323)) (lf 8121147495) (lf 8855301932278463594524)) (node (node (lf 1369155863667154960) (lf 954868680159297600) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 9076770979996205891734) (lf 8559919828922833928200) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162391) (lf 136351925076026)))) (node (node (node (node (lf 548899) (lf 123159530176596) (lf 548899) (lf 548899)) (node (lf 1482805) (lf 1035933474525855808) (lf 1482805) (lf 1482805)) (node (lf 136904298930389) (lf 7231916385199915925512) (lf 136904298930389) (lf 136904298930389)) (lf 3260715)) (node (node (lf 1812111379) (lf 8265060173910305767468) (lf 1812111379) (lf 1812111379)) (node (lf 4362592311) (lf 1080990361923141722) (lf 4362592311) (lf 4362592311)) (node (lf 1892455) (lf 7674737328758622568468) (lf 1892455) (lf 1892455)) (lf 3359083)) (node (node (lf 102265051635858) (lf 8486457135990288580660) (lf 102265051635858) (lf 102265051635858)) (node (lf 7047159877) (lf 1130534358286712852) (lf 7047159877) (lf 7047159877)) (node (lf 16175194343) (lf 8560226095687728234544) (lf 16175194343) (lf 16175194343)) (lf 136349911810076)) (node (node (lf 10994520700901422022666) (lf 8486511180285328752694) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 6107619411) (lf 891817187676307518) (lf 6107619411) (lf 6107619411)) (lf 16712122600) (lf 98967589650476))) (node (node (node (lf 9463472261) (lf 126458870415456) (lf 9463472261) (lf 9463472261)) (node (lf 65425170161703) (lf 1080976068271882316) (lf 65425170161703) (lf 65425170161703)) (node (lf 14832803997) (lf 7674737322161552801800) (lf 14832803997) (lf 14832803997)) (lf 3473723)) (node (node (lf 46732801187861) (lf 1035922479141044268) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953567408) (lf 137999716098084) (lf 12953567408) (lf 12953567408)) (node (lf 128108608413863) (lf 7674728322658879438870) (lf 128108608413863) (lf 128108608413863)) (lf 3252619)) (node (node (lf 14832345229) (lf 8855446060660679245876) (lf 14832345229) (lf 14832345229)) (node (lf 99740291233317385788735498) (lf 1130500273828397082) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507124957360) (lf 8560226103384309628990) (lf 132507124957360) (lf 132507124957360)) (lf 7527082315773431414812)) (node (node (lf 90673421238059478307602444) (lf 9150449853951027707962) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121510599237781) (lf 1130514570432561222) (lf 121510599237781) (lf 121510599237781)) (lf 210014640521278) (lf 112162266251316))) (node (node (node (lf 1188959098322862084) (lf 8486313016404165951532) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1405189058732671028) (lf 9150548947436481200212) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 1827030) (lf 7231790286609372577804) (lf 1827030) (lf 1827030)) (lf 3293515)) (node (node (lf 7822230220957683957892) (lf 7822239241346715402292) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8338874188302428700867) (lf 1130507969201946632) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8121098345) (lf 7969885242734605287460) (lf 8121098345) (lf 8121098345)) (lf 3359103)) (node (node (lf 2885984291) (lf 7896071254737473241142) (lf 2885984291) (lf 2885984291)) (node (lf 121510062301325) (lf 1130496976098770982) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056419) (lf 8191327255104513048646) (lf 2056419) (lf 2056419)) (lf 7084387479601361141788)) (node (node (lf 1958059) (lf 1080966172667363386) (lf 1958059) (lf 1958059)) (node (lf 119311441748167) (lf 1130534362850115672) (lf 119311441748167) (lf 119311441748167)) (lf 3260681) (lf 126456051843126))) (node (node (node (lf 112160656171140) (lf 837764094731173932) (lf 112160656171140) (lf 112160656171140)) (node (lf 1126004372998078618) (lf 117654858448982) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7181459523) (lf 7231979437793722482700) (lf 7181459523) (lf 7181459523)) (lf 3440987)) (node (node (lf 1777815) (lf 864790090541957172) (lf 1777815) (lf 1777815)) (node (lf 15436669122) (lf 1130500272888872972) (lf 15436669122) (lf 15436669122)) (node (lf 13355929156955920744490) (lf 7969786166841337839658) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 1035945568885194763)) (node (node (lf 12148056227) (lf 954863182601158710) (lf 12148056227) (lf 12148056227)) (node (lf 7449862223) (lf 1130517867088445482) (lf 7449862223) (lf 7449862223)) (lf 974935) (lf 8486457122796149047324)) (node (node (lf 132504104607917) (lf 8855392024062220468288) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287348821) (lf 7231799291609604079624) (lf 53332287348821) (lf 53332287348821)) (lf 3195163) (lf 12885639232)))) (node (node (node (node (lf 1597573) (lf 136353669906516) (lf 1597573) (lf 1597573)) (node (lf 93091568025196665124454420) (lf 9150666030031676768320) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1117015867454570708) (lf 7305766411889671651336) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3178801)) (node (node (lf 10134659219) (lf 9150503889449974857772) (lf 10134659219) (lf 10134659219)) (node (lf 11732417495893935570974) (lf 1117024657037197402) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 61029808365607) (lf 8191048005539336503318) (lf 61029808365607) (lf 61029808365607)) (lf 3285391)) (node (node (lf 12483518610) (lf 963869282344288308) (lf 12483518610) (lf 12483518610)) (node (lf 5973352457) (lf 1130496975025029142) (lf 5973352457) (lf 5973352457)) (node (lf 62129856913489) (lf 7305793463174249873470) (lf 62129856913489) (lf 62129856913489)) (lf 7084324429206577840156)) (node (node (lf 102815948431523) (lf 1035927976967716918) (lf 102815948431523) (lf 102815948431523)) (node (lf 14430134467) (lf 1130522266477199422) (lf 14430134467) (lf 14430134467)) (lf 2056379) (lf 112161729380396))) (node (node (node (lf 10000375941) (lf 15435907174) (lf 10000375941) (lf 10000375941)) (node (lf 135802505322647) (lf 8855446073854818779212) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690034775) (lf 7969930263337716285448) (lf 53332690034775) (lf 53332690034775)) (lf 3375425)) (node (node (lf 12147925139) (lf 8486511174787770613804) (lf 12147925139) (lf 12147925139)) (node (lf 5033746499) (lf 138001863581764) (lf 5033746499) (lf 5033746499)) (node (lf 131407143297191) (lf 7231979445490303877146) (lf 131407143297191) (lf 131407143297191)) (lf 3449251)) (node (node (lf 4228112411) (lf 9150666023434607001652) (lf 4228112411) (lf 4228112411)) (node (lf 1679437) (lf 1130514567479771162) (lf 1679437) (lf 1679437)) (node (lf 958563) (lf 7674737355146901635140) (lf 958563) (lf 958563)) (lf 810733701947621404)) (node (node (lf 97318390243469) (lf 8265096210403906191418) (lf 97318390243469) (lf 97318390243469)) (node (lf 972894631594852500) (lf 1130531063107223622) (lf 972894631594852500) (lf 972894631594852500)) (lf 3219847) (lf 123157382692916))) (node (node (node (lf 352267) (lf 6863008545114027376684) (lf 352267) (lf 352267)) (node (lf 34638710399003) (lf 1080980466318393428) (lf 34638710399003) (lf 34638710399003)) (node (lf 193520556818512) (lf 7969660049559096819724) (lf 193520556818512) (lf 193520556818512)) (lf 3178833)) (node (node (lf 10256777044238822162438) (lf 8486322028001467220020) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 13758931139) (lf 1130517864806744072) (lf 13758931139) (lf 13758931139)) (node (lf 16712081641) (lf 7305766428382346068006) (lf 16712081641) (lf 16712081641)) (lf 3473791)) (node (node (lf 11208532131) (lf 864791191127326774) (lf 11208532131) (lf 11208532131)) (node (lf 990906280989769868) (lf 1130511269750145062) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1859763) (lf 8560262142076933308496) (lf 1859763) (lf 1859763)) (lf 8855274910680699322396)) (node (node (lf 1071961176731369638) (lf 7896125303430559924288) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 119311441649815) (lf 5460866824533992112136) (lf 119311441649815) (lf 119311441649815)) (lf 3244301) (lf 105565599039546))) (node (node (node (lf 253969) (lf 8855274919476792344620) (lf 253969) (lf 253969)) (node (lf 4094124085) (lf 1008923971389489238) (lf 4094124085) (lf 4094124085)) (node (lf 1859747) (lf 7674728317161321299980) (lf 1859747) (lf 1859747)) (lf 3277151)) (node (node (lf 1777801) (lf 8855301945472603127860) (lf 1777801) (lf 1777801)) (node (lf 5973270597) (lf 936825696159399948) (lf 5973270597) (lf 5973270597)) (node (lf 7315742765) (lf 8781587021274110623786) (lf 7315742765) (lf 7315742765)) (lf 98966515908636)) (node (node (lf 12148056197) (lf 8855392018564662329398) (lf 12148056197) (lf 12148056197)) (node (lf 62128917192781) (lf 1130534359763107882) (lf 62128917192781) (lf 62128917192781)) (lf 16712130791) (lf 9150548916650155622428)) (node (node (lf 3959857203) (lf 8486466149786613104704) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769431) (lf 6125012661583527231496) (lf 66526963769431) (lf 66526963769431)) (lf 3440925) (lf 131954281152576))))) (node (node (node (node (node (lf 548869) (lf 123158993305676) (lf 548869) (lf 548869)) (node (lf 12148170899) (lf 105560230543424) (lf 12148170899) (lf 12148170899)) (node (lf 8120967257) (lf 7969732104954111623176) (lf 8120967257) (lf 8120967257)) (lf 3227943)) (node (node (lf 3288473613) (lf 8265006130714777223212) (lf 3288473613) (lf 3288473613)) (node (lf 4362575901) (lf 1117010363385987158) (lf 4362575901) (lf 4362575901)) (node (lf 15235326117) (lf 8560181039900245147660) (lf 15235326117) (lf 15235326117)) (lf 3490145)) (node (node (lf 50031738740763) (lf 8486421107193269551156) (lf 50031738740763) (lf 50031738740763)) (node (lf 5436399625) (lf 1130485979774369812) (lf 5436399625) (lf 5436399625)) (node (lf 62129856929895) (lf 7305793455477668479024) (lf 62129856929895) (lf 62129856929895)) (lf 116558702215196)) (node (node (lf 1324114369164140550) (lf 8855401025763917086774) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 131956429430988) (lf 1130517867491098672) (lf 131956429430988) (lf 131956429430988)) (lf 16577650871) (lf 8855446047466539712540))) (node (node (node (lf 1089541) (lf 131955757547606) (lf 1089541) (lf 1089541)) (node (lf 12148048020) (lf 963882476483821644) (lf 12148048020) (lf 12148048020)) (node (lf 1558297154224275482) (lf 8781505937789120135176) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3522869)) (node (node (lf 12013723795) (lf 954857686116761644) (lf 12013723795) (lf 12013723795)) (node (lf 105565935583414) (lf 9150666047623862812768) (lf 105565935583414) (lf 105565935583414)) (node (lf 108203214782563847118798886) (lf 8191147084731138834454) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457393)) (node (node (lf 10537361557) (lf 1008905279020679220) (lf 10537361557) (lf 10537361557)) (node (lf 1663051) (lf 1130517865746268182) (lf 1663051) (lf 1663051)) (node (lf 13577312605488510992432) (lf 8781532989073698357310) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 8486276978811053899804)) (node (node (lf 33538393350187) (lf 7822284280641524072506) (lf 33538393350187) (lf 33538393350187)) (node (lf 12544308436063486623764) (lf 1130512371275055172) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2048220) (lf 126455380754476))) (node (node (node (lf 13221798021) (lf 136355548954736) (lf 13221798021) (lf 13221798021)) (node (lf 1107989974220062870) (lf 1080976068272013388) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6376087583) (lf 5534689831825006821388) (lf 6376087583) (lf 6376087583)) (lf 3293511)) (node (node (lf 14295474325) (lf 8855473077860397006892) (lf 14295474325) (lf 14295474325)) (node (lf 14161584323) (lf 1130484879457419272) (lf 14161584323) (lf 14161584323)) (node (lf 9076843046387410583718) (lf 8560262112390119358490) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375485)) (node (node (lf 1581213) (lf 8264979114614571089974) (lf 1581213) (lf 1581213)) (node (lf 12249124497688531337228) (lf 1130534358689366042) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 811091) (lf 7969930296323065118788) (lf 811091) (lf 811091)) (lf 7822239228152575868956)) (node (node (lf 96768634421388) (lf 102261695660090) (lf 96768634421388) (lf 96768634421388)) (node (lf 52232775720983) (lf 1130531063375659082) (lf 52232775720983) (lf 52232775720983)) (lf 3449251) (lf 102266795671606))) (node (node (node (lf 80999653353768227677749252) (lf 8264961094718503436332) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11584834534455804051498) (lf 9150593983432754987092) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101321425) (lf 6272586616372495335436) (lf 15101321425) (lf 15101321425)) (lf 3490133)) (node (node (lf 14429905047) (lf 8264979113515059462196) (lf 14429905047) (lf 14429905047)) (node (lf 14295801989) (lf 1130484879725854732) (lf 14295801989) (lf 14295801989)) (node (lf 59930564976683) (lf 8560145025396877279270) (lf 59930564976683) (lf 59930564976683)) (lf 15435874315)) (node (node (lf 15235113123) (lf 918834385582129206) (lf 15235113123) (lf 15235113123)) (node (lf 6376005711) (lf 1130525563401519142) (lf 6376005711) (lf 6376005711)) (node (lf 958517) (lf 8781695132953935151192) (lf 958517) (lf 958517)) (lf 8265006121918684200988)) (node (node (lf 1369129474381414416) (lf 8855355995265201438784) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 9076798002144061571270) (lf 7305541231908302716936) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293455) (lf 126456320278586)))) (node (node (node (node (lf 548875) (lf 136353133035596) (lf 548875) (lf 548875)) (node (lf 12550824099) (lf 1008911876761583680) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930391) (lf 8191102041038283653128) (lf 136904298930391) (lf 136904298930391)) (lf 3162411)) (node (node (lf 5436219409) (lf 9150449846254446313516) (lf 5436219409) (lf 5436219409)) (node (lf 1564735) (lf 1080987063388209242) (lf 1564735) (lf 1564735)) (node (lf 127558517031076) (lf 7231979442191768993812) (lf 127558517031076) (lf 127558517031076)) (lf 3457383)) (node (node (lf 85232590957988797898440714) (lf 7896161325630509187124) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 5973352517) (lf 1130507970007253012) (lf 5973352517) (lf 5973352517)) (node (lf 7449960551) (lf 7969885249331675054128) (lf 7449960551) (lf 7449960551)) (lf 126454307012636)) (node (node (lf 126456052375714) (lf 100062672404534) (lf 126456052375714) (lf 126456052375714)) (node (lf 1728595) (lf 1071953476190060592) (lf 1728595) (lf 1728595)) (lf 8121032793) (lf 9150620974244193681436))) (node (node (node (lf 4630585349) (lf 868442) (lf 4630585349) (lf 4630585349)) (node (lf 3691307031) (lf 1008918473160212556) (lf 3691307031) (lf 3691307031)) (node (lf 15101305037) (lf 8191237149027105013768) (lf 15101305037) (lf 15101305037)) (lf 3309881)) (node (node (lf 7748434236364146507923) (lf 8265105209906579554348) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575921) (lf 1117024657037197418) (lf 4362575921) (lf 4362575921)) (node (lf 128108608643239) (lf 7969849206241004863510) (lf 128108608643239) (lf 128108608643239)) (lf 3391859)) (node (node (lf 121506572230797) (lf 1116991671688183860) (lf 121506572230797) (lf 121506572230797)) (node (lf 99739700883462732043010058) (lf 1130493676758532122) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192074417) (lf 8781541996272953114686) (lf 132507192074417) (lf 132507192074417)) (lf 6715425576528734748700)) (node (node (lf 26941055082509) (lf 8486367067296275890234) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510330785989) (lf 1130525565414785092) (lf 121510330785989) (lf 121510330785989)) (lf 7449862207) (lf 100067638165556))) (node (node (node (lf 319495) (lf 7822230229749414133804) (lf 319495) (lf 319495)) (node (lf 8120705079) (lf 8265105231896812109908) (lf 8120705079) (lf 8120705079)) (node (lf 15034212566) (lf 6272559594774731063308) (lf 15034212566) (lf 15034212566)) (lf 3195211)) (node (node (lf 99516339626117) (lf 9150666019036560490540) (lf 99516339626117) (lf 99516339626117)) (node (lf 15235342531) (lf 1130494775062216712) (lf 15235342531) (lf 15235342531)) (node (lf 66528037642343) (lf 7674701308757696561188) (lf 66528037642343) (lf 66528037642343)) (lf 3473789)) (node (node (lf 15033958556) (lf 9150422830154240180278) (lf 15033958556) (lf 15033958556)) (node (lf 112713566560397) (lf 1130512369127571492) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023651) (lf 7969930297422576746566) (lf 2023651) (lf 2023651)) (lf 819740901202378780)) (node (node (lf 1958065) (lf 1035930175990972474) (lf 1958065) (lf 1958065)) (node (lf 103367511432038939215151126) (lf 1130525566220091472) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3178761) (lf 117659958689846))) (node (node (node (lf 112710479093893) (lf 7084387488397454164012) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015911276699) (lf 1080980466318524500) (lf 105015911276699) (lf 105015911276699)) (node (lf 1013431976714764496) (lf 7969759128750899150860) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3490135)) (node (node (lf 10134659209) (lf 7527136372163099492404) (lf 10134659209) (lf 10134659209)) (node (lf 98531217821735768159698950) (lf 1130494775330652172) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13355938164705535475786) (lf 7969930279830390702118) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 864793387331960839)) (node (node (lf 1315079680977813508) (lf 8855355989767643299894) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 7449731147) (lf 1130511270018580522) (lf 7449731147) (lf 7449731147)) (lf 8121147479) (lf 9150449837458353291292)) (node (node (lf 12953460909) (lf 8265096213702441074752) (lf 12953460909) (lf 12953460909)) (node (lf 9076798002144061472918) (lf 7674512142180183867400) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227927) (lf 112163071557696)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126458065109076) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3557187605) (lf 8855473088855513284672) (lf 3557187605) (lf 3557187605)) (node (lf 15101272277) (lf 7305703361494888349704) (lf 15101272277) (lf 15101272277)) (lf 3309867)) (node (node (lf 1812127763) (lf 8486421102795223040044) (lf 1812127763) (lf 1812127763)) (node (lf 4362592287) (lf 1117019159478976602) (lf 4362592287) (lf 4362592287)) (node (lf 61029942616135) (lf 7969930269934786052116) (lf 61029942616135) (lf 61029942616135)) (lf 3391851)) (node (node (lf 10470252690) (lf 954862084163272756) (lf 10470252690) (lf 10470252690)) (node (lf 5973254153) (lf 1130488178931875862) (lf 5973254153) (lf 5973254153)) (node (lf 16108085478) (lf 8191327243009885143088) (lf 16108085478) (lf 16108085478)) (lf 6641602571436743295004)) (node (node (lf 10994736873683535806474) (lf 1008906379203444790) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14430150867) (lf 1130512370872401982) (lf 14430150867) (lf 14430150867)) (lf 16712122584) (lf 100067101294636))) (node (node (node (lf 10000343173) (lf 15033253984) (lf 10000343173) (lf 10000343173)) (node (lf 105015642841239) (lf 1117004865827717196) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832738461) (lf 7969885227341442498568) (lf 14832738461) (lf 14832738461)) (lf 3522875)) (node (node (lf 10182836931262867980292) (lf 94565114265644) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1597507) (lf 138000118751274) (lf 1597507) (lf 1597507)) (node (lf 131407143526599) (lf 7674737329858134196246) (lf 131407143526599) (lf 131407143526599)) (lf 3375481)) (node (node (lf 121506572181645) (lf 9150593965840568942644) (lf 121506572181645) (lf 121506572181645)) (node (lf 13691871426) (lf 1130507970409906202) (lf 13691871426) (lf 13691871426)) (node (lf 132507124760752) (lf 8560262132181328658494) (lf 132507124760752) (lf 132507124760752)) (lf 7822230220953321111580)) (node (node (lf 97318390292645) (lf 918836584605384762) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510330671253) (lf 1130517868967493702) (lf 121510330671253) (lf 121510330671253)) (lf 210014103650366) (lf 116560312827956))) (node (node (node (lf 1122436) (lf 810742498040643628) (lf 1122436) (lf 1122436)) (node (lf 171531867521078) (lf 1008922871206723668) (lf 171531867521078) (lf 171531867521078)) (node (lf 1843297) (lf 7305577262904345001996) (lf 1843297) (lf 1843297)) (lf 3391821)) (node (node (lf 1237015) (lf 7896026217641687826484) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 1130511267736879112) (lf 1613893) (lf 1613893)) (node (lf 16175145191) (lf 8191246171619522560036) (lf 16175145191) (lf 16175145191)) (lf 3383707)) (node (node (lf 2886000675) (lf 864791190053584950) (lf 2886000675) (lf 2886000675)) (node (lf 121509793800333) (lf 1130500274633703462) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056403) (lf 8560262136579375169606) (lf 2056403) (lf 2056403)) (lf 7822257242551085383708)) (node (node (lf 1564839) (lf 1116994970223198266) (lf 1564839) (lf 1564839)) (node (lf 122610110881991) (lf 1130531064717836382) (lf 122610110881991) (lf 122610110881991)) (lf 3293449) (lf 12214681654))) (node (node (node (lf 112161729912964) (lf 8264979109117012951084) (lf 112161729912964) (lf 112161729912964)) (node (lf 1126004372998013082) (lf 1080981565830021206) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7181459491) (lf 7674701295563557027852) (lf 7181459491) (lf 7181459491)) (lf 3473755)) (node (node (lf 1220745) (lf 8265006135112823734324) (lf 1220745) (lf 1220745)) (node (lf 15436792007) (lf 1130507969470382092) (lf 15436792007) (lf 15436792007)) (node (lf 13355938164155175485482) (lf 7969849217236121141290) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 1117015860944044039)) (node (node (lf 99517413499013) (lf 8265096208204882935862) (lf 99517413499013) (lf 99517413499013)) (node (lf 1712209) (lf 1130522265135022122) (lf 1712209) (lf 1712209)) (lf 974903) (lf 963856088204754972)) (node (node (lf 131954281685164) (lf 9150539929242110165056) (lf 131954281685164) (lf 131954281685164)) (node (lf 5973401685) (lf 7305586267904576503816) (lf 5973401685) (lf 5973401685)) (lf 3244315) (lf 123158187999296)))) (node (node (node (node (lf 1335443) (lf 14362034262) (lf 1335443) (lf 1335443)) (node (lf 99517816152213) (lf 8265096220299510841420) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232909905947) (lf 7453340364479616499720) (lf 52232909905947) (lf 52232909905947)) (lf 3211569)) (node (node (lf 10403094675) (lf 7896161321232462676012) (lf 10403094675) (lf 10403094675)) (node (lf 106115691405495) (lf 1035951066711900256) (lf 106115691405495) (lf 106115691405495)) (node (lf 56631493189671) (lf 7453232285785140805654) (lf 56631493189671) (lf 56631493189671)) (lf 3309935)) (node (node (lf 1286173) (lf 8265105214304626065460) (lf 1286173) (lf 1286173)) (node (lf 7047094281) (lf 1130500273559961622) (lf 7047094281) (lf 7047094281)) (node (lf 62129856913457) (lf 7453367415764194721854) (lf 62129856913457) (lf 62129856913457)) (lf 7527046286976412385308)) (node (node (lf 12550758563) (lf 8855473083357955145782) (lf 12550758563) (lf 12550758563)) (node (lf 14430134419) (lf 1130525565012131902) (lf 14430134419) (lf 14430134419)) (lf 958573) (lf 116559775957036))) (node (node (node (lf 11074117765) (lf 131956831289446) (lf 11074117765) (lf 11074117765)) (node (lf 855784546461073558) (lf 9150593979034708475980) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510338139) (lf 8560226073697495678984) (lf 6510338139) (lf 6510338139)) (lf 3408193)) (node (node (lf 14295408787) (lf 1008900881645305900) (lf 14295408787) (lf 14295408787)) (node (lf 5570650179) (lf 138002266234954) (lf 5570650179) (lf 5570650179)) (node (lf 135805189808295) (lf 7674701303260138422298) (lf 135805189808295) (lf 135805189808295)) (lf 3473785)) (node (node (lf 6375596059) (lf 7084387493895012302902) (lf 6375596059) (lf 6375596059)) (node (lf 44535388921925) (lf 1130517866014703642) (lf 44535388921925) (lf 44535388921925)) (node (lf 958547) (lf 7969885260326791331908) (lf 958547) (lf 958547)) (lf 8855247889082935050268)) (node (node (lf 792728653582860428) (lf 8486457139288823463994) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990909030104334484) (lf 1130534361642156102) (lf 990909030104334484) (lf 990909030104334484)) (lf 3252619) (lf 126455917625396))) (node (node (node (lf 614411) (lf 7084369473998944649260) (lf 614411) (lf 614411)) (node (lf 33539064422427) (lf 1117009263874228308) (lf 33539064422427) (lf 33539064422427)) (node (lf 193520556769360) (lf 8191020978444014092300) (lf 193520556769360) (lf 193520556769360)) (lf 3375445)) (node (node (lf 10256777044239291965446) (lf 8855256909476329340980) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 14295802051) (lf 1130522262853320712) (lf 14295802051) (lf 14295802051)) (node (lf 136355549880550) (lf 7453340380972290916390) (lf 136355549880550) (lf 136355549880550)) (lf 3506559)) (node (node (lf 11476967587) (lf 8855301946572114755638) (lf 11476967587) (lf 11476967587)) (node (lf 990904631520952460) (lf 1130512369261789222) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1728691) (lf 8781623070961850581072) (lf 1728691) (lf 1728691)) (lf 9150422815860589019164)) (node (node (lf 1450033) (lf 918839883140268096) (lf 1450033) (lf 1450033)) (node (lf 122609976631495) (lf 5534653800828964536328) (lf 122609976631495) (lf 122609976631495)) (lf 3162383) (lf 116560715481146))) (node (node (node (lf 647185) (lf 9150422824656682041388) (lf 647185) (lf 647185)) (node (lf 4094124077) (lf 8855446079352376918102) (lf 4094124077) (lf 4094124077)) (node (lf 15504007363) (lf 7969876222341210996748) (lf 15504007363) (lf 15504007363)) (lf 3318163)) (node (node (lf 118757323341960) (lf 9150449850652492824628) (lf 118757323341960) (lf 118757323341960)) (node (lf 7047012421) (lf 1130517865075179532) (lf 7047012421) (lf 7047012421)) (node (lf 7584194637) (lf 8191327239711350259754) (lf 7584194637) (lf 7584194637)) (lf 100066027552796)) (node (node (lf 810742502000967812) (lf 9150539923744552026166) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7584096337) (lf 855780694075883568) (lf 7584096337) (lf 7584096337)) (lf 16712130775) (lf 1035913683048022044)) (node (node (lf 3959873587) (lf 963875880487796800) (lf 3959873587) (lf 3959873587)) (node (lf 8120901719) (lf 6272586614173472079880) (lf 8120901719) (lf 8120901719)) (lf 3490077) (lf 136352327729216))))))
set_option maxRecDepth 524288 in
private def p29038 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3966362861e9caf013406c46238c46020a72ac6b50bdd285e50c850f142d394e2f78e518d6a178a311c5e51b7603622e2c5c50c45393e275882e9c9b016c02e8b329c970b742454e478a1e2152722cb3502762c7a720cb3302762c72711c1311bb1386e36185ec9c3301540418e1b0b9d17e634e85f88fcf16740c9850f0fcd08ee3d4850f0f4d002600481cd1721002611d800903be074c0e04e138452060a301ce131c3e2f4444f8e268477388c0948b471c8e08a47208ae5009600240dd8b7d1c8a16e42f686031c4a2da411d8b2d1c32392609d80d89c8b391c7118009037a2e447208ae5011615642a685cf1c8a38b2094c1291c75391e7118009037a2e447208ae50116012c0dd8b7d0346167415382a903ae2da40ab81e70c3a18842dc85bf0c06174c0c1822f165a391602580ed1c8701540158b149c83390c7114e3f8d86180a711c0090b8f07342e1c1d3038500260e98b7d039a2e442e381a9160a06945a9803f00e604a45a3811f0b8e074c5be81cd172206a458281a516a600fc0398131162a01dc02e80951c8a0024596804d0276390406c85ef0b7e178c04185c3113e2f246dfcbd90ca70d8c71840099c8a171c0e98b7d039a2e440d48b05034a2d4c01f807300ee00242e18bc908422f646d18bd108aa0f645ea830307c62efa004cb9103522c140048bc90b8737241a7834d177e2ecc17d8bd0821f020c2fa86c50bc100265c881a9160a04c458a8095067a017471f8bd10a6e0d8c0048e2317b236fc32985c30bf2043c0c98a99028e07845034dbf80ba0cbc15e8bbf029236fa004c10b0bea17e42de85c30bc2194c0418009065d38fe19e8da306a62f645d9889f027e38fa722c1cd0b8e074c5be8b91034a06a40458b53160a2b94721c03f00ad390611781d716d138fe15d810b065e17e434e86529c7b00d402b4e3b8b3a046271cc5f10d3a182271bc0d900aa17b436185ce9c6b0cf41974e33869a0ce270cc091012e3862718cda317a138be2e2860a9c5b075c1224e2b8db21a5e36586969c53182c04185c50bcd38862ce8e209c4f368c5ec4e2582ae060a711c59d028604fc5968b471c43029408e4e1f83ce3876041861d1c371b0c2ef4e13811e079c30e85b90bbe020c1b183650d19376601e8072913f0dc41b6868d977e37245e445c78d1a171c44f403b8076015a44fc59d0ab21eb43cb87a30f3209343ca8223017a031437d811b1c251c8e6ec85b28d1b15342cb87a30826106c22687a108862f622e3c7230b8e03f457245c78d1a15342ca868d051e133426e84d90f561e9c2e387a88d4f149c2e4c5c90d4d1a3644f8e1b0f59171e27c84730ae616cc36a86db0b9a171c351868d0a4a0c1c252403b8aaa00e401d84909c37133439183f3051e36262b585b317b736242c8489f8aaa12342458047113e011c5ed85590aaa15341868bbf1b4a0b0c261815d02fe383e01280bd04451c8e2aa8bd50e4612342458bdb008e0c8444fc05715c91c8e3918e0f113e233270bc01d1193008c0bf489f899a1c8c5ea8e17119e135c464857308e6386c36d85c70d1a129418582fd113d386e14785b29c2f1c8c45d84cd051e155c2a684f91c2e149435185cd0d2a1b542db85b30876110c2a088b109de0fac21080e91c3338545a34e1797aa0c3c18e889f97662b94439c03b00ad1c8e70880e717aa038c70a8b470b4a16742ab83ff080a22b4439889f020a0eec06387229c2b167408e4e1183ae3842709c105168d38462ac854d0489383e2a685969c1b10cc1dc440b8816165a2e5c5cb0d81382e07382449c1315b426985909c0f04140914e058ad616d2701c0c51bfd38062bc82ed079937fe10082229bd7168c22e8deb0d9137f62c085969bf737b422d4df982c6009231ec5cd0c7937de2bf84130b2d37d62bb85b49be703146f8c203044537be22c8ded8cc237ae36586829b6f0e5c2068435018e0eea312c5a31b6e18926f4c2031bcf033411146b18d62152a2fec5fd0cc71af43314de589b6378e2be85949bc3197c338c6d70ce1164e26d85929bbf152c33a86bd0d6137761e6865f0cd71b5c3354ddb8b62376629286d50dae1a8a6ebc4591bab1aec35e86849ba715941fb83910749374600c802105d1373e0b0815f04f1373613a81d304f1372e16583369b930b2c19d4dc79b8e30f41828c369b8f36f461f8309186937160f48dc38c063706361861c84f3167413c4dbf87c6113a6dec31b060630e26ddc69d0be112b625684b30ac136e610182209b6f1af4366416382c2058c2b04db5885e0d726d9c57d0b3136c61b183829b5f008416382c901aa087c2b04dad885e0d821f7c46707190fa61f7855107d136ae23585a69b532b6c2108ae09b4f11842d34da1858a36826d2c2c305e9368e23384509b430d2419b4d9f873a0e7c2af82211b3b05f40ba80249b3710dc2d34d99865213ec6cbc4251b2b168c3388d938dae1b1a6c8c4fb065213ca0d9c5030366186e2d1861b0d521b3a6c7c5571b1b10bc2d34d8b865210aa6c4c6b71b0f1b5c36a4d85815a045a6c1c399073600926bfcd7f1b0313f44214d7f8f5635f60bc87c29af714040f0852a9af307fc148827b04cd35de21e8395084935d627f83429ae735bc1278d718fa60ff43e74d6f8fe60ff43fb4d6d849e1f626b5ca0107f6284a2c8c5630b2135a61bd837f147d) (ReplayFast.packedGroup 6 0x3c6619e83389e2f056c0ac85030d593aee08c8ebb168d0cd627583349e2b16bc5bc4f1386022dba788c28d0d593c3e1318013002a0444196819a9e1b16bc5c542bf9b920cec5dd82c5057d3c2e6e48bc49cf339e45df836b17913c262ef80829e0f38cc5cc4f0582ae0b02731c36d06e2398a781c36d06e22e64780cdc9172d39967328bc4857f0c045d74265894639ba12fc4eb138e065c199833504be09942d482be846b08d411886ac9c5313ac4e342c19c52061215fc503057e0b043564eff8cfe182c0c24efd8d963bee357854a9df30a4c3e34943852a250a775c2951dd53bde2ce8957053226aa779c04b1de50a76131829c9deb174c3104ef3805a0152778cb7d1db22d4a584c4eb178904b6014802b15de04b45844eef845a2e62776c22d16d938de0258e5f0cfe182c0c18011000a38da72fc04b0bae17cc72f489f86ea227a728ce51030d3bae2ce829312893ba65c08233163d3b9e72a85f69dcb18f44d845e78bce065430bc67f0c2d3b8e7718b469db3057c76c4ee384c62df2324c63b0c9139fe73f80829dc300fc0dd8edf82be05fa76ec5e1010517a60e78532816f17a405b4edb96d6098c5c04ed98b3a06dc0d04ed7808605740bf45dd8ba6177276ac09701b13b4e1ca843d084d18ce36586329da313642ca4ecf8ab215341204ecd896a0bda763c1bd1d1d3b160e68b349d0f168c35c86cb0d9138461f880f507cd172e2e586669b83375422d4aeb8db219ce365867284d7395430941198ab2167408c87fb04d6047404f8aeb0fae092c11187c095d73b1406b85590a9a090c76280d71c2109ae2ce87e902321fec149882f166e07341538b350452074c0eb81db16662cc474381a303c206940d48843165e2bac29b8e5d1c6609aa08ccec51b82046459b8ec70fae08bc0eb8b309d8f370408c82a3166d04662ce81470231370676280d70b3a1fa42ac854d051e0a646e046bb8d7a1aea762cec70f82156411180b11d893b2e2f380829d8b03b47624ec9966e38845904ec7842a16743f48ec7162e04a408e8119003e006404f8b0704362c640bf81470ff60a4c2e38b209d8f38842d2854d0aae03d4076859716820eec4228819049a0fe43eb80e710493b1658b8b4b160d3b0e33786890dbd198636586609d7b03141114dc184861f5a31ec2a90b3a18f475e460f8c1e37040f34ec18b3a3b024eac52113a93a1e0278b331c9a055c7438e249d8326c431ec29905262572318c63d0c613af614a894a956f066c30986110d6a1b14303861f1c4a39bc14a8495156707b428c85168dd315d422085b48dc32e641b78ba48dab16740d0801f1c2919ee0a881a0825b1674096451b8b3a00a40158af7161e04b604f812d0235111e0ff829904d109ae0ed80090a36111c135451b8476074c2d285570aca2adc55f8ab3035213ac70a8b4b1562206400c83bf0a1b0d4c03b444783b6002411d827f051e150c2a285a904d218dc321867b084d09ae0ed81d7001208ec13f828f0dc2146c0f185090a1a1ba436386d70c621b5413585b50352111c2dc8aef02522cc2363c6c70b451b8611d827f051e3b0475e81fd04d218c431b86d70c861b1c37085b5087e3b0c4218837070a202c28185a29d8709fc27e85a29d83076c00481d30ab2088c5a58e4d167a0dbc11d81d30ab200240eb82210446010c5a58ebb16622ccc56588430352022c57585b91d7201dc1c284509d7f1b5c36a8e049d7b08ec0e9859d0f82064c0eb8b5515a22ccc0458e15169604640488b0b023e00ac05b8e9f0bd317a436285d0847715542a681db0012075c3d4823b0a12130c26b87aa9d772ccc2758b3c9b5336a45654eb9820e111c5a14eb786e20db47524b4b813e3852576cb4b15da2bc275ac46307d916fe5b98dc916e116e602780830bc616fc30385df0b7218742ce8e6f1c4a08a415382a90a1607b2759c339069a0cf401480689d63055c25181889d5f013c712818709462dc2756c6b50c0d3aae045808715892d2e0d781a91695174e35a85d29d532b6c6e48ad89d3f013c74f4ea786de0dcc752cb611b922d7a751c04d0106394c0704ea187860f2c22a8b6695f3023c0414a178dae18c21a6cdc906722be41a68bb6942b28542858a169cb3184472c81e895db06945764e9f8056015274ecb6109462ed272dce5b00d53a6e70e81e89b272cc459e84a31b922cea356c54b0b46364c3564e999d2a16d274bc5631c0a3a562d18d930da917362e686d50b693a4e5db8e6b179d3a4657c8e6b16051b3636685a29d1f00fc0394e8d80be3a340278e6b16f2167409f8e8f0106387c2f182a90b7e0a9c3038229030d3a3e7358b79084204fc02f804f0b7a020c746c08b1d1703cc56845bd8346017c02785e10bc616f42df85f50c9e181c0c28011002a042c197811f067a019403c8af09d13017402781571cde3a1e0cb8e858c0a3a0e36286109ca339443034e81809e39ba6e2cb6115b639bc0458dc49cff177c36185d89cfb00d40394e7b8b3a14244e740378b4a00d401b81389cf30dbc1b98bb49cef16fc73ac5e3010539ce35a86449ce3013c0288b5e9cdf055c0c24e6d857a0bba735c3e308a939a61b783731ccf2e146e48b829ccb37245dd4623809a188a731cb3b1b922cf2730c04d0116020c2ef85e30b7216fc2e785ef1cbf015400180d89cbb00e402b4e5b8bb6)) (q (ReplayFast.packedGroup 6 0xcec16282b71b92012c25081d103aa072404185e30d6a191455b8b4f00962d7417744a1864e12842df4653834e194c78c836906de3cde6d18bc09e3304f40d3805b0096020c2f186b50bde3c640e88f3716e239ac79e8b1c9e6f0744250c45106160c1c2504f198ca6069c78981c91e32069c09e805b0096020c2f186b50bde3cdc7a5c04b16be39ac58d8f3d88aa025c79e4f378096020c2f186b50bde177c361861d051e15642a6859d08aa0f0c5a78e6b04923c8479b81a10346079c0f485090c793cde2f186b50c0e012c0118151030a3cce24a82f49e43012c77480df163d2d3e2ef86c30c3a173c2ce8b831e3e068c0d0815f1de62d3a78fc1e90a423c766d18bb69e33016c09e804b0106178c35a86070bbe1b0c2e782eb1e322d8474e8185000a015278cc05b1e321144185830716cb2d942318b629e330af402580830bc61ad43228f189e27016c09e804b0106178c35a864516e62d5478e8b711cd63c4c58e4f1d80960af478cc4a31e2f0bbc1e184548ca7069c5a88bc90ca62df40e88b69027a016c7838bbf1cd62cb4789c455012e08cc1e18ea29e0f0c2c1838bd517a23bc6231845097af177c36185cf1de63bc25a8c1d9027a2d445eb8e6b03aa2d5475ccb1d1cef08cc71b4bd7975e2ef61b5823496a32d445d78bb188aa0f0c09e805b1cd607545aa81b116392ebe0ea8b7096a31144185830703aa12865ba846316ed08d60ea8b728363025c1198ea2834f08d415f81a7046a2f645e281b101162e2c0e68b9f03922de427582630b3a1fa224ec4cb0463128c4e741b1834e08d45ec8bc506de06c45cf81d316f213ac11881d716cd08c60d3823517b2074c5bc805b020216740e68b8b0b723ae43f441b1834e08d45ec836f00b6012c09e80830bc21b142fa86110c9e06c40e88b7909d6098c78b819b002204220d8c1a7046a2f641b7805b027a012c04185e10d8a18445b381b116f213ac1318157033506c611a8b67034e2f641b7805b027a012c21181c9171606c428c8521179e0e2c19e8230855713a4356423186de020c2f086c50c9e14242858331002a0b020d8c0830bc61ad430385df0d861874560859d03da3a6c15581a3034205440af82c103062d44250849d046206c43564235834e08d45d88baf177a2f5c042808d03ae3c1a5ebcbb1034e08d45d78bbd113e04fc02d804b0106177c36185d917ae075c5c08f21060e107c7834bd783962eba5e3c1cd17352ef609f805b03962f5c0e585af113e012c04185df0d8617646e48bbf17220c1c79b841f83523c6420f4baf846a069c5d78bc7011602140468f07039a2ef25e3c1a7046a2ec45d78ba506760b146e4889f027e016c78981cd178e39dc5aec4a306022d72789cf131e412f1e5d28b9716be16e45c14bb1976208d45e381d306763c747904f1386022e4a5d2c00917492f1e11a833b058a2f1a5ebc08b011a2ef67a08e33170d2ec60d38235175f372419d82c50b5e2ade5df83011765107e014806a846b10840d3889f027e016c5e4841f16e608d45cc81d7039a2ea455b42358842069c11a441f834e108420f4ba981163cca55bcb610b722e1220fcbc903a616bc5cc42358b5e2f220d5c22b16c1069e20f82bf083e3c7c02d804b178a069c0e781d903b607545c58b67173e2de40458157027a06ac5dd823506562ada11ac04b0582125428b8da50a5a2eba0d5c36b0582125424d85170a5a2f5a0d3c41f178a108c5608f1f00b6012c5e7808d06c6073c0ec81db03aa2e2c5b38b9f16f2055c09e82c1010612542f085e30a2e1b1435a85190c22181c74d819b1c4a06ac0d384ed04692afe0f68dc31c49107e20f81d503b2073c210813f00b62ea46e483391c660d245e38f41157e14b45d88ba706322ef25d8c30d06022ec255fc04b0a2e125473b8abf16bd39de02583711cee3c4a7a0c08b010a2bd2789c04b0c0e0c047378b5c978f108478985be975307540ec81cf00962dcc5c28b6101162afc28a852d178e0c345da8da506322ea255fc1570a2e125422282c0883f076c20f8f21060e2e6a20fc1d9039e107c210813f1e3e016c7a08abf1b920cec1628f4b060e3d361898ba69e972edc7a4c30117552afe0258abf17822e145b0808d06ce055c04182c10bbe17842f184950d861b1435a85170c3a1844303851903d2066c0c184fd034e11cc11a4f4183aa10847a085be9e8f14640f64f43834a08ea78fcf1f1e86076c5cf4f4384c607545bc4f1f9e3e3d0c0ed8f209e873c7c2108105020e016c02583711e8e0ddc0ed8f071e862e627a3c4211e3e16947a3833906760b141b0806103b60c1c7834f4783b62e62799c1cd17093c7e1318f3303aa3c7a7a2c49505813cce1318421020a041c02d804b06e23d041bb81d516e63ccc7a1c339010a00a419e8e7f00d13d061838f3f83aa2dd279ec3c301b53cee5c9831917452ebe5d7831917ad3ce65ec83cb16593cde5828e3317a13cd67958bc89e0f2e7c5cd8af708423c1a799cb7915e22dd42108e3316e53cc65968ba5012e098c0884f2f96422c94796cf0f06692c262d78b089e5716bc5e24f1784c613ac21084231e1e06640cd8331158216ac1468f169e532cac2108b249e4f2efc2d78bba9e4b2cb41b78b249e4716fc1b78b7c9e432e5c5cf8dc908422e6278fc5bf08422de278ec301058a2e4a78dcf1516f9) (ReplayFast.packedGroup 6 0x128c2658a93138a14240e48a9516da07c40c988b4893f26c408185590a9a127c2d681cf09423c746e48e6b04923c947188ea7046614444c744a188a20bac1b98e7917a2368423184a08b5b073c44f8bd906e60dbc7858f26893f04f44d8805b0096127c0e780830bc61ad432285ef0b5a056c7a5849f136204f402d804b039e020c2f186b50c8a17bc2d6815b08aa0f0c21d81b1178516b62288bd10ca62ac224fc1cf176e04f402d804b039e020c081859d093e0bac6e485ad178e098c58489c68b5b04f402d804b01061784362864f0c2217d40818bd70d1a098c0ab8f0f065e04340ca833d00ca047c0d180791609127e08185550a9a16742658f27093e128c4e28263178d127e2f086c50c2217d409e810300b616745ec8ac317ae098c0ab89c7021a04440ca89c50b5a026c04c828d09fa127c35644e782ae271c0868111032a139c27685ad0136026478849b19e0e26c4759805b009611541e183071e093cae362864e936326c4783c36506d20d8c0e7868c936304f4759810300b6012c22a83c3039e020c2f085e30d8a1ad42fa86110c9e17bc18389b115623d2c6e48e6b03623cbc0e48f12936311541e1830716be06c459183d913613ace081805b00960c1c78f8eb3173e2d6c5cb813f1b922e640e78ba501061784362864f1e0e0adc00a8f4505e93c7e1b383631cc93ace18381cf1e4e2edc6e4805b027a012c04185e10d8a193c081831d1e3e3cac759813d00b6040c2f086c50bea3cc407a8bd49e572f1c5eb4f1f80b604f402580830bc61ad430382b7002a0bd424a822b03113c1e19a8b649d670cd47954bc78b5e07245bc4bb796ce16bc5b44b6583922db20d3c13d0206016c00982bd0222098c11a4103834e040c5b2808b011a3a4c0e68bb896cb2d940eb8f0696cb3acc5e381a708763c7c7838b651b46016c5b18b87176e2c9c6e4813b17820dbc2dc81d316e92d9675981a702062d9278fc103174a076c783c1a702063a4c759c1031d6607645d2836903ae3c1a759c377178e069c22a83c3020616747598ba506d23c1c0e6853713a239ac1eb81d31e3e148479b8f3d820e1faa79bc36900b6012c04185e30d6a17bc7a5831d0b722dda78fc05b02022d5c7228b1f012e08bc75149d186ee14dc2aa854d13a22e0a78cc52103313c1e5e381a708aa0f0c081805b00963c165cb8e6b1642025c09d8e538106394c06d4eb383b62f1c0d3845502062e5c1eb831d17392f1e0d38103060e2f1c0eb8e92978f0c1c5e38103034e016c0258eb3174a0dcc0ad86450d6a178c04181071b461534175855509962d8c29b84a302b13ace18381a708a2040c18581db1736118c5ce4e939b462e6a5e3c103034e0c1c5b2cda3178d056e2288b65056e0af419d815a96cb0dcc22a83c308a2012c177830b09462d924e8c5210996066641f850f108505662ce8e7b13a1040e0d38103011602140468bb9175a098c0ac81cb069a368c147843b0ab215342ce8bc11d262c9c5b182490466073c4a584eb17a105660d38103010a0234759808b17722eb413184510396056419c834f03313ace6d18afe82b3073c6d18bc117a213ac0ac4bb99b462e1a5d6cda3174f07245ba449d83922df20acc2eb0aaa15342ce849d16c5040e0ac8103174d2eae1b481d90d192e9e0d3833b058a37245d383131e39040e08181a702b20d9419d82c51b463d22250c30b06022eb2081c1a702b2114419d82c506720cf46e484a1027a016c02580830bbe178c36186b50bb217bc0cc8ba7005e040c7a581cb17060c4c1a681a900d5040e0ac81a706760b146e48451056e11541e184a100b604f402580830bbe1b0c0cc8ba7005e178436285bb0bb2055c0d880171646040c1ec8eb313630c745dc4199860e0c2c1808bad08c62eaa0acc13d034e05640cc89b1176a39ac6d881d917920da479b4db1964a39dc5b049b1834e12840ac819904c60dbc1b1832b1362076471849b188a20a3c2ac854d0b3a3c7473582490c7a05344d8419986d60d9479b4159894204f40d3805b0096020c2f085e30d8a1ad42fa86110c9e17bc0cc8db102b22ed47358f3d164936c60cc805b027a012c04185e30d6a17bc0d3845507862ac40ec8f4b1b6206c45da8e6b16492ac622a83c300962ac472dc09701b536c60d3845108ae11541e184a100b604f402580830bc61ad42f785e10d8a18442ef86c30cba098c21d8f4b02ae066c19481b115622d7428b85191b622f0e6d18b279d262c9a5aec04b1e892ac65df8e6b165906c609e805b03610666250805b027a012c04185e10d8a193c30885f5034e2d740ac845102b70c2c1838bc308c62f020acc263027a016c2118f0f09d60cc40cd8199067a140c008815502b605640d185ab0212047c14680650d5a2ac455a8bd3807e01ea5e6ce9d1e092d765ae81a703b23c1a5aecb5d0942016c09e804b0106178c35a8607179a2d841158e24979b128402d813d0096020c2f186b50c8a178436286110bea064414781a71e1e0c1c22a845103ba0f0c177830d0616125428b8bcd08c614b45e94bcd88ca2f325aec1a7060e11440e78bd10ca7118c1858bd4894304f40d3805b0b3a194c1938dc906720cec19e8023058a12845a781d5034207240d18b5d0d1a2e0c5d38369005e0d3472d8f1e96bb37241b98ab6969f0c9c2df83651b462dd2250c4550786))) (q (q (ReplayFast.packedGroup 6 0x132c081805b0b3a271c088810d138a004404a811f0a1e065458a8ab7034606a402284ed80e62c120adc54d034e155417584cb013208d404d810300b6012c2ce815b16b62db45d284a315260b040a8850909cf06840d18e9a82b702640d3823500b6012c04185e30d6a19142738b6902b62eba273c1030132069c2a6855505d6132c11a805b0096020c2f186b50c0e177c361861d013616744e884e70a323a6c0f681a31dd62aec0d044e78a9a155417584cb0206139c081825f013226ac175805b0096020c2f086c50c9e2adc6d08bc9057a13b24e8c2eb0b3a2df475784a3053227124d5c54d0aaa0bac2658b630a6e2f44273c4a31cb62a520d3c099046a016c0d384e713a226ac5cb8b5b02ae2d7428b8da50a5a3cea4d5c05b0096020c2f086c50c2217d404d810304c604440868011023e06540d181a9034a26ac559c04b0106178c35a86070bbe1b0c30e8e2516ba0a5455949d1813208d402d804b09ce020c2f186b50c0e177c361861d0136040c5b18b9b02ae38945ae82290a2e3bac7a344e789ce1abe0ea8b6c89cf139c04c8235034e026c081805b009615642a680830bbe1b0c30e81d50b7e2d54357851903da090477546af80b6012c04185e10d8a193c081851716ba0e2c00a8e34846b04f474984a0834f069c11a809b0206016c02580830bc21b142fa86110d5e2d6c1318111021a004408f8195034606a40d289ab95de3a3c5a446af8bc61ad430385df0d8618740258e251cde08a424a849b0a2e146429681ed1dd62e8a11ac25f0132040c2ac854d0b3a2e6c1318241056a3bac4d541a78206016c02584e703aa2db409e80830bc20c3418086c516f62dbc2fa864f0a5a36840d3823509db0cbc19e838a89cf026479f409b84be040c04d84e7172213b4733868d83a6393c5b544ed83ae2d5c5c885550a9a0bac25184cb1059139e0ed809b84be040c02d804b170204f404d8b91010617842f186c50d6a17d4308864f0bde139c5c18e6709da07447968b6a89db2e045c8813d0d5e2d5a273c25f170204f402d804b0136020c2f186b50c8a1784362864f01322e1c27381d1176e0c2c15f8ef11711139e5c8815b1ca1026e0ec825f170204f455c810300b6012c2ce8b57010617842f186c50d6a17d430885ef01362e0c73381d509da2dac76d84e71715026e12f8b81027a040c02d81d51db604441858095012e2e2458680f1163d026608185590a9a167404c836506d20d8c78f868d1756076c4e88dc91cd62e645b0809b16a127461b28363176a0cec1628f4c8137092459282630466251204cc37704be040c04c8537013600245dd830704be026404d81d7001227441bb853700b604040258ab5010604fc7228e6b17152ad62f086c50c9e2ad40e98b6a957705447094ab59b922e14081805b09d60ccc1bd8a9881370ddc12f80990a6e0c1c081805b0096167455a809b03a238a409e80830bc61ad42f78abd0a4216bc4e48ab104c62aec22a4abd8132026c0e8805b0096040c183837704be14dc55a8e29027a020c2f086c50c9e18442fa81010b3a2d7a04dcab506ee097c04c8537060e040c55e8ea5027a04ec04d84a09d4b026455a837704be14dc183810300b6012c2ce8ea5174a2d6c71485211786125474d82c10cf7068c33d4ea58132016c02580830bbe1b0c30e8ab506ee097c29b81030b3a3a9429089c91d4f0a4c0f64ea58132040c183837704be14dc55a8abd16d20c741898bd517660b0c1798e3187860f740d88b2c9c532e945cb8b6d0a4237247184baf8b5e2d9a5afc68d16fa3b8c78789c906f60cba55ec5550a9a2efc2658bc2956b0ddc12f80990a6e0c1c081805b00962e045c18b911c5204f40e8808316ae178c35a85ef0d5f3c34276c45507c60f0c790409983b607641838099027a04ec2508b97013739ac5904099860e0ddc276810300b6012c04c8b9716b637240ea8b9916da020c0ab85e116ba1b1428b85f50c9e146474d81a30352069457b8b4d007e01dc039833d023e0ccc0c9810c81330ddc18384ed0a0a097c081805b0096167404185e10d8a17d43088baf0a7613347528263138e04441898011013602640ca81a516be27142398573094a1a2c36586af0a962ad42448abc96bf12c45ae8b5e9d4b097c1bb8baf0a760c1c0ea8b7109620c4c17a82c316dd2ebe02d804b060e020c2f086c50c9e17d4081859d0a2e2ebc13181111392004c008837b16ba0cbc7524baf860e145c0ea8baf09620c7c5bd44ed8a0a097c081805b009616745c08b83157204f46e481d5170a07645b58edb16ae055c4e38b5d010613b428b89c50bc214ec2b986c5099a12942fa868b02221b2c04d80991df5396e2848a92978714845e14e5197023c345c84e31973213ac54c4e298b3a3b6c5c889c70a1227225ebcb8b07962c7a5e1ca990a1e2a525ddc52110612ede5c085af1721097e0e5825e958716bc5584abb8786012c5b883e31cb62c72558c59d17762de45ec8dc904c638a45e242bf8206016c5ec8b79057e2f144d8c2bd0669194e546844114e9128609e813f173d097e0e6825e893f3944041425f8206127c12f81cf0dc21284780425f9362127c12f85ad9d262e7a12fc49f15762d6c081805b0096167409f81cf174a020c2f086c50c22193c2508b971b922e640e48b6d02ae097a250cba516b615542a6859d05d6) (ReplayFast.packedGroup 6 0x27c0ea80910096125475c8e6f00ba055c3058b5d0cfe175c2f98053164a08cc070405386c6368c0294ab5869a1b8455989c503aa012c55a8b55025a2d9c02e8eb71c312ad61a686e1156638844e2859d023a07540108eb9156e0bd455a815700ba012c24a8b5d1cde0db43058b2b0cfe08cc72f4ab79cee2c8a559c003166a2cf459d8b3101162acc22a83e3162e050473b4ab380060754599815700be2cd404580131686398c55946e183b20bac3708e2115620d344e281d50b7636c255ace7716492ac6001854d0aae004c346c4550d1a11424e2c1291e8116ee15e836b00be167408e80911c42012c04185df0bc2178c36186c50d6a173c2dd85ef0c0e26c44e289d196363a8406d49c58b3a047404f80911c42012c0ab801700562c1c1198e249363167408e809f16163a7c5aa46e180062cf40ec834d00062cd43708451061611945a046e180062cc40ea8b3302ae0dac02f808b0096004c18682c1168a125428b852d0b7b0c1c59f405380a62d8c74f8b10869b000c08c859d039e0d3459b8ba5023a00842de84eb0c9f0cec5cc45bd96ca0d360e580030b3a16f41a68dc906762cec010811c869b16f40e780030232012c2ce864f1c420474010809103920d3422a83c3135626c42758b61176a2c940ab82330dc203724d8ce2116e62c740a0867c9357012c5968b7d16d22efc0a0823302ae0cd4370c5f10d3a18247998188869b0724001801302060d3433ec59d023a024471080030232012c02f836f09d62d5458e823301b217c434e85e5010602140948af08207000c009859d023a0244710804b16fa2f6419a805d113e17c434e85e50206020a327c1c9093916f6001864f0b7a11541e1845105d6073c2a685570cfa3884346c46507d919f61758e790006012c5a38b31167a127425182bd1db20bbc597864702a63bfa2dec0030b7a193e19d8021058a38541808b388b7b073c1758003023239e42de81c91e36017458485bf8b3a04740488e210006004c5968f3916d208cc7518103810a040a2dec003168e16b62d78b42893b000c75d441f80ba3a8a1a6c5af1cc90cd60258b2d021a2da215fc141165a2c9412fc4eb1639043611980d8820704a4582409b8796036a029c003010a023457f8129167d004e0a08145165638845a140038206000c045808d0026014c7a08b871c662ea40ed868d0011014e0e68013821a040c001808b010a0234029809b00262bdc5d28e331c9e2e620d3cb5b174a15542a684cb172e128c54940138b3a040c009810d8006022c0468053021a2ee4728410d96ca000c0468bad00a62f1c24e409b8aaa15342ce8b8717362f445d38263138e13ac2878bc1138a37240e584ca80a7073c001808b02062e040d381d91d9d004e13187e28007040c12f80030026043400481d701360dcc0e980531e4504360ed80128133012c55f40138006040c2ce8013057e227c086809904c6271c2888e268133000c15f889f01321b845d28b9f1b920dcc78e42bf83b2000c04c82bf1e0616b215fc10304be099676781a7856a056e7758ef68027000c009889f021a389c1b9836f1b463992086c003113e02645e88bcf06e60dbc78e8dc91781026e7348b908027000c0ea8b6d002616fc193836d16a22de2009c371177a2d3c5bc40038206026c00180130012075c08680538096014c2aa854d0b3a1f8c417850f032613ac284882d1b8a3724265410d8006004c0eb80090136040c02d8101009615542a681d316aa20bc2878509105a132c17585bf1d1a390404185bd1d35004e0ed800381360264081805b009608d400181d10106178436285f50c22193c0ad81a7057e04345d28b971b922e6427583350666004c00a833d0216065c08f81a3035201e457b410d846a016c2ce8263138e04440868011012a025c08f8195034606a40d2834d04ca3cbc2d784eb156239ac5da42bf834e056c04c823500b6012c04d80830bc21b1432785df0d86176408182bf17362e944d88b991c66107c57b42bf834e056c04c823500b6012c04d800303a2020c2f186b50c8a1784362864f0c2217d4081859d04c6271c088810d0026004404a811f032a068c0d481a504ca16bc2878f17057d099658a8b0516a6010c03941a782b6026411a805b0096026c12f800303a2020c2ef86c30c3a040c5be8b6d056a0ab4503850903d9056e0ec8003813208d4081805b0096069c04185df0bc2178c36186c50d6a173c2fa864f0c0e056c1328003172e2d6c5d28dc9173239bc19a8495057636945c94003813208d402d810304c60444001844b80960152132c15b013208d402d804b0106179434e867d0bc21b14327809b020609945cd8b9716b62db46e48b99135636945c982bb065e0c5c19e82f7173a0e241e183d708ae112c5cf49ab81061784362864f0b3a12541608151002a068419781a3067a3a6c28c838a84cb056c04c823500b6012c0d380830bc61ad42f7826516d23d2c5d7426582b6026411a805b0096069c04185df0d86187404d81031356099424a89d10b3a143c2858ea7138d27465df8da517660c5c17b8e3117a926ae0ad81a702062df42df83271e262b0a132c0830bbe1b0c30e859d093e0b0411481511dd606840d181e682b7026411a805b0096069c04185e30d6a181c2f086c50c2217d404d82eb02b626ac1318b5b04ca2e924d5c54d0aaa)) (q (ReplayFast.packedGroup 6 0x1144232843b0b4a16740e1835d04c2098c0d88b8715fe06a443d8875065221c20d8c363057e2bd4580808f03622ba41818e90857f0d8c131859d01120d040d88871035203cc58f426196d62bc45ba8b77010e097e1b18bb106062dc2086c04f027a0434096826302ae05445e7836300b62e2c04780830bc21b142fa8611032a09760d18e7d1c46047c5898231812a0422096c15116f104362d2859d03860d740868263034e04b45c38bcf0352108443a41a7960605462108264825b16741a08871136e06a42108b8a821b15642a6859d15e22de45ba8421068226dc14c824112cd01ae09e805b00062b3c56e8ad115a6013c047836304c6055c04185e10d8a17d43088195034606a40d28ac5159a00fc7118ac700e6025408f810880d313ac7724037839200da031c26104ba16ac35640558b5e2b8201dce7f00d500de2aa854d0b3a00dc0e78ebb027a04ec2508b9916b62db45d28b211cd613ac2658b97034e128c08389ce806f39342ac854d007609240e78ebb00aa018c5cc8b5b174a2c84275822f00062b542ce894b131e04143a7803700ad018e2ac854d04921674131806316c22c945e4804f02ae025c119894b0b5e143c5e2818908aa182c1e1867f0be60382031c5590a9a0924031822b00d1040e2108f2904662d9a031c2630b3a1bb44a2894b0656108412f84eb065a025c5b48bd902ae11541e181b101c217c42f7869d0d6a170430a85f7002e0654084802700c6068c08f84ec80d308b458d4055839e3aec01d8b6d16e62d5458e8b7d06de3c5422a83c30362368c0018ad116ea022471e8af0807701540e78ebb007601a205bc22b16d101a600185550a9a16745678ad515b62b9413184eb138e36a473584cb04622b6202ac0031d15014e0ca801102ae04445b0842116cd000e02981d70b3a015404d8053000601a40e98b3280d301a400180551b922cec1938053023215542a6812d0012132c6c987e70f4e170c71985bc80ab014c0e9859d0206047400c801f00d2014c0018119025a002414d81290b8608ec576817f042a015427581a915f501562ce811d012238ec08f8b4b00aa01f458589b1005602da02ac05500a6075c029810d02a207344e241518116014c0018ec4821b04340298003023204b42888008825b076c029410d80a6074c086805d00be2dca086c003023201a4029810303a6076c14d80090096020c2ef86c30b9e26c427585b916c1040e02981d303b61272034c1cd00a7000c2ce8053166e0474010864f0006014c08c806916b607445b684eb03b22e92034c05f0006014c7648b370b3a047404f8b0f1c76047c1a689c50a363a7c2e886c50bb6040c0a18b9f1d2604a457b834100d1040e1a6805300063b2459b859d023a027c58789c51d3e173c36185ed0bbe017c048804b0106036c1b683c308aa2e7a029c05500a5026e08e8021067501566e48003067600841628e1516720c0459d405380060464029805503a2127471082bf00a601540e8849d0b3a04740488021069a2714710809b0096040c5da8b2516e6017408680831756227c5e08da31789043602585e30d6a17bc096410380a601540e8849d0b3a047404f809100420d344e28e210136012c02f8103021a020a081c0030232074412f804b0bc61ad42f7810309d62dc4096c0db07860bca081c5df0d86173c0258e4280ab026c029834d0006040c71d8055002605242284055869a014c04d8103138a38846d88053069a026c0818e210ab21534124815100aa04361b6836f1b7d015636a805f0b3a047404889c51c42012c04185df0bc61b0c35a85cf0bde0cd408684e7025a0152273c05f0096020c2f186b50c0e177c361861d0bb2068c001811903d2387c2838eeb0582061c194800502a608cc0358b1903762ba2086c04b163e04345ab41518b3a047404880211c4219f44d5410380062d1c24e8b35167a2cec598805f06de040c0a080131cd62c5a081c08b00060464025859d0106178c35a860702062c5c119849f0306141c0a884e68207000c73585ac8137014c1a680030232040c0e8849d1c42271415f849d01363884175854d0aae1a3204dc49d0b3a04740488e2105d639e40018119009616ec02f80830bc61ad42f7825f013613ac79c80da8137012c04d8b7884bf097c59645bb80962dcc5928bc500ba0f2c729429b970a2dac2758b9082070bac029834d05363884558834d00a60a6c2a68e2105d6155c3468053069a0a6c71089c50b3a047404882eb1cf2012c37080830bc61ad42f789d100a60d3414d8e210dc2167408e8091138a0bac73c81030b761b540d185be8dc3155c2a682eb07e21554265805f17922c945e28e9d07961bd22dfc2eb0a9a1554265804b0b7e387c74d84a31cf60a4424f45bb970a3ba458f8bd700be3a8a081c29b138a0bac73c804b0b763c6c081805d17990a6e175854d0aaa132c73c8003168e2cf459884a30dc2004c6d1853705360562370c4a300be000c59a808b009608ac24f405383b21b841a68003156638840298141028a004c558845507ae368c594831d164d014e1a686e1156638844e2859d023a027c0ea809100962ad422a83c3156e2d5458d8b6100ba036c2f685f10d861a742e785e500a6020a55bc34d0dc22acc71089c50b3a04740108abb05ea2ada55dcab508aa0f0c1a686e1156638844e2859d023a) (ReplayFast.packedGroup 6 0xea62b283a8874f15941d3419b80ba066a1d2c5650749185635e86b08c231af433645ab8d9616aa307c6cb0cad182e36586188bf71b2c2fd46078d6a18aa2f5c6b50bd5180e3618f088c03190c32045ff8c8618da2fac6430c4d17c634486868bdf1a2433c45ed8d1219ba2f3c6890ccd1796344865a8bc71a242ff45e18d521a6a2efc6a90d1d176e35486588bb31aa432645d18dae1a522e0c63b0d4116fe33f869e8b7b19fc31745bb8d3a18b22dcc6c50c01168e36985a28b5b1b442d145ab8d92168a2c9c6cf0b45152e359854a802f170400b451b809e3892276c097009a3922205c57f081509d62ce827484ef167413b42738b3a09ca273c32700a512860018ea8893b15f42c9444585960bca211c00315c90e0e0018ae0869b000c56f433580062b72196c00315b50afe0018ad8853b000c56b429b80062b4a132c00315a109860018ace84bf000c566425d80062b22118c003158907960018aca8357000c56a41a780062b8a0cac60f032d056e09a85a6825b119c227412980420bd208cc443088a3a8a086c46d0719040e0458e3681b304ec05bc22f1c6d01ae115822d193d01a622088ac80a70734009c0030ab215342ce80130202388402982b5048604640348adb17322e145928eef055a24fc03581d116e6064c06c8e3d038501ae2ac854d002638841218053056a01a45928b8517320ab40358b6080d301a40098003016e2b5206cc59d10be0a4c42e40698026014c03480b78b3a0474041c01900ad01ae11787c880d3017c71d8127023e04a4710800315a62b247558ac5158e01340a0803100d2019c2ed86c50bc20cb40418add06da368c57040698006068c0d486d515a1014e0e480130b3a047400c81010232015c0018adb15a213ac0e78ae48027004c0298b3500062b2c59b85590a9a0ad407982ad162e090c11687c880c7086c3e2405590a222ec12888848027015400981cb170207445b68b9903b22e942758063169a07040d287a880c7000c72e8ad480ab018c1318053002607442ac854d0b3a015403580f3048607640d380d900d202dc59240d98b3a2cb4156822d127d02de777810280d7014c15a405580a6004c0e881d900062b4c56d8ae500aa368c29b812c80c7000c00981d115a2014c5b585590a9a0ad415680f3163a090c77687c880a7072c009403781c602ba009c5590a9a00dc0298b37167a2cd40098da300c62d1c29b8241056a056a031cb351b462cfc0018acb1662013c02f8b3700c60cb40a080f3162d004e0298b3d00be00dc59b8b43002616bc5a340139686000c5658b3516622cdc2ac854d0aae004c15a824104ca0ab41158443087e25544ac846d01e60faa009cb43166e004c598804f166a2cfc03580638bc61ad43038b31009e2cdc1158e2503aa2cca029c0370006016c0298ad517322d6c5c0804f00c602dc6d18e930a6e043406c832c821b2e945ad85550a9a04ec5908e6b09962e5c5e184a3020e056205bc00315aa2d6c2ac854d173e10841208e5d01ee2d341108b0f043606ac46c406396b62e04027800315aa016c086806302760652031c45108ae3a4c047836300062b5419685df0bc61b0c35a865d0c8a018c74d83830292068c1a080b6821b2e045ad84a1173e0ad408686af0ab21534120842106da2d6c0018ad500b6055c0f280fd173a165c118852d1746163c0d5899284632644504824f153907965ad804f00062b5428c8517092a0b040f28957035708bc0cac0f3164104365cf84a100062b54027805b173601ac06cc5e30d6a17bc0798b21012e08bc06c40b79cfa2bda031c3630a32148c28b8ba3092a12c422a8b97078639b2029c05b006e000c09e8053021a368c0318adb16c22e145e48bc1009e0da404780830bc61ad42f780f3164a06ac76a406380a600dc0868da30a6e15642a682b5016e018c120815b855a056c2ce89b30532257a0adc5091d81018e15a8da30a6e15642a6859d16ae2ae4120822b00c618f4149815a80d316741318068816f04f402d859d17222da45e8804f06c6023c04185e10bc61b1435a85f50c22181c0ca80b7055a180c33d8182832b000c572813d00b62df47718157032a068c0d48b051cfa388c08f82311629054621186ac825b000c2ce8ad115ba098c27589d4821b014c79a825d00a600dc2ac854d025a04340a88b6715820904156822b00c50156001805484bb00dc15a415b8a122532031c15b084616740318ec0834f167414d8edb1dc9018e27484e300c624fa096c15117b1014e0ea80370ab215342ce8053170a2dcc1318241056a06ac081c2ad127d01ae04783670105014e01b806b1b4604b412f81a704c2099412f82631b4604f421080530d8a18e41568da3027a0a74079810280a7016c2fa861104ba014a130cda3006e000c6d48264834f098c01b813d00b616740e181a70352021c43a86eb10f610841958b670106055c2f3425f9b460432096cda3025906c62f28082821b05445c5406b806e04f402d859d00d604345b18b5516ae0d8c04782630362114412f82bf03460ad415686ef1c3d097e5ab8b5516c616942ce81c306ba2bbc1a081a910e106c60a88b66821b00dc035810d08a211940d8825f04c20afa196c36315f10afe0a48e7c84c3055c131804f00b6068c0ca86130d6a08ac3038e2484bf2dac5ba8b77011e097a0d8c4550786)))) (q (q (q (ReplayFast.packedGroup 6 0x5bc2dc86049a1f01040394d0b850607ec3564ce58946061266fc433077d32ae1c983a499431984341845e95a70e4c5694c9f82a60b02594cb2908bd3276231844e98e305fc2484c6d8b0e092205cc031024202e22f5c5eb0bed31962458c398ab60efa5ecc47909152f5e0c98d7897ab142c14a8b3697a30c2418a8c28979f2f3c69f83211a812f3e18b83191aad2f36180830d0616352a5e4c30b060e0c346ae4bc782ae0b025a2c58716892f1661c82fd18612f0e7a1826489cf139c1964bc197820c7418f8d569783353c1908d50977f11e42464bbd8ab6153c1f644c989be11e424844c58992153c2624acd872e10cc5664bbb8ad616c25dcc07106c12c9e09d8b26976f37b41d54bb58afe16525d9c39107492ec60c48e3901c12ebe2da863d8c7a1b7a5d6c5810b292eae0bc8ba995b608825d3c479098d2e96335868097470b1419b410b812a04840854b9f855a07b25cdc42102212e6609d809701c12e5e02681431d952e4e0a080e083c7017c275815705820614744860d03c6170428946778bc219da5c8c56d0b212e2e1cb8b898b0e158258cc4f9087e2c642a3854309de38ac2d84b19887e13e458c863a970f15ac2c84b85851a140c0328b838b26176c1a34b81840e030c112463b887e109230cc63b0c312df6020807a96f70ad40ef852696f305e40e24b778832165a5bac4730d592dce2b28b6983fe2da25b8c37b0a492dbe658822f19c92db6632822f18d92dae594845a881f103c56b4b69853219e25b3c54b0bce0e925b2c43706b92d8e2ae822096c310b42048abe96bf0ca42124b5d87260e9a5adc5f50cd1117636f85f108b92d5e2c985c90a4918d62f0863496ab1a9c2c94b539d2a16ca33cc27f0cf12d4621f84268b97172c1d34b4f8b92164a4e2c9c50d992d3656c83a49697010403b4b498a82151c1e64b4581ce0e5c1dc8da507d92d0e27e850f0b561b6459b467989fa064c33c416782ca059c2b04b4180ba3b2a59fc46508a50af61b782bd09460bba593c097164d2ce60a28e74966f15cc2d94b358a620e2a597cebf0d6d2cb62938b2b8b921afa2eecaeb084d0cbe210832e80cf17740334b298be216b2593c04d1ca52c960238024964711fc590c5850ac12c7e0aa81a5032d2c7629081ec963713c4147819104e52c662f786df0cee178428484ef162f15042d84b15853e08241394b138db211cc77e4b119b0e16c2587c37f1bb52c3620d859a96170df46ed49a78a9a169a3abc757050e269a584c22d19412c1e1c883f5074d2be61c88af8960b0e441fa84411bf60e9a581c3f5160311043748aff88b62bee2f886de95f30fd437483a70cc61b6a57bc55304452bd621685a695e310b41dc49ab8b0226aa577c09f02292bb628485b295d3122c16b83a495cb0b2c17a4ae38b2617242954ae180820d3c16282e895bf16642a7848c95bb13742cd4adb8aba124256cc5e70b592b5e2bf859695ab10fc22d4ad38cc20e92279c4f909e52b460bc8224959f05e41134acd85c20efa565c20115752b262c38242958f0e5c1de4ac5891a15542d34ac38b26178427a4ac18ab612342458047058e0ba255fc39707752af617084909577161c0738242957316742d344f38a1213ca55bc5e30b592ad6330844115671a0c22c4ab18b0e039c20683ea93ab11f401249d1887e10a24e7c393138f19d44e2c663074d26de0bc8db88d9f11f436749b18ba21b1a4d5c4dd0b29252e7438590928b080c139489f83ea14da36ac1fd04d901ae36a806b045e337a43ac2d709151f9e1c9842a8c8f013c3238e731c5e39d400681848e9f00640bf46f5808201d2377c33906760b146d646ed8dde04ec37646ef8dde326c0a18cc28ddf050409e814519391bb609f813d19611bae0468085011631c2370c6e11a1e0c5c68346e186020c2c68546d7806a01d236ac06b19551b4e1168e568da302ac10181148d9f11ec01246cb813e049c08a464d834a055432644b7896e12ec2b046c9886a169a362c2cf059a1582361c1330b4d1af616482e88d6b0e5c1dc426b84d6066a359c54f0b291ac610082208d5f10c42d3451b8456146a354c0850052112a350cdab07111a7e233814e826f04dc2d3469d8866169a0b6c5b902d91a6e131813d0211027604e80ea8d2b011c174468f8056112a33cc67904cd1a3616182f28d1308f411b85608d0f126428f85128c9f193c28d467f845e13b233ec433077519ee1f182f28cf3285c363466f85860f5c179466d85860ba2333c3cb01c1197616182f88cb70f8c17c46598786125417c465782b601ca300c6010b45193e30485bb04a5193672c81968c8b386c276419580ba06940aa819485930b2416385608ba7174c225435586aa169a321ce950b6119062d6863d8be211622ebce2f0bae112a31dc5e50b5918e61c982d90749091e6d5838c847f08fc2a982468233051408c403b80b200ea160c04f0581127e027849e8c6f01146d7462f80a23ac2316c4cd1b8d18ae2ce8dcc8c4f35bc6b54003800636a230ec31d1b79042602d81088307013c0c1419780ba065a085c05b0215044602d811080cf0164033433180be0cc2177c05105dd06260278188830b013c0c24187809e061a070c04d01c1036e02680da81bb013406e40df809a037a197c05f065d0cce02f83328c330df46ba421d8ace08721d5c5650755) (ReplayFast.packedGroup 6 0x3e161bc8b84948f3e14523850311952c4636385730a1611045884f8589fe140444c4f83887e39fa7c0c3cd0c2219d27bfc1011e193d367a68a069efb10fc74c4f7b85060a24445472985121ca25c5c59d17153de614488889eef0a244434f75839614d27b9c43515713dc6144872c9edf10fc7a74f6d887e2cc27b5c2830512223a7b4c58509021582782cf0514253d9e221843f15013b967728a0a9ec7156c2a88f6291f323e4142885491ef214c14288f69ecb0de422c4b8b84122e2a7b1c18b0995252e2b1894a9ec30a3c13b4f5f88f2135c2454f5d8b061582091c5fb02453d6e14a8b429eb3167410485810ac13d56488884f1226245427e8f549eaf07cc15a4f55887e38aa7a9c4fb1c55375e6eb8b869c573c547158f4e9e9b092c4c74f2388623c8a7a5c3931e870e4453c4f23822e09e2788cf110e2e0a143994efd85060a2c144871c8d3316c4791845889ef0e4c2b284730a1e15cc78a84f70d321b6430a8f4b0b6524c633885d1126113de23983930aca19cc34b8efd0fce3d0c27b40558aca085c02a828909fa164c12885e11e993d4636f8f4f8a1e15cc2d84f4d9e2a2812759c39316993a4e16c8b4c9c6f09344334d95849a219210bc3930ad61594733843f1d2636542f782170dbe38dc2a54d958aca399c7598d949e970a3c0fc82729e930e1419c4f4383223d0a7a3c10104ed3d162bf85609e5b10bc7964f43820207e413c49319e2a24a473389309e83082458a829f0b0207441204f3f888216c2721c4730a1e390a4eac493091a0b944ea4f3b849a25da2f4c5e90a753ce60e7853a9ccb17c42f685e70aea0e442208e649e6f15743154f358b0a0912798c57f0b312d362b28b4c9b8b2c5414f8dc49e5f161c07383ea9e5b0e142374f29880a2f3a793c3850a6537160e88dc49e4b143c4984f2386ee14142994f219122229427d8f1a9e3f09344b14863849a218a78ec5530b293c6e2c985e11e2914e626b84c5039614e278bc24d10c131c6011801d18e13c56239850f09dd3c4e27e84fb10993c46146828710953c3e141828911053c36104829f04e93c2e03285ad0bca0d12638c2d3058a31c2784c2e909213ba601f80749d6f371c48d8ee913ed371e75b8dc69e0f09443f84f058496266a781c25110753c0628788f89dff092c4b84ca199420eaa77dc2510ff53bde23c84d709193bc614f82b49ddf01840e34e7b851e0ad226dc4db1cf52b6656c83aa96530de45944eed8b3a08245914eeb88822daa774c24b12fd3b9612589929dc70a544ba4edb83b614da76cc42f15713b5607683e89d9310cc55c4ec5849a1f62760c24d0fad3aee22184249bab15d42218e988ed7116c6ea85908e7b1dac39e4e4d880e0ffc53e49b384fa26ca50dce4d14353ae6141827d13693ade128824d12a5255e12689569d4b0e740124e138aee0a542d94dc791e2093c46a4ac39d4a23da46cc24f11b119de21b8ab88a7f15346c6453d88e615cc709442b958614f429f84f50cee10aa561c6c7158619c46e34e7d922239f448b4eb38726100c73382190ce93ac639d828711f12e462678b909d5f0c4422c4eab89aa1642754c0a5022d377e2398dde9d4f09444f84ea5849e236a750c5f108bd3a7e14582830edd3a763a0828711fd08663318219074d3a4e73383930806271a748c4d908f239ea5ecc4d917b13a361bf8b289d171acc2454e8986fe1492743c4d91bc539fe2b9850b0b6139f648c8b19122539e673c8a6e9cf715f4260476d85160a0c3b64e798a1629a2739c7fd04961f62737c5090a1e2a82736c5090a1e29aa735c43f08822932734c5090a1e24e26b1c43f06fe358a733c3930c7539961d283cd05f61162731c40107ee247a72fc025042218b61cf85608c3b18b430e4e578726395c3f34e5b9b0e1ba272cc63b1caf37841d24e53888629ea728c50f1b11393e2a982749c9b09444224e498ce21a02722c1c905691b5613e86d48c0318041584e139c2613da721c2ed094913de239850f09ed3906220845a9c6f13842d84e35816a2c1a718c5e70d822e1a714c5091b11265e12589969c4f1cfc14388fc9c4b0b94710c17b0921384e30a86989c0f158c2b2891a9bf7142c59b4dcd954a0944507475984fa0a2c3ac4cfb87e616625e7c5ab0d722e1a4d8c73f050223aa279c4f309f226c23b5c28b05061daa5a3cb4711c60a04399473d8e7a0a1c47d45fd824617f41d54bcd83aa14d25dcc1f505692e6e13e828b05061d525a3c28704f61cc258ec08f16392ce60278b38968b10345a240998116026205cc2811c0d025604a80b8967b2f345e74b198a122c6259dc13f17351b4e0a086d2966710dc5dc4b31852a37d2373c05b00be2cf46e48b3b00ba2ccc0e88b3103aa2d1c2aa854d0dcd33e667d8cf9060230426e3c54708551b9e25184cb0dcd371610482409b7f17943554dbd82ba063a6d4c22f1b51024e1178093005636f472b807d0baf175c0c34dbd8be638bc0c34db18abe09126d7c20304e936a60a981829b27055c0c44d75808603523abc75704f60a043b14d6b914e14045374bc985160a3442d4bc1885a0eea316cbc10c5918765e08c3f0c3a310a5e0cbc917812be605a8af880cf00a403343df87be11526abce3901bd3506240802497b715ac5ed85b08b7312c417a40858456127a033c08500ce112a0b7c1530306)) (q (ReplayFast.packedGroup 6 0x159c7c885ad0bde298c5468a0f0726109c4cb8a0f117e159c7bb8f910d9a198c5468a3b088629f44318aa303c216ac352859d041236445518a8d088629f4282850b153e13645088e9107aa36ca431c57f09ba1be62cc83f30c711bde5018e13131513a62748d0a8d5b14242bb85b08b6f16ac36c85b68bcb0b646e944cf899e2cac5c845db910a085c502453d9126085c51844f788f2123a23bc39309ee064429e42179686143c2398b1a802f005c33b8f730f7a246c10b87bb10ae1ed4138c39305b20de40188cab065219847e68ab2842f005c33b8f7312363dcc4888901122e0ca473e82711eaa3bdc1078f5f00ab011c0bf401780aa19dc00b415187260ca4200803185b20de41d283430bb6199200bcf73042e005c018828902a222ec466889d04330e4c194840105b239620a8c2891b2a05441c98403087e08643428f6482a30a2478b40318ace00c47d28151146e11d62008b2882a3159c3638d870b5a17bc5a8815108020d1616c8eb282a3159c524897109ea15dc21f81fb02a2042627485b0806300c412680b38166140c27d8868816725b427e8860806309343e885670b5a17c42018eb3179e10fc75740179ee6085c08f8f91002e0a2471b88c2802f159c12d85ad0bca179c2f78863133628fc37c86f71fca2a445528a6f03f60b642bb8d990d5a0ca41a28fe3027e11dc23a8031016604242fc801690c73f7c2b385ad0bce09344b486391315085e10b886312ea093452f4863885224bc1448863115524be2b3892f14e23f0c512492f8ace3c7c1268fc312f510a6214850309f6229a214ca2309fa224210bcf3b14cd01567b980551236082433b82710852381c10b892f028e3f22497ce07042e24bc33a8b5102023c347e28fcb0652399a497ce07042e198c655814705b23f2a10bc857041216742d685ab0bde1ae47048217125d38267fb8b50842f240c16c8e09169a085c49448579e263ef442b4429920a249c4998f9106520b647598e571efe23da138cf731202244448b8913065210fc1bc8ff70851015633b805504e131b61bc840108b129be51f8fe51522362c5524271828e3dcc7948fa50ace08247b58ff914de074431585ad0bde179c104810104e22d4451b82d91ba629e40738c6c94df3e942b385ad0bde08242ce827904e604041478b51146e29bc16c840114220e3c5a64ff99f4a159c2d685ef1ee628fc7f28a91154a362c7fbc1010c553ca67d2856714be299c53888ab144a0a247e14055828e01526f0c3931b152c86284852495a7006c01182e8842f0e3c50840558ace082433b8f730b3a015416b8b21042e094456984cd0b1e2b043158a1102023ca47fb8f9b195637845a84ff78b563acc35c8e0914093ca67c88eb314052b4e7948403170e2f3c35c8ad31f353ca67c88f289fe7150c5a64b218ace19dc7b98f0f04a227bc4f989ed1106276c19484fd09e9284623c8b2080ab082433b8ff3042e09447fb889b14223fe4266848b08f23bec02a87f49ff33fdc1288217113628442018567179d3fde1288f5f1df61fd43fb805580aa1fba10bc28905063ddc7bd8881110a0ca410b4f9b9f363fd627d84fd11252d461c98b509f233e4427d84fd11293e4651d8503117d373626988169423159c6e68a1113c23e445014fb988fa11ec7dc4055865201527f9cf731e0d3fc679b848b091a0b746e78fb89fdf0b742484d6b9ed623fc142885a915335ac27c84fd11513fb63d7824f0f653fae21b801d00de0b947da4a9b841e09ca54bc401133529be2b38a9b11762a5c1448b4294d329a45374fdf849a100c7ef4fe9849a1f4a7f3c40713dd3f96548839314cd3f8e1d48a6692373f8449b840112353f86203840512253f7e20289769fbb3f647edc7db04961ffa7ecc251049a1f227e9c39116993f467e98401080e3f427ebcfb704e5067e0cf81689fa73f5c2028fd29faf293c1ff8a669fab0bcc2624fd387ee2a027e8c3fb14a93f3e21a80c708320eec2a88b769f9b10fc4954fcb909a0a144774fc990a20a1447a442988b239242144fc7888210fc48e4fc590ae0a1447d4fc3865213d27e0c7b3050a1e527dfc4d50f853ef628189089f773edc13a4fb99f6e0094089862a9f6f083c10880249af70dfc6bd4fb586760d7a7bbc2831eed3ece4c589690d8e19c46c54fa98a1215dc7d44fb185c22e8a7d7c50917753eb62ce820f08fa15827d5c3291631291e20c859a9137291c27d84fd09f2226a7d4c63d0b612cde239850f16362cda7d3cfa7153213f445c4fa789f2140445b4f879f0e13f427c88ce9f4b3e9427d84fd11393e96466850314913e8e26c8db29e8f06447a34fa189fa13e44354f9f9d2a2eea7cec50b1bb53e6e45b850314653e66445850313c927e622089f89f2f092c4c54d9186f614a22a0c509065236442a084ef03220a3c2a382770202362a7cac9e11c2625a27c9cf3709153e4619484f30b261b1c0c885e11b0e09cc1478540899f142c26785249f1f361c7a74f619e0a093412889589ea7062c4e8c2f3098d18ee21f8b1911363d4c46344f58d8e19c42c985e1087e274431d81010a8e150c27a8e9903223d827c6c16302fd3aee1ca8eba97b30b845ec45418a1213bc2a085b29f17101c26a8bce9ac7281c50a8d629f1307842944a759bee29d2169c2d309153e1e5578501119929a652d8f8314d1) (ReplayFast.packedGroup 6 0x11c608085a881672eb42b380b308e20a24448886108ea224a059c5671f3610a405984fd08eb2d441c9857703f6377c44b44718ace1b1c2e884711e3a14f2238c5670bdd09d62b38a33144625b45a88393080207ec2bb86750c2a198c2388ae8842f005c10b81b309ba19dc26c8f411ee609d4144879d1136133423a847702a21e8a23bc8a1065218ea23ac379116e232c43488c5087e15dc7ce42759ee619dc26e84d9099a226c2b385ab0d4a1b6413a847508ee0df459044778ace136c200847689b73f0c52e447786f2159c2d5868308b211dc16c8eb3106111de21f8a5c88eb159c2d586d908ea29a213ac80b09de28d47b78a42842f06cc00b8f73042e168414482831e1e3dec442843f0cee22041948e67163238ac33a888d1112198c24e8f5f07e60b5c655421784ea136c454847704ea06cc2798567042e226c2d586d90d4a13d437c83870bb51be654a898d140a142470945db8a2e143c2ed8a0913be0df42688d648bb7384c4328895132113d627a843f06523d3c4f18b3112d5085e7b98209125e040444d86c70ba216ac3528517070e1be429e85db06f2085c54a88b50a123e2210bc50f042e359426888b88df3226c2f7c5ad0bde16ac36c854789ea10fc5a883291e9e2882279c8a908ee09d40d988bb1ee63fac2a381010df222f445f82dd0ace22cc7db85670d8e17442d685ef0bb613cc1258217131922fe2b385ab0b5a1b642f7843f16a23d3c73689791c2627c245dc8a908ee09d40d980171ee6082431581010df222ea45ecfeb1f72122a45dc2090c5604047f585671ee622ec36385d1117a3ee42c0848b1eb20b5c1c78cfb169922f6450821714b122ee21f85ad0bde3ee4213838f1eb122a613a80171bc6167400b85a7086e11dc13a81b31ee626ac45485671f3610a405984fb09fa10fc1c981fb0aee220444b8b13166122a62b385ab0b5a1b1c43186d90bde174408085671152159c45d824b1e3a176a45dc865131a3c7410b48b3914229644f68ee3168522a627a8b51087e0ca44ed8b3112c511de13a81b3002e136c23b44e98ace10fc2cc83f316d5136e6f1801688ef136c2b388bb1152226c2d586d908ee13a41258a0689d310fc27448a99ee6151c08088b311523e9c21f8b5115d613a245dc4db1ee6159c45d889b125e040445948bb841218ac0808feb0b023dcc45988a91f4e2d4433a8fb90cc6122c16b8cfb195522ce2d585ad0d4a1b642f78a6916a22a645498a07116e22562688d7a89b73dcc2ce85a7086e26ac26d8f99049602ca26dc8630202159c2d685ef0b561b6426d8b511e99136e52d89f31eda25ea13ac1b3002e133426e84d904ea168414482831ef62234444850906fe15cc6ed843f110909d600b84dd0cee09d426681b309b6159c44d85ab0d4a39cc277c5091d11136e7b9867704ea005c26c84dd099a06cc2b3820909b6040449744db913616b42f784db09de13ca26dc4db1e42224419488a08df322a47d384f909fa2d4421f88c70d5b17bc7a844f396a21e8a277c6c70ba216b42f7821716a220b226dc6c70ba216ac35282171cda29ac4f881e10a4d09d600b84dd0cee0e1c44d84d9099a06cc2b38f730b561b645348275020224bc36c84db0a2e13a423b843b087e0a546b18a9889d313a42bb8b31142a16c2274c9a11cfe267226dc6d909b622dc4458f6d10d1136e36c86a508ee15dc6fa85b3087e28546bd8a9888ef263c4d08f83133909d62d685ef16a220ba0d9c01709b606cc43186771f223d047b986f904ea13a414488951146219c0fd88b30ace0ca423b8de3117913a600b84db036619dc43186f904ea3e447a085670b5616b436386d90bde1744277850909d215042b385ab0db2262c2bb85b30b2a0a3c72744e99ee6005c26d81b30cee218c37c827509de14242b38f910b561b647a08a1f12d215dc35685b3051e09dc517819109d2108427944ef8ace005c33b8f910d8e174426d88630df209d46f184ee84eb3e442b388bf15460a242d586d90b2a154c2be8275153e0a3c6fd46f98df20a243d246f9802e136426684db10c619dc7c885670b561b1c35285d1106e39bc27785250def0dec40344ef9f2222ea0d9c6771f223ddc26d8567002e06cc43184ef0b561b342d686c70db2198c2f785d11f22218c7b988cd0df214244978f950a821bda497c2090c551be67c88863151e28f445d857d0df1233650f8a650a82295a277cf91002e133426c85ab0b5a1b1c35286d90bde174473788bb0a4e13bc44a8541116522ee5478a3d15420ca478a486389ba16a678e862a836719dc7c88f7709b6159c45f8a3b141e1b3433185a91546078443188bf141e2a8c0f08a3b1eee3cdc2b388bb032206cc0b5848c9177283c13c8209132d218e26687e786f62b8a2d4cf7314c628ec00b84dd151a3e4c43182d71ba629f22a3cf9305ca3fc2277c1e10fed136e0a384da89d3159c2d685ef0726362c21384431bee28a226dc1010ace005c7b98f770cee3e442d585ad0d8e1a9436c85ef0ba222ec26d84e9135613bc4598a03151e28bc0f085091b2113be2c082090ace0e4c6c58895042e3b4451c44e99eee13a47cb8a0289d3159c2d685ef0b561b641c987e71b16109c7d989e11f2a16a427444db94ae287c6c583290a82151c1ca8f1514ca13bc5278a610a0a11e426d8f5f1dee0bc434a48bb9eee))) (q (q (ReplayFast.packedGroup 6 0x2bac128891b15412c2e17f8c36916b22d47a141bd916a3d0c52f413580e20d3c7af847b092205e409a81bd0d5e155c2a6890506720b5400981d7048a039c17b41bd88f60d3c248817909163d7c4f684cd00e2288209ac47b069e12440de8071067204d247dcb8717b61adc47d8d871df63d3c3fc4aa184a22a84570c7c10a1e1efa510c91d1442054209ac5590d5e01c409a8a1a94c324740a88aeb14c228820a8c91d123e2a143fa87ef131e0542510caeb15422e1c1288a210d6e2b841498ebe95d720744638ae9906608644074ae19f9a10fc2878928826b04d45324ab5903a100441d4ab390760de4407498f931e1fda551c5150a6903066ce8a69018128ce2c2820d0ac1258e4b18a32954327cc51082931b1127364e6844113852a7e2b28a7495330b0c5344a9794b63be43e44a9383fa19e2546cb870d72198454283a5072228ee51d87f2950b3c1c3db49f79a0a33440d28cf6938327dc14989c094eb0a4c5a14a6184a2246a060c0c10445284e53a87ac869f38f4509804114c201dc1a784e71b3529f62c3862c94f31e54128879a94eb134c3d34a6f96c61232535c48d0aba11ec23e822501820092530ca61058a0cea534c205040e009251cc2df147129865098a61086e29942868536841b082c1064a6594a6169a530ca1316951436020850c82df230c20088aa805b00b40b74a139426295e7d88ae09427284c0de848900e2295c502420d841a009252dc29505321f7252bc6af0a6a294e0ed8012949f340469b8263198d284e0388ba3142528ee12887b89473034450f4a33936a0a644b04a2986f2117a511c44114f125ee735897a9427284c0e08e3d09ce056a510c2510f61287e5c08225040a0092509c1b9008201c450981d300261abc50dc3890a6d28564ae850f12b523ee78088fa93a7275c28789d2923b24743de4a1383aa0704297848d0aaa11ec36482e8941f0e542218e0094171f4421f87d2940f246c1288996940b0e2429d491f923e284a4fcc4d30ff127ce12889f189a61efa4f6c9971236094448d881d080224724f0c0c5044d26762af824092870a4c4a1497f952e25fa4cbc95713ee10045094957880a3f9a48fc957123d263e21f87f492f7293c2218a5692db110421f881e92c70a54149894e92af282c21f8a12814302840518560917315ac45c493b841a090249bc25109aa1ff249ac0f9027124ce40e83f7105124c621b835e925f3f1c3de492b8b4e04d40e1491f93d2282c0a889f6923b3c0c3fb491786f6245a484c3791211245e27f8ae29223110c6ed490592062412484c2d90802351a482cfdb0f89240e7ec8fec920313fc58548f78dde36d247ac3ff13d523662c184c2919b32d45fa83071965232e2b98a84918f286c49d48c58aa6165a45fc585098522f62848b2d170d22ee2ba85490b6122e62ba8577131122de20d8596916b0e4c1ca8a54916710d41dd48ad8b061584454c47f1a81229e7b48024914b0ffc48f48a185b60efa2a4cec3079d109e2a484269133035c11f4897811e387a44ac7f5049e1f42449c7f1049e1f32448c1db03ae131237cc6f913d122262c38e0a90d30e7423f8f5c90cb3c1449b486390c6094446c486392ae23d237cceff12191ab604785211d351a8e33586b68bbb15d41ca84430bba16d234cc3291d7519d67bb88f68c772bfc2da406980d20a247e34615962e13c22f7c543084d176e16b835e8b530a3c7a34547887e110453b4069887e01a22a0c0c708320eea29ec43f13f10d0e194834289eb1b1417c44f388a20faa277c2d91a8e35141a08c7e89d3092c3fb405580aa122a26dc57b079d11de07683ec88eb0e746ce41b3974a116a059c6830db211d2018c39d0ac1005e0188df3002d00c60188f730166133426c84dd0cee226c6f98477036624144998927126a0ca4792837b12621a8c29244779202244448b83291cf906ce0d98fcd1212054449541b391361eec734843f0366241c4858573161d11c6067817d044909d62008ab51ba509c60588222816700c47b986771be6215c05989051226249c16c827107e63cc4731427192660ca46558e570cca197c08085e11b0e19c44318541126902ce5d680b311a6240c4808909087e1004138890b06fe3ea2138c43f121224044318de30202241c3568b508167215c05981b3122e0ca46f18f548367100413840b392220b641bc8401176a24747e38def1ba500c60598f73042a06cc13a8289006222dc4538217887e054616c8379080204266f78caa806309d40598f73042a005c10b81b30512168401888a1087e0ca47158de3114900c62d08151051216845d6856710ca15dc0fd8031176a22b2018c40105b20e44732844116ce00c436f810884eb02cc7b98215002e085c0d982750cee11c42b384770852296c36385ab087e0de433886831da6116452983f31e6111de23b8b5105b2100433a8663195511de2b38f9b080216b47328a7488eb15d4220869884eb085400b82170b52159c7b98215002e19dc05984fb0d8e19c46c38217036604046f182750a8e204a13ac56709f616ac34186c70ce23784636856709f61b1c2e88d87088216542a9857f166e29ca059cf73042a005c10b81b30cee2eb40598a2312da28cc44c8577051211d444d8863020209d223ac43f0ace3a64363828f0ce22d440808e4f09d102ce6f186770166) (ReplayFast.packedGroup 6 0x792684c0a901d533fe16f802498cf017402d8c66963b387458e42c188f2136424640158402010c111400f801e00541604cfd854239144a2495199fa254412888d299fb093c12688ee99f703341134cf5887a116a678ccc9041a2222668c18b02fd332e5348e0e999311fc17884c6998f0e441fc8e31074d32d610089cc9967157c2a983ea96f70a3c3528b7a99470a8c15a489786ce051444b46dd8bbe1b725bac28f16e931ce3df8c6f849a1f52636c047162d31ae7dd80a50049310627f880a97eb13e427d880c97b712d46d246678286199a325c6610c95186627f8618979f04147694bc387220f325d2c22d0456328a5c8c0b50755172e2e58590971307d429a4b7583be0ad25b5cc3909211bbe7a486ee96cf3a7c74e4103845e040a498c0711261150621a854096c73bf47884b4b8b0222da5a1c6090baa112c0028184964f016c5934b2f82f2071a596c04505d12ca610382229637105c5e04a63880a101c5314b0f961e2abc27f8a48961f13e427d8a4a96172cbc5c34aeb83de071a574c43f1be92b0e59e8c2d1616310a550c0e905ea0fb253ec20d14f9288e2a88553015d286e23d82df0915284e7b08ac292ff124c246847b05d101de2b580768bb70e4c1d440c194b625fa037c06f0182176c0bc812a940306344e849e988fa05cc24645db828e176c4f4890493f3232401249e980de030421b81f1038607442d381d31d9d176e060806f13d205242ed49e983e2030247dcf6714462a4245dc3390025189e23e8ae88bb7070c0ea8a1a8063161c018412b83e2071a060c1470bb604ac7af8ef709ae11e416f82e7018224140bf85851b6e3d4a095c5db11f6176c095806f0c4e0b841af8c7105c23ed2313c149028e176c45d8db71ad6247431387ad101e140c00b87c50fda159c14986c71cb620a2313cd6b11fe223c4f48a010c4e159c281837913e7110432048bb9176052448e48bb93e636dc45d49f3880e158c4f948bb880e27e43f78b8706f21b042f8853d08b1176e0a385db142604ac45d4a139dee3d7c023847909ae24140bf85850316145426145db825622ec2ed49ed82fa030245dcebd116b15642d345db828e176c0a489ec8bb705240a3812b00de247445a8a131066231c40e8d6b087e1eb445d84fd064e176c7594a13828e22d4575891c916b051c09a8a85161e2a843fa8aa1123a15ac1c9843f116a284c3d987dd04fe3bec0fe87f909fa2dd258cc17f02ba2222587c12b157127ce4f982511f821e543da8503179d29861008b22947309ec42448f5880a23d2510c4070f792856021817e84770a6c11d823094171edc16c87b4931f0b6447748fb8256034447d895905ce030451c495985be0e641df491f8a0613f44f2462d8b0618b246cc503165106b646c8cf518e606b466548d991b206940d78c6e91b331ac0d48cc8869f0a4c134425f8536004c1a7825e919311ec725434591b23f52099cc71066d04ae0a38435086204cc095899713da37fc5878ab48257051c2188437086a0d140998437086210d40a3812b002e23246ff891f086210dc50284cd1416263a095c12b0266051c2188437086a0e240e481cd0bd209dc26684d714c237fc4ac491f89ae2812464c91f1ebe232477b491f940a13345104345923e28541a24a0b9c06282a53ac047091525661c481cf14ea2562464c04711920ba211dc1d3047606a4132415f82be068202ac55d02c201523a7c01f0e9d2c5e16280249627101c58949bd880e10144de4b13880a205243bc28904fa21da574c01b00463c22549c1f5038d01be0a3806e942b2074574884493a715ac4a5434f83a62f0a09bc33b002501be1a7806f086a04dc06888fb877e11d62af8222826f01bc21a834f026e12442ad80c7077d04de0378435069e031c1df855f007e24140378435069e0efc1e085511b060574097c0f5048901be037859d025e080c09b8222868b230c1428344854b0a945894345947e299c548850306890a9653e8474825f01bc1a788cb00da241410482a5092204bc2a7847b08fa074412280e300490a96482820903760a94139412f84f204bc55c48cb8b3a1abc00b406f829201ba45dc7ad09fa38ac42048b5954223ea09ac5671c0d01de2ba88ca80df0d3c03b806f026a27b2037c077069e01bc09acba9007e0302037c90500ee04d41a78f5f11761244249855d0a9e11f426681a1139a288445a806f03ae00940718242939b039c44481d7159122ee4828077026a0d3c7af803f02fe3b84106847d02ba122c2668889116b247420e844d116a14f447d8cff111e285446348b5920a2474550881d116a2a4c1478293047e27344e189d301ae22ea549caa1103a231c2b28b01138622c45498924942b064c4da495d87962c9a4acc7dd0ac6256414c81ff0f3619e43fd495992ba25444ac885f142a064c1bc8cfc94eb158c12787970f8e1f543eb828514e92c4e1008b8880ef008c09a801d069e11ec248817f14ca01da587c24f14b710143e6498f970e1adc6c3898f17b6381452d8a1494cb3af42ac8d9a8133310467f8d17013233c2505cb87049e1adc3ea8a0b1f1e1f5a0a8cc191a120c046864135869e3d7c71e81a300e204d40a884310d5e1554248833703762994196801304ca108c15381d705ea13ac1148261057e055c3178e85032d05461a78bab00e20d3c7af891d02a2)) (q (ReplayFast.packedGroup 6 0x3a60e58c4c81bf001406f40a5800a311c1198157010631440a0805d009a024401080a50c2639d40cd85110153073c6314083800a311c0a0805d009a02440108dc918b2020c6268233014a39d41b1836d011d020e5738083189202ac05684b90251029672a8ead01c219646c940839d3e02440028c470282020c088805d014a3134119811918be055c01080a905f20f0c7518b99065609aa054c49503c60fbc63140a580ba00146238141009a02945a085bf03b2318c0548495096a37246308c590a3e13ac28940a9800a311c0a0809100420be41e1822d1d4502960ec8c6306de3a7a041c005188e050402e804d0bf206c40418c4d03b21822041c5f71d5a055c1198182800b024401080a51892016c09e800518c6073c0ed81d503b231446298c4f189a1a1c131804f010602a462b865b18be0cec62c8b3b06da043a054c00518c6076462681db18a60754627851b000a318c0ec8c4d009e029462481cf18a21a1c09e805b00423ab41b58e748107001463181d9189a075462781cf18a21a1c0ed8c53014a312405480a715ce125425b8eaf18ad00160028c51039a07240e58c53189e3134041860501d212541158d9281d3020c302800518a2072c62681cd18a60724627812918ae08ac3174083814a31240028c51039a314c0e48c4f04c6072c626815700423a0c0cd84eb1d11001605480a70042007c5738005189a020c62b84b905f203a40c74083814a31240028c4d03ae314c09e805b01062f740258373055a2c742d7808f98b6368c62f40058d0e04f40528c4900b600840478c5f06ea00145ee83d918ae3ccc042c687093e313c0e9808518a50f6634384a3193e39746254005827a013c0528c4900b63b2c71783d918ae33940028e18895b0c8462e43d980420394179408f8042023c1b9867b18ad023e0278687027a0294624805b0152029c0108ecb1c5e023c629813d014a312402d80210cf612fa047c1d3189e055c0798ce517ba023c62b413d814a312405480a70042020409f813d18be314c0ed802718c62f740478c57061631741ec8454811f2b9c04783e318c212b417c4eaf827a008424f836b86d63a2225fcc570946021225cc4b9097e1582744c33b18b1370e1058f631ed136a61e584a31b51355e18e8c5c9a2f08cc6ab8186976338bc6c94b25811a187a343c08b0c3f009c5ee43a186320c3462a8da518ad06161b9837506de315c62f8cd318b1023e0e981d7039a313c6268c5102ae023c0c2860d0b820c6418f868718aa316c27581a59b4231620c4c2390ac20b240548d830741037e1168c46804f009c63080fd18ba21cc18a8c54804f06240138c4d1a2e2c92013c02718a6015c079801d188e050406f82f28313187c62b416d8632054e17a82c318a9009e0e98c4f1cba312c0a9805701e6009c62381cd045e31440c181a502da1812047c49903b6318a008c1d918c616bc22a8c5e801b318c2908369011e12541e18e89188e01340a0800b189a07446278b410b7e3aba005c141009a08cc0058e751d463ab400881888017002c0068bb083d3148404781d703a631346278ebb18963a046e181e89d130bc47444e9b839607346268c5302ae08cc6d4c1891c722e62304cc6306e60dbc74f8c5683c70dbc0f1415582aa061206fc3c301be39746d48c4a81bf18246dd822f01bd2c9625a82f48baf03cc5ee85d718ba2c941858c56964b039c17b80f30bae31745ee8e9b18c60dbc5928c589d3712c4703c32118c1175e0798bdd01ce175c62d836518ae32763468bc7862631522ebc0f317ba01fc07385d718ae0dc464e8c5e8baf08a4573868d05ee0bcc62a84950b0a1b1401782390bae3132592c0e7178e03d41858c5c963f0b24592461f81fa3a6a14bc30706062f7407e8c5c83d306940f441eb89d6017458f81a51d06187c76e829703d52f1e2228c56893f01745e34001830e127c71f80011c0d3aee1838e5d17b93abe28984eb1d3f372462c4b9f8206311a1f7c4b118c212f4626849503b6075428a8c53189e3a04756862107de316c2918b9e9d3b39dc6234e9b98ba0bf44398c549d130bcc4a4c3e30b5e317a15cc4a305720dcc17748e391c630b41838d4691c70bec1808c3c8bdf3a1413f828511c50f6e2f78295052625221eac3db07aa1582564c20d15913a16141828904fa21ba73ec04501a939be3fc82510f7d2e965d28b6e9cd711ac1c449c78726271c2124e6785322eba08ac0ab0229398e1ca83cc9cb7159c5c24e59872e3d7272bc37d08bd393e1c883f9074d180613d8600956f2adc05c4e45885a2ae271bc5530aba130261cc43305c230e455e4e3189f616aa710c2e71c41387e03a81c49c3b11f40b98abc9c1f0a342d54e0b829a1072704c0f50485381e2e7844a9c0b0d4c37a4def816a1c3258ec08f163909262c282489bc707647ba4cd387ae1112602cc050616334a6efc179177d2fde21982e1077129f653e802480a3012c026805117ed37761cb858701ce0fb26dac43f177515262ba85490b6936562188116826f04dc162801295630e5c5584d9196c210b420480450771362e5d98d65872237725afc39516bd358e07380fe9a8b10d41df49af8a1615cc6ed499d8aa226722f7c9af0532256a2d8c43f1b0e19c42f785b09a8315942d54599882a166268bc01d00ad342e01c8f8c83cf06a40f341e59c76) (ReplayFast.packedGroup 6 0x2c24f849502d9002e002800118ae076c00740058002315c0138bdd00fa1a1c00284951b4a3154017800b0ba61942005c00118ae001424a82f5056e002c62c8c630022003c0e98c4f09d6001c5738331067a1a82002c00b18b2318c0008c570022003c0e98c4f09d601746268157000e001474086050c1a3a0c79585c10336144c12d851907160cf41998107009900460058c5900be004403e86870016316402f802717ba012c003800118ae12546d28c55005e3862008c00700fa01740428c4c801f314c0a08145188e317c1f1812c8017000462b8ae5092a318c0078c530002315c222800700fa1a1c02e8c4d0786002c4a48c46801f000462b82cb000e009c5ee807d00ba313434381d3189e0bcc57284951b42127c62a831718ba0f746698c470286317a003c60900fa01746268687004e2f7400380dd03b6314a003c00118ae009c5ee80050bae03ac1ee83e318ba317c1b3837518b6318c19080a480030014000808100fe003c1e185d701d500060138bdd06163174041800100ba043a000c05d189a0a5c62d8011004e2f7403e81871c7e173c306864900021a1c1858c5d0896001c17783c301ea311c0a180da80030174626829718b6004403e802717ba1a1c002807f001e0f0c075822900010046251808e801f004414b8c5b00fa01746268687001e02dc047c49b014a318a03fc07d00ba3134013809080bb009c5ee805d18b6038402e8c5b004e2f7403f8bdb178d01fe02e8c5b004e037c5ee405d83a2313c0ec8c6300fa1a1c0138bdd00ba318428f807f18961934275808f18b101fe02e807f18c1023e6d0831918a901fe0ae802717ba001418c8c55008e0094161807e80bb0744627805d03ae314c0ec8c6300fa009c5ee8ae7011e315c25a8ecd05ea2b941678c5906de13ac0748dbd045200c411c8c4702823982074cc4f0d0e312c1568194811f03a40d281d1189e076463180e906e6075c629807d0d0e009c5ee804b0912312c0f58519011d03a60138bdd06023152041c0f5188d01f662880e90106312c0868c5b18a201f4630802717ba12245e34083821a316c62880830232173c71f81550392313a08cc02717ba2c94779410d98a201f4630853115ce091a047c027011e2f72041c1cb189a125403e8c61039e318c2518c5715ca043462d8531166a3694041410d839e318c0e58c4d0946315c24a802717ba02a618981528107020c1af407d81d201f424c80a880fb073c63184cd004e04340e58c4d098a0724627807d039a01747408c531d5a009c5ee83190642315462e866f030a2ce462f410d804e0e845ee40e1860e315a06fc31f18c1037662381411d39029663080a518ba009c5ee83170616315462b80ad858616e2052c52d021902465cf8bdc811f0e34185846d18b9020e1c5842f071901f65ee807f17ba01f407a84ac80fb311c3438c51039631340e78c6309320734629807d1a2e0f0c18c868d18a901fe1868c56809b04746244005809a315c002801186e20d94047400581ba0044626804d18ae0014623808300fe318c251800b18a607340e98c51189e07a47408c5b0c1a192415e82b918b2368462a408381ba0044626804d18ae0014623809100fa1a1c6288119039e07240708c63189e17cc2518bb080ff03740088c4d000a311c04881db03aa314c62781410466107a008c02717ba020c0eb8c5300fe312405680ab009a315c57380110b060c340524083800a311c0418c5f009a315c06f83c307922cfc62e40df839631443438005188e075c629814103a2313c02e8091003e3a8c114818e81bb013462b8005188e0f2462e83c30106036e59f8c5e814b15842578c608107020c62681d7010631340948c53009a315c0488005188e037c0a183cb01b63a8a041c08318a2013462b80dd18c6128c0268c57000a311c04881c9039a313c6298233014a199a06ec083039e314206dc02100be3a22041c0830c3d02de251800e81071a1c0028c47028602da007c647001e0bba03fc08300fe02a2041cc510d0e01fc631813d189a00140808a23188e013462b81db18a608cc041837106ca317c62d845508a20e7c75a407f827a31340028c470276013462b84a306e6036c628868701ba08cc03f8c5281b7013462b813d189a128c0028c47039207346278c5302ae3a6c1198da907860f2406e8c5f18ba2c9406d413d825204f40028c4703ae314c1168082827b013462b837303b2318a094c6870396314206ec04d18ae0dcc04140db88a6118c62d4083800a311c02d813b0122188a026c0dd000a311c026810e80ff07340e98c51189e1a1c24f404d80fe04a406e8005188e013425e84b5039607446318c6118a2313c0eb851f0d0e314c0a0808316820a442e281ec80ff187c03f8081025212540028c470122008417983c301b636ec5a18c4d097a12d46318c61030a12b208cc005188e073462981cb04663132087c22f1899037600c80dd00ae2f7206ec10f18a20084179839f07860bd40028c47012203741eb8c5f028603846dd8687092a00146238ae71686313425c84bd0156318c6248375164d03760878c510d0e008417a849505e6317406e8dbb1686313425a8e068223317c1eb8d5681bb0014623809107860372087c005188e024401081cb039a07246268c53189e0bcc17a83c3092a2e4c052ce391b25020e0418c51014a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b43f187e10ade164435c86730aba157c2898d7705d60c9c16a412d929e26ec3af89c3139621fc0c28379087a0194281812d15fa06c2096c38709ae03ac6de812d16d9229e06688a1844e011c6f38865840e1d6467f475d9bd21f923acc2051bcd1d56170843318c91b5614586d48e6b03f443983c08e3b13fc5b8471b8b3a3eb472f43b181420ec425646f988fa0574246453d91f624bc128853c8a3b14742918d1a8dab2e4405a85c28da7039c0c446c5820a17721f6c24f0f2d00c62c383ed177a155c2af80308d5b360c1df4031806229f215ec3c9078e344202dc05b05791a9e3e787f3049e20a2351c5850d0d1a8625f83bc8d37156449546878402090a342c28705021f7233dc6ff0e2a093c38141e1908e1eb40f087fe8ccf35d473e849086af16045bb426f86ae1bd20cbc19705060a2c3b0419791de0a1c39a415782ae065a08ac26f0229196e4ca82ed1305196613e871a8a3f357c28f8d128ca30a9c7db862a8c9b10bc1c2835d86ba343c1ac464980e23ed2323c3f71ba6192c19146398d02116231ac16d099518ce5fb855b157918c628284b88be717cc35c462f89f6060a311c397009a10341d684bf05860ee230fce05038d186e27c84fb1215184e28484f916ad1836010801d01a9182617a8bbc895702d44e3407f80fe075c25545f9841a17e2302cdd11cf917e62c38e2d159117de1cb8af08be719845ae45ef9a821a0c1bc840108bd17ae2b2856711e1021e2b285670f6d00ee043803a8baf1fbc2e9c2510f69173e1c2853a8b972bfc59845c595ae254437c429787562d6c14b45c396b608722e0c9b104fa0a2c3ae40a7814e03aa2dfc7590e721d6414088e6879b0e5422183cc8b5f259c2208f648a370a646fa45138ade0e5421e85910d460f32288c6110d0a33d227ac3951f022d7a278c40d05e502566498cc3012a31ea260c37f06f628ba25fc0bf01960092197c573065d12f61fb8e64897315d479f41e7810e079a1fec42d07f902a62c180a8896f068c2f744af8866228211dc5c3047512560fa81c0875b10346ee43718b0633221a7c13102790d06093809e80b30164633433f872e3642107c54d0aaa145c2638dc914a5067e107819e857b0dc44ae413f86d21ab2085c27b069d02ae16182cd077d024e0d58433086a0ecc0498c1b0156307417d82ff184230941c3814f0a620ad2055cdcb183e0af4610833f0155024e1d984330126323c18982bd1921024e2198435076612bc1d1813f096e0ecc219809306260c1c63a8d1d1b96347c1a080ab944e11045174093874610cc21a83b3075a12fc08580931a4232f46668387022e053c5dc874e81270c0425e8117004202ac15e8cad1a520be424a84b90126338225bc43b1be2088c103811b0dda12dc18984bd012a12fe15e8c76897b0af465f44b7997a025463a413f82d6089c09f44af9dd2089c257813f191e0c4c1c48c90895f33341898389199d04fe10d8fc7124d042e09f8095821617ac04a44ad808637e2255c5511b61017e02f88e306160c0c17e8c2a80bf017c2558317061e30d2255cd3d063a30a202fc05f1a7d12a6216841508dd129e2a7855d0aaa13d224fc0cd009911fe6e08b8688c73fcc074442788822eba212c10516a1038627f80e082d3062c0b4441f8aca27121fec41507750fbe21684151bfa0f8e684809d07750f7623c8abc87b30ab435343d788860e0a1e5c4050c710e8620883e886eb1624037436f85c23d7a1b6c2d71ebd017e02f8d4e86d713645d6436789f222f21b1c8c71df61f02199c333155a143c55743338a12142c55543318da63b9c34d4015802a332a197c4730a1e129a195c28d00ca186c0da42ef814e084a167c5031c1d0af6236838885731d3c6ba42b788f23d72152c4dd09190a5e0fe827d043909ae716824284d32314110426784020a92123c29f04122aea0f5c29910fd02960738e17014a083458c41e983261b520f1c3910ade172a0d8c3fb087a19020d2c579169212a20cdc6d90c6619cc2138268832b065438e827b0e350656142827f0ea9061e1468287110d0616146828110fd060e2b28ad882db1b14179415586da0cba051c0a31d49054e278863504cd05161008a61114d050e3678179092105061408ab6813f027c08b413d807a01d2094c1790097012c56d82248233250c4aa411194262192087c45b1c921092086c37f06f228d2083c2911af218c415840e98806252a070c37d0a49037e0fa853a81bb29a411240db85c6337a00ac0150d6102de1ce82f107d902a623f82f109810296021803901fd02462b18b54811f13fc749408586f62d5a041ca7308822a2a040c547151d01fe2a8855f048501f617684aa80bf238c1898c3680bb0e5c5fb404d881a2afa025c2df05ce0edc50f4027851a140c7854011832607fc14c827f04cd003e13f88e6801b05dc0698224801715742a78240800f0d9c0a28602800b0ff420189ea8003001c0028c5b0002315c0138c9d17b9001e003800518b6000462b802717ba002c62381430221002e0028c5b0002315c0138bdd07ba355a003c00518b6009c5ee8bc70002315c1618007189e001462d800118ae01f417a81d305e6314c0ea800c800f001462d80070002315c03e805d189a009c5ee8687093e12540544005800e000462b807d00ba31340138bdd0d0e001405281d5189e) (ReplayFast.packedGroup 6 0x2a4246858502f606346784239847203fa122c47905ce034a057c4790b0a2802054c4cd177e11e424580470b0a162405780a9006e380c0bf8e17077d02a626682451c2e02a40ed8aca848b011c17481f188a22ac2057c4cd177e11e424580470b0a162417082dd015e3f444e8841d031605165478024815f13345df84790916011c16e820d01ce05143a7839f1c0602f40574145899a11e42458bbf008e0b7410680e70b0a009437c8244802b00542668145085a286c16281f113d20fe66c184bf163507c626681f10bd10b1600c82e7058a25ea1dfc6f913a107c600a83850b1201bc1bb84cd028a286c21681f1110a0b5c2458493058a156c23e874f01860efa162c4cd1436122c2ad85550a9e239a0f8c4cd08f20fe20a2c4cd0bd200540a2858900de13344ae89e91bc607c429a82c502f6187c6e88b1714a636aa30fc4cd0916153c36781db12750b1630f849283e307c40a2c4cd0dde11ec24582d7058a00542c4806f028a17a41bb88858ac6134c3d3870f170a2022377c2c5099a1a542ae854f1bc61bbc29a81db04811bbe26682c50d2a13346f181cd0015173e05a870e858b0054266895c828b3d7c77b80470b9e008416e82c7058a385c5be81451cba0b8e17180128b9f3bdc23c84cd0d2a173c3268ec70ddd1d96442828d0ec927ee07186ce87f3161428a818d0985001600289fb07f227ba057c0af14652a3e0718e5d15170d3453ec0a101fd27e62c38aa08d2b122c34a848c93ab3ba40e140158b120054037814e802b00542668f57056628124bdc4cd0926123417386ce8da71234151c55d054502662ae80988c6f13344fc44558162060a151c54f04d5062624982dd13a9026602a848c802b0a8c16e82e5041a16240378099002a053a04cc4cd091a27542a78a22802b39742c482a305ca0b7400a8a351dbe1b4c4e5841d099a05fc37c81890cba08a430e82a905ae16247e8841d0a320ddc22a81f3013225ec269863714e709d44114a619cba03fa00ac175002928d62668a2f9712289e0ed8bb89447038c13542a38b1201bc0a784cd0916284c151800a9427075c4f5c1cb0569272e266875594360b843aa848b08fa12fa4d1c40d00b9182623d86088da71b4c16e82e5134502be71d80ae93631be444446d3899a122c2ae89cc8c6f134c41a41898b1201bc7af8ef71362062401bc04708f21614266863714362744106818b01a600946c184bf1c7600da31bc04708f216142668ad305d210747e882c3174e39741a686370da603fa0c4cf5f1dee011c16e8585099a11e44d889d1031600942c482e11fa2107472e834d0142062407f477983b61de24e3c3510b4d26c64d884cd138b0e242f449b19ebe3bdc02382dd1347039c2fc499385b2140c5a6498189f60ca478d495d9e4e0e1479c4955850623e24a4c28b016a107a477c251124121be5e78673016506560ca88ef05020a34437492b8ad62d4a47dc8fb051209f43cc49279bde205247dc7b104fe1e521e0c5610b4a0eea171c4e70475034e6c18a328187034c06142db88660b8c1dd83b905b612fa171c4330732360c25f82e3078123be143819491cf12b41df432b8a060caa061c0c30049152622183950482091414780d70a91238e220863a8b870e4405a85c3074d231e28480e083370a0414c8ae9087e04140cd45f7881217da462c1050d8e285c223416782ce068245fc397115922f60668dfe823b047409c46358ab6157c31a48af840205b200ec35d00e6007419d48a780e207123f0c2db1c191de60c588be8ebb3aac26a8b2b0e391d66134875381f2089a395c4690b4d196e2448af08ca70e4420f45af82f229ba27ac4df09150bae175822489e315dc14c863a879b0a046a043398872169a175c55f077d04b603881c6821f0a54581410d81a211d46a240ab885a11ba04ac3f91765024e395828b10b101ee13f82810e5901ae6f382070abe1d64066822700d60efc0238959004901ae035812d1bce15741d9848a80d7379c2af80cd044e12241df80cd044e04b40358dff1bce10340e68513051e13341f9855f163601ec2a98b77040e157421981db071214dc19c889b117202ac17584f5012602545858a91021a2eba04ac8fb010238a43294093812623ec221843f129609fc4574093961637d436d86df0c2217c41e68ad5150101ae266812d081a0fcc0668de70abe2c6c03d855316ee081c2ae8dff0eb2089c6f482b5039639740358327088a31b41df8d4519be3b1c08d80f5039e132c45c8093053213d432d8095087e043c3b583951311025645c8993130211043b54093889a0fcc27884f50cb6024c21f85af1985024e37683a3012602522d7c43f020a2c2c3a944f196de16bc0498443087e04143bc406b819a089c6f3855f099a081c2ae806b0157122416a8d9c80d704b420683f3019a379c2af8b1b00f6154c5bb82071bfe089c6f482eb09e212bc0558147056a046c22681cb1cba03d427a806b053216bc5b78421012516be65d822f193513d645c85af11f626244b8899309ea268a2d7cb870d8217c43ae89810b5e262a3aec6c10be21adc3358ad5079a260a289c0cd159d10f62ae8553098e076471b412d819a089c6f3855f077a011c432407b829a379c2af80cd114e0ef420683f319be35143ae8de91bfe154c5bb82070aba1d64113817d1756122c03d8025099a)) (q (ReplayFast.packedGroup 6 0xdd4142827b10b90dd649f827f10bd0dc674284b71472212a1a2c24f0fb90b261468281109107a629a81db056902be27e880a802307a400880ae83d307a41a2837505910d1626685ae85e715bc2b8898485930b2426981e9002200543ea824f00d61fe2164c2f309a600446e687a710120b241a282d90a063acc41643458f4e0a3438742f383d21334537817d02ea18dc0108cca85930c6c18a888484f30394304426d93aa0702036c12d038e01b44bf41e9802227c4008801509a631ba04ac1ff03260414136405580aa0a14141885880ab223414488fc8023135402a8095029a015426a8015099a00446ef82788023004402a84d5012b005422a4011899a025423c887d00aa13542b18011002e07a418a831b080e230451e8b850f0d07a60088017099a025423c887d00aa13542b18839101a1eac27b88d8802302540358055099a025423c887d09aa00540a3889b0ac6024c3638a1703d2158c3638a17049a1f0442c801111d507a64d0886b11be1d444a681e9020a264202ac055002a13346ef8903146a015604a84cd1ebe3bdc50d82e700aa0b242e1817507f10b260a68055812a3d7c17384cd143611e402a859d1f6e396428a82f308f213341a281d111223f5a02ac58900aa02547af82d7099a286c23c887d00de00542b1819506e20b242b583b105e60e2428280150ac6093c2d9888b1d290e261c4853887631f4c3cb86ff1f0a1f2a1b8c0550b1201bc7af82d7099a025423c887d002a158c1b8824d0222093c4a8884b1f0a1cca1b8c01500aa1ebc12887c886a329a4061822280ab3d7c16b8095099a11e443e858900de00542b1806b00aa0c6c203870d06a209343de435190ce2e144b4405586e202547af82e7099a286c23c83b1012a01ac266847910fa0d447af8055098a141447d8563049a24bc7cf4371812a01ac04a8f5f05ce133450d847906e20ec62ce8fb71cb213921b8c4cd012a1624037801500aa1f4c37f87d10f8e21bc3e740559dee3d7c23c84cd0b060e5c206837100aa0f021b8c4cd14360ec472e834c812b025421e84cd1bbe0dc221ec43d012a135440d443d812a005426a843d08ab35b43fe443d887a052c21e8017012a135400a87ab0fb2210c5b987ea887b133404a843d042a13542c7814d08a9163e6bf8bbe88ab135421e809508aa13de389828d0f55115620284d5012a11e4266845502ea05f441c85ef101a392c665445589ee0b5c22a82268b170b5c27b443d812a0dc21cfccab1259024e0498855051a1cfa1b8c01509aa09e63ec824d1f7d025600a84cd04f202546ef8902812b09e404a8015112502562c7809485933bdc0ba8f5f008e11e42c1843d05920a9c09b8561073e2c7a164c59d1dee3d7c02384790b060b2204ac2791ebe16240378015099a19ec138809506e2139628a84c486e313345008f5f08f20dc4326869484e30a34143879a812b005413c858900de1af433d8f5f05ae02541018df10c5602c408085fc812b005413c85891dee162c7af82d7054e057c138841d0d4e0e4404a8b4d0cbe361c54b85b319ee1ba427288368b672a5c2d94271802a3bdc35e8f5f008e0b5c21e89f904e21f5c400c4fd0f2d1f7e12888568d7b09e42e1c0151205131629a81cb05871a342624279946a170c2ce82c31dee3d7c16b858900de158c266870704f220643cf828d102213f42d583ff016620546c6880110260ca401345c3802a0b0c2b187cd10321e7c5b487de89770a2c2e14351849a215a161c4050d7a3bdc7af80470b12133472e8a01126e053420e834d0b4e0b0c1a8861d097614ca161c2e9058639ac30e4a0183962a8a35eca351dee3d7c2c4806f0d7a09e62ce8583008e11e413c8175087a0b261648e5e84f31674266874f1dbe01544568d8504f1274614682890e611b560fe86d48d7b133423c85831dee3d7c02382d70b1201bc00a89d113f2280421e864d0d7a0ba409b81d706e1193616e864c9403385c34a864d867619324fccef71ebe011c16b858900de27e421e8a0114a720dc3f48711033620ba500ca01148209c427e86fb0f4a066c3d14a41850209fc37d427184e2060a500c7990e021f8c27e828d1d6527e612687c10f2a2dcc3d849d18fae1e5c3e384fd04fe3acc3e8443d899a10f41788a688473074411c493b84fa1f7230dc61b0f8124de23c8ba70586274248fc7030fba04143fa488b923e1e7427d888a91d3157413542c5858a2aa427d8a428743039c1d048e7873e27e2122c2df048921f6170848a90ab085414480928ef30a2c718473b9b0e12e237cc209166d0efe42a827f051a23a400b873a858b13e427f8a4081530a2413e828b10f2005c3934037851209f4049801710f9005600a80af002a00dc16283bf099a02a21dfc42d072e102419f80af17ee2bc423c82df14662e8c00984cd0ef2188a162c015015e1354266847909160b5c16286b11c06377c10a80150f561c4c418881b051a0e4c1df8d7f16991bbe57681990b65187e2218d8a877f1354202881a858b00dc00a8fbf029a24da01bc015006e02ba11cc1cb038105166c087aa815f1354269883e806f133416280370153286c05740378b120b1420e8fd10152133423c848d02f6122c2c2814505ba0b0c01b8ba71cba0d3435e86c3047105162c482c5083a3f442668479015212340bd89e90b0a0512162c4cd08f2) (ReplayFast.packedGroup 6 0x1624088806f01860014008842b003a0db43b487cd088f10144e9442b920616240378179044a089c064807502550e260a481108187044400280110b1205241c489030186144c28a87690ad6252c1ff86a6879713e43bc434592a61d1c4a08975020a042a094cc39157a02fc06586ce8223044400285891206030c0608111120608940028345002220044e94027804e2daa088c0050b1204a406083cb02520014008856302221da42d6894b0bce150c215897712d2111c1d2442b800a04a41e581110ed210ac3e58447800a0b643e641118022001409483cb022205e45d5822705ae02c422389770c5e25a2223cbab05ae001421584fb0f9510ae002801108c61f32088c5890222254475b84fb05b2118a1e5c00512060d161a2836d136e0dd21a2c879068904a6002801102520f2c28980cf1bd21da422384070e9625a4433898b128e0ca408281930855111e002801102520f2c2898769019a252c223840d1101111e2b785890d4d0f2e2c4811112a213ec20389d2825300142c48389018e0d14094890487130db4289884911a20a2c3a243758e861c5a1b6c7190e3d0d1600b83748187033406142718922156c1de409596c22152002c24f000a1fea013c17b0d590016127856306da00143cd8b6906890016481838906da001401380950ae200442c48ed90cf61fdc3f8879b04e21e1a1c4c14906da1624013890300de202c0028df3012a15c4008870286db009c481822582f2050e06e80c9017a050c16e885e81bb05e411280dd0aba3fba06ec179044a03742ae8e24830f1b441c440958866127a00ec42f070a007447b4027849e1fbc0088027030e226c1e585630b26172406d8454804f093c04a818702920f2c2c485630fea19ec3cd87ef06522604013836d0ff10f2e04a8005120614540c381490d7a10143394187849e02540c3817902920f2c22384fb0fdd111e2b185a30bfe36e4269891f088d061e1e581870ae200442c48eb712a2101443543cb920605e41e585890cf636e434243cb8292025210cc9f513ce0f2c5044187812a00142fb82df066e10b457a8ab9054e004a04ac24f043216244cb86950f8e1d5c10c8187080e1d9c44385890ac6168c08885ff1bd202520c3c24f032a2d8c0c384031bd21af23abc24f043200146db89568d2b093c34a82190b12144c4cb46958432162420381108433093c2b8801104321f1c43787571106252c339c57100221a5435e85910d7219cc0ca82030c5604046f0876491071d5c002840d019a22064508ac690df08643e380050ae2004400b8db70e051d5e10c87c70ae200442d9894a8433240c28982190ae200442b185910eae1ae210cc8790431218e4ed8cab13bd0866002886f0b1204444a8821910c521be6db8dc690d713ec4a54005849e001223ac2210aba081c102849105ba0b9401242eb92b20bac1738a1e879b10141ff890e85b7387416d40db8a121c72002c0db08ea240c47a80050ae200442c485630b221ae433086a70fe217943f787571db21e6c27e83cc81b7036c4814855885a1cd442a40db81b611d242ac417178203fc1cd80ea88eb00142b88011120611d46b785630b221ae442a87578cc205e45d58db90442089c16b8207040a02c4064802507560b743ab8e3113b511d648180050ae200440668de9025221ac0ca847490d704a406187c6825304a40bc875b15a225641738a68800b05240024861919236740c4475d8a121d72002c5710022162443080050fee164435c866110de21ac3f880e909fa241411381790f3521be2b888610b1221bc4828879818a2b3a437c5a10022005c381486b8162031412688f1160e23ca430c589019e2412061c0c30445217e53482208fbb132424947038fee1fc43cd87dd04fe03a2096c12d0392229a086c3791215033e08682df019d0f3638187dd079a1fc242ec1c50392071a42ac5630e061d8c3cd479d89f61e72425c1d703a22512424c28705061cba292c4f90a120d9c7148faf112e1492405c4fd09f222323e3c4fd09f622023c3c4fd01d1141e27d89e6812b280c04a89ac81c3141c0704471891a1574238477989f625ba3b4c4fd09f62182390c287050a1c82238c47114d51d0e143827b0e851c6614382850e311d8e27e8e0e8eb72e040a184910aba0032166c2f9059a0ee22d9c5b316c5182623c86088e7f159c3bc473384fe274211bc3851b59029e11b80a688c7100c23147318b0e33c2198c5631f15025e04b8330820f09ec083416f8e6205ba067c9ed019d1cc6202840711451c9e23c8e588e3f1d14146885e830f061c3b34717927e0a043a246bd91060a343b146958d2a1d8414688808d2b0a14143871e8c9b11141ac44af9a5a30941808d2488eb35cc4a540db819a11d458d40c38abe12bc10280c301b629a231bc7c304fa1faa2feca410e020a343cc451f9f820a24141879a8a3b147428f45c392aa3de447c45b3802e0dc201bc017006e23ac13f88588b1f163c4d988fc8b1f09ec14188ea8a73142425c4515819a2d82164c2c90e2e09fc39844f789f23102272ceb105160a0c3b444d597362d1a269c3450f8d0bce2b682f28107020c21f8e52898b1314393828110f11316146827f0eb50f061e084b785160a2437d443d8e0a13ec38843c18dfa0a343ca43b190e608ea08ac11507132bbc11140cf8442089c0678a6886eb))) (q (q (ReplayFast.packedGroup 6 0x274a000c14d000201142ac8221044605e42a685571c460b8c6e4834a808b00046fb8001196a011405182b503ce011405182b503d20a842668365040e09540c285fd13a61f6c40e87ed16e61eb20c2c4fd10021e943d186fb03361e6203dc07b030a1d7a103cb131569028e02281cd1ead011610f830f01460e3410382230aba011427a4207840e2b946d2835b02f2388a103c4df04421574022848a8147087c00082f1040e087c00080a3044201143ee40a3808605d4051421f8002114418f40a3843e028c05e88ac86cb1a74187433986720fc21a5c0f908ed0ce607883e68643286c6ce4207844e088c1038d9c863f0c7c111855f0aa6384218fc0ed01f20fa2187c06b067101160228a988113022464442598c3a19b4017c259005e0c8418a831b18550bee5618b3d17a21472175c3d5098d0b5618983071a0d09660178259062e0c3c61f425998620c746a441e389be1232025c04b05d5061e0c3837906fe20320c3c6f71071050630484908003051c000402f805e050418883131885050661e83191ab9045626e806e81f711f4248408d8dde0664285883c800301ac0004089863a0c1c641405b88660d7a017cd4b1a8e0c7c616402d980e33641838cd480030164000802d0446154c2ca82fa805b000405e814d01f2166c7e8834d0b4e218421c4029906a29cc40b400180b2133400082590052089c05880c9005a053415a8fd1083a074c24a8073035a1eb43d081e30f3d00b60148db90002089c0648221040e0964154821503ea14c40e581c900e603b4017814d0566046c7e8802d15322ea2016c20503da050401680fa805f1d4c014c259029a10740148dff011900a616a82b5005233f408a40298002096416a814d083a3f4415a81d702f212240e98e2301da087c154834d0a320854014805b05ed00a6044802917f608bc0a040298dc2061c014802e85ab096416a82fb9bfe053420e808c85ab0004298848905aa111427385a71d8e0d6c0a6843885ab0004244853101f2017a12cc4dd0001095652987d684a7094c60583031811094e185831d19d502260448c0c840b0814117822b195d08165848ce283db3034676830719dd079e0fa81d303b6070c1368355113d061e04581ed1dea112a0b6c4a70cba122a028c05100bd0226674830119d9016672e80a6800300040538e5d00030534000858900b202247e882210ab236e4008842b113605b2044c2270192088410280888283094c327862917e619145ff40fb84a6193c2dd8c690baa1aa202cc00100221624154821502f205f40a08187029a01cc7e881e71a6e095407d80590baa33cc2dd822b04a5095610a81cb039233cc680822b0c9d079e64682a90566074c68c8d0103ce3bd407d41878282053402880010b123f441a6817d02f201cc24485a700be11141ad843882db17f44e9414180021624705405983ae0744425818703b2293c1c684d30fd500060a680011fa20d2c02c85af108e207438a87ad107615941468e8c81f7310c3548c8c812f388c0d6405980b2025c053c0f7044d025e72e80598002016411082050aa615642af82271b720d2c0648097029a3f4405387dd01f6059c66582dd16fa06b439688ab1186227443f82810bdd03ee11380c9044a01d459740a780b2089c064800109be08842a9847903961f740e78a990995025e02c875281131f7416e8cca80b3000426f814d1fa21074028848900b20224046c22301fe081c0754089869a087c02f805b896605b202cc34d0b0a22bc02f4051829a0e32000c051000216542a9822301f2166a028ce5d01f500060008758805715940a0400189b2029c0e58ec7029a12241548215056607240e78945030e0e3417b845304b203d407c8051011a00ac014800080a31bb4028805900b60b5404b82fb0112095431485bd0c060d941b48c3a85f719cc115822f05f632a204bccf917f230046108bef0242025a16acbe517d20bec5f3405b97c6302c044805a814f0ad40bc817d00e608ec2d3814d090a1224053849f029a0aa410a82230abe29a416a8546814f0ad40bc817d00e608ec2d381d303ae05342428489014e127e07c8259871a127a053c2b5029a37c411181150abe29a405382d50a2e0962303cc1505f6305a02dcbf117fa302402d8c0e84b30164154821504b218a430385bd1c361884317867f0112053422982f706ca30ec78c8c168cff30640f38c108ce723341168c1a811b09642dd85d508961aa40468c81060231f22a3c5470baa16ec12c4045808a011c11340fb84d203ec113402f805e31fa1b2c2fb06ca23345cb8c2e8c5f2f7c5f1867f17c1151e37586a90d1e000228ecb3d1789145619a829d05f60afa289c5090e45134e28e8d671a3214846ae449f85ee017a040c5470101118e407832910651156268884088572eac0bc85a704de2baa1e5c3791495020653f844301010e2616c8b8486973e1c1128b0e85ab0e1c17b834b05a90d161a28c3886db390c4f1434585c210cc4ac8fb5007e1ab470e807283f32c8c4548a32830715b42b789fc818724ec3d94005800a030c3eb4111855a149a061c005022200444818389030608941b68fa10185060e1c48005022200441e5818306da030e4e980c3000a296a0c1c00502220f2c1c489030186158c0bc8bab1b72089c11082d706ea02c40fc86c7142e0d1420281828223) (ReplayFast.packedGroup 6 0x4c6d2803701230f3454640379b4e0e82007c147006e003c0fa8589087901b61d680e705ea182416f8490801f003c0a6814108ee151c01b81df00220244070806d080e20e2048c00f029a01140488ef703e211dc0a0854702de0a3c7ab409188ee003c1f980450b1205347e880e70c1208f2036c509012100de0a38589006e01b2070c407106d01b6022800f07e603840a685891de211dc03681330fba005e43980168267162402284df09260b9c26f848d13f61b4a036c133056a01b4502416f9d2e0d1c041850f1c9905062038f9081c3051c0b7800f008a11dc2c481c70dae0fcc0a68fd101c2039c0a0416f8b12011400781a108ee158c0a68a63123605bc4de81fd1cf619e211ec49110e603820d0c209053e053455d8fd082d3137c369400f828e003a060c0fb0489024e14f80c0801f003c0f7809308ee0594008856b0b221ae402089d28127003c02281c91629003e0a3800e802f11e45d1825f048a005c07d400f801e11e404981c702cf1bd424840d38b3a0674069416585921ccc14586588127004423b800f1dee024c44d89d281f7082c0b440178b0a074c0e881a103aa059c0b28dc304920f8431a400f808a162400b806f001e070426f81d1091a074c005400f8b12003c00bc589002e00de21e84030381005e00b814d1136011423b80111de210e200bc4770266011401b80168083158c0574037829a0ad45028037008201b6036887301ee09c2036c25f0b4e01b424880fb0ab611ec350406d875e120c1db868901fd010607a80fd04be169c1d98adb04d500de2a6854f047a169c24883b710e60ecc07f40178b12010400b828d00d9005e2c48041001f01bc44d814d08ee00442b18b870d721afc2e485ab002e003c01b40418b120f6c0e081c70806137c3ee804112fd100e0e98bb887b7100c0228627029a01e422383db1409111e248855d0a9e11ec13580e301e603b4024802487b716240228ef10c4e06840a683db083a2df40d6848308ee181416b80110ad621cc2c880ff0d72198415a834d0d120e3c1d2879e887b134c3ee44398872274c2df84c506fe133a21cc5c113a5100e44d84770022024c4e943db808a053421c88b51399024e2ab8092877f039c2088608868f158c495428d80de137a070c3f31fa218146b140c1962a3c340e88ea9047d011623b8903018203840228347051a0efa060c477120603842c4834701820efe23b8589008a01bc1a380e10fa616ec3eb87cb002215ac1ed434782960112070c04508ee00442c48571049a03843e0806f0c360d1c7b985bb0f7a1ed43d8837d0532144a1a3c0e1049a11dc2c4891b08ee03841268589008a01bc2b880110b221b042f885bb0f7a395c3da428d9b6e35c2070c04502960012054c37b068d003e007827d051221dc054887b01c221c2007c7c1001e0a3407083be830f061c366439f873e2462146c84d04fe2392007c00f10a5061e21e88590a06242a022c045030e0a343e643db8b222cac463428d830e11dc00886ff0fae1f2c3d7828b09f6111a0c3c04507b611dc0088571049a1bf43db81870b7613dc14685250806112a292c7c10dca1b8c15485910d7e1adc2e48d870a490a362b8828d01d2112e0a685e2830f011423b824d0f6e1bf43da83db00223bdc3df87c108960a343ca8bb9029a0a3c0c38e508897093420284770f8213ec00889d285e70ffc408418788ee3f82022c5bd07b611dc0088045096e178c0c38ef715261bd41a7849f05e61dac7e38441049a1f3a0c3c5bd008a11dc25b85e3030e1f643d787cb0dfe13fc1458330830f16243ee82d708ee00442b8824d0b221ed43e181870d721afc27f860f0b920d1c225852a8bc73fa43de40458b7a11dc02284b7944209342f14045802217bc12684b70f9601143cb45ef88ee1e5423b801110ae1bf414689d2887b13fc280884c859f1e8440182cf0e1102be21e80af0f3a1ea2057c2cf015d178e20387d28b7b05341ed45bb8fb209343e145578aae0ad41478e288a8f101c2a3872505121ce22a3c28d0a8d155e3e0828b0e521f022a3c28b10a5147620388a487b711dc48143cd91ea09441e6411982320bb41ed44f581d603fa269c6f515d5131e0c5816903a62672259c4fd103111de3588476895f1df44e1819b13110bee17d852d00bd127e2068ac689331c5440780650f59125e05e80c9004912563d08e4f0f3d11de000800486a322ac45883f5118505c63cc87e90ec61c02006c00d044205c41a843ed87da1e6a1f3c3e7113a13fc467442b886e192216ac42b0ede0a044da415182a20b5430344539e960ea2225c1df1ddd1116221864288570a1c13d875e87cf140c2808a4a846f01cc11b40b98ac616b44a585e30bce150c2b680b8869703d411f40b9874e1dd452c80b9137d0c3628186cc860f0c1c186888e813f027c315430d860e0d2a044c08917d50bfe25782ff18360c3468e42ff86320bfc60e421f88560f9c10f442b9a3a306c1858d2287d30b9c43243e7862e0bf460e43d5873a3d121b4cd3b1a5e0c3461343659cda39e21adc499092e337208cc1190532250c4d4434b850e1cb218fc41b04d10c3e39086bc860f0a34142876e854334c467b84eb1a7109566998c23060e34aa10fcc23040f0c0469541e79162230c436857b084d06161be8ae2800301640a380008147369430e40458a06)) (q (ReplayFast.packedGroup 6 0x109e27e884486db15cc31d4367971a2b8a14fc29f000e247441d87bd0f4a1404144833f1042003e07387bd0f4a0a2400a89d307e610140528609102a2af4007433f802a0ffc4e943318ade15b453d429f867e147c14f8a790a020cc21abc50906c50cfe14f8407002a0dfc19f85011bae10fc3d1433f853e0cfc198824711f50cfe14f8015080e0dfc4b68dd6853f001c3e287ad0a020a242b3837f053e20742008641087e20ca14fc7ad051214042b3837f0452095e0f8882884530fec4f9408d86fe0a7a003c007011a26ac41c408d800e0d5c4d5836b1bee209c40d883f00d3100422081b3067d001e0468589045201a41b583570cea1e942808007106901a66fb8068810f10fc1a5406986ae0dfc046836b010e01a42808256810f10041fd881080d301a41b38285084e1344043836c884f0dfc6bd8ea10d550d9e1bf825784ae1e82034c5eb00d1095e3d3811188820d2a003c50b0ae613441b3856506ca190c5a985ab0702044437886f304ae001c3144367922627bc2b383668697116457d8e7e80d30dfc03484d10b860d2a034c4270b8601a44d7442786ca0d2e0418640853f13441b2408d86d626ac0a38df70b022ddc6fe829f19460d2c147808c8697072c1a5408d82ca051404386c71b0e0e940468b5286970d2c6fe4145828a140427c87a8841b0b74172820c880729c45438b0515490f6e46188b1160a22aa1ecc83b103a2c1441443d38f2202d453843cd94da02d43c743cb97923dc21d9c0b510390ebe45580b50e590eb62e6865e8757165c07882011c5a1a1a1b3c28306cd0e962b985751045030e061827b05061ec21b6c83510460db440b43a184f609f447f41118d4a1b64088439f87ee3f4a14fc209053e38221ccc39910b609fc4764399851209f443f43718af2238a1b6c3f51dd50d9e2b9850b0b260f645a943658a162d5a088c50b02210d1e39d865e84eb0de413a433f88020e442208e00822304446fd430d9ad20f2c55342f380e6016a0c1c79f0f46060c37d42c9892a1e7c05a86fa855f101417941f983f222a426342798f4239043d2427184a21f0c6bd879484d739a43e0418187a6060444c425f90e603fa124c33f085a1cc40c5862283df07bc651424596ba393c40f423d9d821f0211ccb870d6e361c2b58aed16ea0d9a10ccd2d0946339a0abc61702ad078e1bf845e834311043bb41878042045a09ec13d10b9060e05a816f8be62e1a099c02111cd03ee24080fa825705e423840db82f21d6a069c3990fc1030629e891c815311e413c40918bae203a024c0f70e6901162ba8426808320946638818802f142c38e400b88ee003c0058ef7002e175c2c48479091a124402280110ad6012471082df008208341b181e300aa28ec1ff8b870d7e172406d858f129501561d684b511110126022800f001611dc2eb858908f2124416b8011150a10145468b8701ce1ae436088730cc217c41d580b101fe1044514891c808311e424882df1c42167406980c0802f11dc00780450016010477b889b0b1207dc008804900aa101c1ff891d1476005c2fb405586e2274a024c045001e002c02084770b123bdc2eb84790022158c5c58a3b07fe2e1c35f86bb0b920d8c28f80db030e09440484041801e002c23b858906c6175c77b889b00820044024856b12961d7402a404180163bdc007847700222d8c44d8a85080a2a142b1894b0d9a150c33180411d26174a005c589001605bc054800b0b1201bc3ee40a98152002c00784770093052402440a98b12003c0c1800b026601bc23b81e305ae00444e98b870d720684307866103be0abc09581c710c6018405441a18d721afc33085c90256149c2958365195613020c1c149001504ce23b800f02660b5c0058011029216cc024894b0ada0684753891482df10d403784df158904ae1cf8251043102464f3830d1119002e23b800f00160114036812b012200440b38589123a14f43b541679ade094428e412b808a002c036800f08ee00440b784d502ce02444a580910b12164435f83630bbe13ec2e9812a82df3914005416787fe28ea099c7df111504ae27d836d030501b6206806c806f10b45a2400b88ee003c542800b14760e442c48363079a01140088563170e1ae435b86610d2e361c02081331c62174a005c03708ee003c02280110b1208e426a800b03c6274c0b78048801704ac00581668473011410489cc83c7186c12881e30a0e28620f1c4ff09f227920d0c5630b561ae47f98590830727fc27d89dc82df0efc0f141418eda389a005c2390016074c0e681c08267168439e84d50df21392048c56f0ada23bc0c14041874a0e9c4c780b505b21d8201bc01108ee003c01b8041009316245034037806e0a3c007847716c60044024889b13a602442c6889b0ac62d4a048c40506c9012601b800f08ee2d8c02280110b1201242b583cd012212440eb855d0a9e28ec1b1894b0a923fd2048c477008a003c01b804900220b5c0484049877e12446d283a1039a1a7c76d4037806e003c022847700221624248804902663f44020c56b0b221ae45b18589123a2a1402080e88267157455d4049806e12442a78045009203cc4744049808a00dc24880790266012405883bf001e11dc0088a85198e28ea099c045006e1244070c54f13f623a201bc037001e053a01bc47705ae003c02280111746) (ReplayFast.packedGroup 6 0x11e42c28489041a07e40c14067804e11e42c280071c42016c0b9820b031603ec0e98240806f009c033841101ce0efc01b81330cce097c0b44067804e2d2c0578171000e0694176857900ce06241fb839100fa133400a80e10e2a1f1416b80b51722197c33583d101ae1b4c0b582970fda029455c407d804e2d2c05781a500ce01f40c440a587ee10bc048807905b2187a03ec3f7004e2d2c05781710af20d8c72186910bda283c03c406389a20fdc0314067804e2d2c057842d009205c40d282ed15ea0bdc15f40638a160e4417685791766362c32386650cbe11241c085d90bbe361c335832500fa37ec73b83d0804f001c031802701ce0a8c24589e902ca019c2c380cb036a02446db80a50311018e07a8067000e059401381471b6e062406180e70b0e0514178806281870244052c91d042e01e2033cdf7004d018e1ce845107e1009e097802708f2122c2c2818d126d009e0da81ef123a04bc0b2800709ae018c0338091070e009c0c4841d1211009e0528435018e009a033c007025e135c0318165071a2cca031c1b503de247409784d701260dfc0b3800702ca047c0d182d7091221cc0f88091070e13fc19a82471796018c61e80c7165a019c1638eed01862e0a123c6c9083907c6244812c83df0dac097c1b5000e059407a89e901c204bc0f78171034a05b4176806f123a02441bc8093070e13446a841ef886e269c06540e18926122c0bd80e0825f2eb407ac165051a16042cb800702ca03d40eb8581025e15640ad85c681eb0594146800702ca16042cb858101ea08fc12181d103961a6a0dac14702c9069651d88288343181412f4189950a207203cc0791065060e16e802501c6028412f418181c62a2a0b3c91d02ce0fec41441719cde2102049c093108d05a6530849082cb02bc0a740cb85ba083417280ca82a30ee416f84be828b11e40738e250bf1018e1c3800b061a325c0318cd881e710fc0d040e993d200940bd81888197288c01240af83de001a052c47d02e61242044c55b1c42360a03bcad51bda2d72036c3a11d7223b2020c44106fe0d2a003c00700821624036841101ce02941df800b006218cc0998077092201bc044406d80821624036806f019601040578b6314f2175c281833f147502be03680410b1201bc0368007070a02ba036c007029201b203cc7f504a21eea036c0cb16c601040498a3b07fe29e4280801513a5016e216841707f2360c16f83b88083001c0a480cb16c6001c5a587ad0e2a010402d8411014a3bdc0fb81e1108e01b4018cef701ce1f745df82e5041a22240c584b50061016e020843d0082032c0038b4b0e2a1eb45b181f703c2211c02d806d81220194280837b00f22bcc19587e7170a05ac266858a80b7032c0038b4b0f5a211c28081e103ee20a4020847916c610bc03687dd091605ac70b8e5d099a03a41bb852b0d4a182c6a081b5103a018419d805a81d319340a8406d85ae0b841cf881c8083001c02085870822039c052806d11d210e2044ce7d04bd01de07381688083032c0038b4b0e2a1eb4020807706ee0e140488065011204d41c4881c811311ac1c28079009208c46d54077800e032c5a5804110521c543d680af00f202440328077039a072c11f899d01ea03cc07682f701122f041fb881c80ef2d2c38a853b099a0d8c03b88290f8a2104721873f0d1502be217835d18e20cea020c7ad16c607dc0f088470a02137c020837708aa0d9a020c7ad108e14045b184df00821c545b18755015e05b409a881d1b5a0b5c43985ad0c3a179c1f98dd317222492065c14d000d02be0398019007e0622020c7c51082211c407856700810176204805c810b10b4311404189a2142c042401789a2005a007c50f09fa190a003c00704ae010448e80af0f4a20dc27e800e815f095c02080cb053e02bc41c40cb87fe2082057c43d106a10f419880150b221adc3358821141e20aa049c7fd04a21f0a020c0930082095c00a80070ad602bc0378b6306c607c454280e909fa29e2057c257002a101c5c386b9012601042c38563000e371403781650b5602bc0208257002a101c2c38dc50126001c03781f1084e158c5c386b902ca16ac35b8d87019605143e084fd1c8e36d44284145970e1ae42b1818302e213f441783930e21032e5c386b90ac6032c3e0884f0ec61cda065c4b30305024e12b8407002a0a7c5c386bf0b92024c13887fc8127095c00a8407170e1ae40208563048e23ec0a285aa8083095c2038015088e10f42b585910d7e1adc2ef8d870cd6010451d8e6f0dd20bb4220828f03020692020c00701961074223806f087a095c20380150126158c2b585910d7205942d586b71b0e01040b582f30cc2158c164817109fa07f440c882509761c42020c44d0ad6164435b8d870d72198402082f38f8224bc27e8e4717750106164896d09fa336c10d80408197095c00a8407088e15ac2c886b9000e01bc2b1809302ca252c0578447000e01bc17083450252032c70b833b05e5111e14f8257080e020400a847e84af095c003883a887b16147af84d71dee24dc0238cd0887304cc248866704bd109e7af8ef705ca083424489b102fd0e4e05a89cf0849095e00382570f8901b620680a500d9095e14f8007108e1eb40378715072610041fd825710390e4e4198439103a0e4c21389488873095c14485671dd6)))) (q (q (q (ReplayFast.packedGroup 6 0x1eb2055cfa31b79026e27e819303fe03ba027c50b0a1220f201dce5d091900ce6ce80d48027092c3db40099b1a000e2aa8e2500e238ec2ce8009091a21f4245816b02f20b5c0098ec714ae0d4c71e853b05360cd40d38523060a0c6c15f834d0cde000c52e89c90f021b54496401380ae069c171832706921284182833480131694038833d034600240e88013036e12240dd81d303aa0d7c1b083271b920ddc72e84a11ce20a740f2829b0462108c1b98033046a00ea009c00900e238ec373855509220b7443981e50026071c19d84e6802716740e88261009e068c52b83530372004c19a829b0136076c211409b8a0a148409f85371e7a20c2004c5550012071424881c114ae014a004c5a50aaa153403884890012070c1af83610a62073c6e48e5d08460afc0e581e504ca073413084cb0356128c131815880131224038833d0346026c7198e5d1b46004c14e81e504ca0cb41c181db03ae0aec0aa800904c2195427581568137169424483591b9238f428a407180e210dc06080ad16662d9416e80ab027204b40748113013502ae06080ad16660b7405d80aa8183031406e40ad815a01c42e3842b1b42004c6cd40ad828e01c421b802105ba11ec49884911b920b4472e85a7029216742a68e15023a368c19c89350706165c06040ab81d204b2053c8bb0b4d028e2bb82991ef900be0a9802f01563bdc05380ad0146124a056c4dd028a02b4110800104060804153896300cf095408c8066828b124417d847b0b7102ae017800102a611bc21880ab1e5a39740bc817d028a0c1c12c84d702c2080c03c416188620004183822300b601e20a9c02f08de16940558f2d001639740be8259090a000424482fb00fe099c0024031840618aa017cf2d0062002c72e80ab005e011c2448258805f3cb423784310062002c72e80ab005e0bec03f8dcb02a614bc2c481db056a06220a9c02f0a5e002c774840509de076c15a80070b8900c656e8030828b12740a28da5091218720a2c02f028a0bea018c7c5015604d423784311e5a059416b8f5f02ce00c41e6814d16ce054c05a82d90ee5054e512898107a500c605581611e5a02ac237816502ce0b5c7af80310862141416c8773148a0a2c0a986690d262d7417e8315149211cc2b984a482cf297c16c8a3682cb00c423784310156059c0b28a5f0f0602d40a986690752114c1c78f2f029a3b920b3c14d16cd0596055803108de10c40b28161016a1c520b2c1530cd2176c0b0c007029a3ada0a9c16b0bea087400381fb0fb5051656b807e806300c409bc14d01c504ce220863d097104be00387ce823f20a412687b882330c741858d2881f7094c0f640f5875e216a079c3cb17921d02078c1470e1903be14c8152805b00b4602831d0606300a074c17b02e60092073c17901c7001c482409191b6235404888d681c307ac43640cb82c20bba061c7b904961f3a05cc3371b420b4a057c299008902963ff82930fd9027e422884108c638aa049c007000902461fa808f88822bfc25c4085872e0b7c173871a80ff12c417b407d857a329c1e28ca480cf30741818c2080b70d0431540558b3a0a9c009832703560464250403189ba2b7a013c2e10925005614580f2800f005465a8006802b001c00a802700b63d7c26b8055026e073429d850d0761009e0188027000e016c0fb80150b0a380c02a8ed100ce16141008f35048203bc6ec823a80cf1ac406681f71cba075c14d86a303c203c4157834c80ab0054003820100622844076807e802b001c7018014806f03b411f4015800e016c01b80310162000403380550ac600542b582af00fa164435c86611c9e0b3a03ec30f0852274a02ac067000e000402d803700aa0c1c02e4067917a001a01bc031000e00dc0be817500aa016c05e849710c20b7426f8237000e00c402d8055019a019c000856b002a02c41008fd10b221ae436086610be2027c0ca80b9048a206427e827880cf001c02a8031006e05d40be80cd000202c402d80bd092e218416e84df00ce3b641ec4067837a08dc18383db1fa2100c03384fd083d01e640e87ff0fda21043d68a9f10890176499805c80cf29b45338a5513820dc202ec80f103a20a43d683911325016e0bc86b080ab001c0188581075500de3588006806337fc00340278002001e013814900b600dc00380270062019c26b802700b6104400380af169600dc01880e700ce01540d08189099a024403c809300ba2d9c264840502de02c4530406781ce104423c82490342122a02ec37b09fe009c5a580af099a015409a835716ad0156042820b00a900c6073841108f22d2c02e8e250062298430685f880b7009c5a580af006e001c0d280671dee135c0b9817b12ba016c04881890bca197c1b186710d3201e2033c027169602bc0d280370126019c0c4839107ee11e4003807d177e122c0bd80a501222b04174808f1dda1352052c027169602bc23c800709160b5c2ba85851192083407480e300f2090c2218cab051e0eb203ec027169602bc0d280370126019c0c4839107ee133403e809105b2023c5468b6680fb01f401380370b3a08246c78a1080fb009c5a580af034a00dc049806703120e441fb84d5011e02440138b4b015e069401b806703120fdc23c8585000e10bc7128057014a0d340c08dab00fa193402f40a588ca169c1eb807880fb) (ReplayFast.packedGroup 6 0x165c2a980b104461ef422083f5072202042cb8569012206cc1e7409181ae18ec147823313d62c22040cad71bfa2b740488137028e020405a87490ea20534053874a8103051c0408dfd024e1d1a09bc08101223e8c6fe8979016a051c3a640818122159c56e80b10b2e15447d18ad71bfa22cc1fe867d010226143a6896b133e26544c6828b09fe0df40d840818b2e15440588dfd0cfa0ff4459809115ba15a42cd8ad70fa6159c09b89870ea225bc040899105160e546cc89a0826f133400a80d912c90056285856709fe0df41b280151bb5024656e85970aa602c4111859b099a15a42a88fa315ae37f446e88df0a1602441fe867d0f7a234c4978900812302c4093809082630364096c14d0f7904ae27f8dea8123165c2a982231f46166c56b8dfd0e5e23740a584dd11be142c04841278b2e154c05882231f462b5c6fe812711aa235c46e814d00d21ef2093cdfd0b363e8c56b80b512e625e40a68119902a137406c897c8203001c3e940178ace3f3c5bb8a471f461d2c2a884dd132a0a2c5fb899912d2005c5a7850109fe219c16d896881bb110422e84b881b30fec02040d1887e16da064c115025502f61bb843b095102ce2be84d90b31029e1fa8040801f00c400384190882003c26e83f3016619840538bb305ae3a2a053c3f30f9a172c3f8400f89ba0fcc0008de5088215d400787bf05da10642ca87b70a9e21d46c5400f8ace15d42208de509ba0fcc20c8595145e153c059848b0cc20b5c6e988170f3e0a240078818806300cc3e180c90e260a2c01888390ace049c4238df7104e029c5bb854d0d3a034405e8eea81a300cc3e18127108e00c441c8df707f6209a064c0330f86051c08c403d807a211a05ecbf5108500f6019803c814f37dc413881b006220e401987c3014e1c4c05a8b04814f206c6fb8827072200c401987c30ace20e42ba812d097a203436f86770972210c31b87eb0b5a07f4270854a806700c441c80a7108e03643f58de9103637c405e80c90406167400087fd01a2001c3ec86cf00660f54087882681b300c441c80010ffa001c3ec829103fe037405880cd10361594080880d044a0362080c40114520b645db40338066217a06ec0a7108e089c111855316ee206c2b280070fb207fc00087fd052208546be80d98f5619e442140d1814e211c06c80d10446157c2a040d9806220e400087fd103615942008df313c21fac13d8a650062203441c88d902f21eaa053c0d900021ff2018c14d000e1ff43ec8031049e211a018c0070fb205343fe8295014e20c43f5840f104e177408080dd00621f0a096c2d904e9049e0038ec4824b001c353411d800e19ea08cc0071ce5044e01e893c81fb0a0446240ef89f60d0a053c83102921c4c08280070fb2103c053882681bb001c0a68e7281b3001c6b640d583be13fc0c240bb800e178a05cc0070fa613a43de40a78532177204fc1f51409024e284813280bf017c1ef8af080f30854071405394ea123201bc001012500be28787c0803b053402984d7003a029c235846908c200bc29b81cb039210c4216809f017605e40e680b9032a01e400280371bfd02ee0a6809f01c502e6139827704223652053c14d00a6007426b809f014e14c42968007120a36f40bc8ab902be0a9c0ee40a7803a027c073801d00a6027c0378e8f09ae397424485a70a2a2b94171405380a611b42f4405380a6119c2f440539e5a029c05c8dab0176076c0298534814f00bc299409f89ba027c236859a813f13742f4401d803a0a9426e86b2803b053409b8477000e36e44b182a7013e007407e81ab0e55027e0038137029a36e415380ba803b04dc0a68477000e36e415381491dee035423780a7087600747d2809e81ab04dc0a684771b72052416a842f085a118411082270abe154c076813d07d60172053c225014d030623d849081770e1423580a6815b00040038a96815715cc007409790820bb4414408b89ba038a03acf4f0dba0cba039c59501c5015e0e48bcc809f001c3ed404387ea1594775403d800e16ea011c03d00462a5c5ce86c3004600f454b804301ee308a021c023007e00f454b8ce3009e010c682404f807a2a5c0588023007e077c07686cb040a32bc66087c906ea1bfc27682b11b7618fc2ea85fb0d520492021c08b01da1b2c65780d9198100f60118daf068237c2011c2a70046080c75e8df103a602f42ce814f1e46169a01cc04f033100d63df87f904961f52011c02303a6073402b8035007202b2011c0e3054e074c0e68023007a010c00c80aa80870a9c2ce807300ea01c40214075839a01cc15381d3038616740ad807480e70a9c0e981cd004605fc05d81ad119601ca01ec03d018205fc04b80ba818316740e18131069e010e6c6814e807b010c01e80ad837e0372055cad709e9008e00f801b007e038c1538ad709ea165c2cd85510a9e067c011814f0cb60352011c0230036049c328403f83ae00fc05582690156072c0e880ad13ee070405d40ad952e030405640dd835a02ea060c1d1153502ee3ca879704961e6a056c03f1f46063a055c0ab007f074448281d7128a2a5c05d815d1cba0764611803f02ee332c002884500420a8463682cb040e348a01fc1d1120a075c4a28a970176072c6828cf7173a02b40d48c79007e195a05dc90503a2075c4a28a97039627dc0e080ad87da)) (q (ReplayFast.packedGroup 6 0x143c1978d8904561e5c3b186fe804b11e477b84d71ebe385c3a78053013200ec01281a702ba036405386310585036670b874f004a057423c88bf056e160c17580fb05720f8412f40cb8b1200dc071814d096d030621f800c80d315840b18a691f6e084c0658a7c801b01a43fa8147001901a6034800d0232033c40989e11be615940bc80c080d301a43dd40c18f461f8c5b4882e810314243e0406984960462006c119001a092c3fa808100d220ca040c0ff001b00343dd4069802a106c4158df7010203040078e8714ee01a454a40c1905637dc743881f01b220b2040cdf7023e29340078e8714ba036452c40618aea0f1c2da400d81be05e400680df01b60184040802915390206030800f0065018606f817908ea037c0038001010203040308812818313fc4024081899a13446ef882c80c3159406085ab0db2037c073808100c228c44b38bd513bd01862b2837b05b2245c5c181df00c22cba073c0db1065037e000800701be036c06088330f4600cc3e887f50a0215dc14a8127102615945a98509105d037e06d800f1065036e00080071129030606087f5050e1c2a060c0010e160a2c3dd40058002001c00287fe8033001c00087ff0032137a04fc9d90a12275a039c22d09b5018e08687bc80af06740b98e1e808f002c2d7808a8053002c2d74019800a0aa40714005803a1f6c002811510661c5414a883b087e066c06087ed1bd22ad2002c5af0552003c00380050ffe00642b2800f00de001c0028307108221143ed8f5b0f59006600380051bc6003c40e800f000e0014420857300de0c1c50d875500320bd47d282a712c604dc5a98ba116b2126c5ca4019840618ac007806f003a1d54066804b06420e6c00c8a0500ae0734031400f805207cc0074029800e003c26e8bb51bca17a41bb81cf15ba106417b812b1bc6073400e804705fe0da416b8028808f146400e84dd176a2b7402382950265011e04f87f6801f003c26e801d0b2a154c75e8001029d003e26e81e909ba007428c8007017201cc2cd800f0afe011c3f9824b02650306420836d1075027e00787f2808f007428c81310f79002e26e800301ce002c0a180468117000c07140478006022a005c00b008e137400180e3009e1ffc5978b791b72077c0c881070fd9011e02384dd0006038c06486f4808f13740018bab01c5000e5dc81d3013e045402381f50386000c1aa8a270a6d027e0fa81c3003a037c04f800306a9003606d80c107d20032095ce5d025500a6014813786b60862099c01d0a321f3c00787d28263003c3dc40c185be0302095c873092502260448151077504361bf810c824f2ddc0668af6823f106400a4119800e1f4207fc007049a1f4207dc583174d03c61d987c481af001c63940a7823e04ba048c37d0125023e2b285a280cb24343a0806510b502362a68555034e083c00884c30666108a041c4f90b5502060bc82c080c73f5c0c38276808f07d413640198032011c6a2811680a32c3c0388f86805b045c6e74021869a09741e482be802f15e42bd87d4802b166c26e800115ae005c00a87b8802f00c40108131002b166c26e803100a20b5c2b38021002a165c2a8859b15ae37f4016814d028e0204145806317ee005c06c808d09fe2592031c063130625cc1bf84011941018e031811881031d2406c874a805b0144439859b00a2051c56b8fa30cba12240a685190b2e153404085a7005a284c13780fb038e08ac15980668103166c56b80210a16159c10a84cd0b2e15a41e080810a021e9406c87a081032d4c2d58b7a80a3165c2a780210a32142c0288e5d092101467d18ad70102166c56b807f00a1020617b80811ab235341808c44810302046a1830b1865020617e8317187500867d18021106a166c7d184dd107e2b5c7d1882306fe166c7d184dd07f600e4099402d938e0e1a010c5970042153457a402180423e8c2cd84dd107d00867d1802109fe202429f85968043052c01080151f462b5c40b8823005a0a2c387402d87ee194a010c0011f461efa00ac0150b2e154c05882231f4600840408915005a0fdc56e814d0f7a09ac04740818042051c00a8fa30b9e205a010c59b09ba00547d180b10b2e15441fe867d0aa6088c01087bd1252241c49c8fab0f8100862cb8551016219f41fe88b3002a3e8c01087850ee21dfc3c68fab0f15008614585670162165c2a880151f460ff456b80830cfa00b40108a43152a0e546cc8aa88043165c2a880b10cfa00547d182c5002a3e8c05885970aa20ff456b8083077a19f4040859b099a15a46fe8e99051e0a6415a81df10e62b8c27a80ff003e00640108c6b13720df43f2402d802a165c2a980b1044615447d18ad71242159c0168a5111660ff433e877b14f628ac041828b15ba2a0c1be812a805b165c2a980b104462b5c7d18015124202d40a3877a802b2b7456b8fa30162165c2a8859b0aa6088c048801510220ef432e83fd0cfa0e1c24488730f72086c01640158122166c00a814d102a036426e8030802b005405885970aa219f41fe8553044615a42cd84dd0062142c06c87bd100e20ac2b3828b09fe111200ac1470122165c2a980b10446166c26685690aa22b5c38383fd0cfa1c3437e8705002a2b740184091829a2b5c04880a70b2e154c05882230f71029e05a809115ae051c3844091812202d403480f08123) (ReplayFast.packedGroup 6 0x1bc0ac8af9000e038203dc07900d2029c27e806f00f6000c0a480ff028606940ac800d0882000406d80f509562c1c271834680f701a405384fd004a03fc0a181a5027e11042e581c080d301a400e803c80f301a401840659766192c03240338a3201c4026814b006501a627c80a680cb0bb4268832280a7001c095404d827a13fc0b1404b80620dec083403b837a0582017c00b0fe1009603c89b701b500160848025003a0014005821501e2002c065800d02a2100403b402d89fa014a012c031000e00147ee80a70a1213e4012857701ad0096002821501e6159c321814d01820542002c0db0002036c0028025032a06340fb81a30406029c0c2818b0a2e2e3c3638d870ba22cda012c0db0b3a080c6cf82b6800b167406d8203000a21a477b84790c5a3672002c00501b500463de837f0225002e008802d081a127c173800b091a02a4367400b805e004424f82e7001a10346db802d08162d84566800b03260e1c012817304be039408b8451162e33146b084211ab5009601780250022127c1738db7005a102c5b08acd0016064c1c38b7d191600ec000874f02fe007c08d81610242331201dc18d03ee3452017c011009a169424f800b08160e5c017803b036a068c2c1872707d2342a01dc011093e121c16f82e7009a1694206800b0816001c1cb81b50346160c034402f8022127c16f840d00162d84205839701d206d407281a30b0613ca012c011009a127c16f82e70b4a102c206802d16c22b340058193070e0e5c64c8c9706123254017802504bd00be206802d091a02a44bd402d80220134008802d0912127a016c40b001600bc01687dc805f102c0088acd020d00b6241803b099a00bc2058011001a002c5b08007005a045409e84df0336160c0428130805b0b5c205801100962d84566800b032613fc01687bd0ace0a2c09b8ae303be071a016c40b0022012c006843516c22b340058193070e00b406d81c70ace0a2c06a402d81e60194016403b881600440068435099a2d84566800b0326057c0ad87dd05ae03bc053402f8816002c3ee8011086a2b3437a402d83621862005c011005e002c205806f159a00ec24482d716c233ec016403b8022127a017c01116c22b344e24011805e004405f803b05be03a40178e5d005e004401d8489019a0e5c2058db713460b7c03d80991dae2f4c206808d056e068c0da819f17da323418582f5190d01ee205807b0006268c04d407b881601ea017c40b005e03b42068609091a002c094809b803a004401d82d71b6e0334016402f8252102c017807b819a038a017c0ed081a00bc659814d08a100be205814d03260e1c1cb802f066a0adc2288011007610346d28ed4805f0044439803a805b06840db401181da001c20583b50c1200441db848b092216941cb84df0b0602dc05084ac80230edc2458491086a002c008801f019a285200fc01f005900461db8f5f0922068c21a84330916002c0b580b1002205d403d80a7030611cc01785670c4a061a008c011142900be053815501ce055c017809a830f08740fd80d680db01b40de8186826f06e40b140c9826e13fc0984033820e140c27f80e30066032406f416783561ef2084c67700de16740e286af001a3dcc06581bf037a0644000819302120a240a88565080210fc320410982ce246c08487bc838b036400380d7049637cc06d41ab8356044a0e1c00101b507060038118828b050c1bf8144821310fc16c8108837f037c0dec9b701b6051c03c41b18652029a077c0ef1b7e06c2078c0f102c106ee20d801483732e140a141b7820e037c06d8e5b02c106d62688030836711041fd845a836313e45904047801e011a01fc007007d02de2c180b6813709fc04d41ad801e01ba0d5c37d02cd01962b3806515f902ee05d818280871f3402187d28117003c04541a983fa07ec0954019887e13c2008c0110031027e008809e800b004400241a7802212ba0d2c01106a10196008806481e30044078405180220142027c011009d03d600880f4812f004404b40e1802203820d1c0111081029600880a483430044559419f8022126202ec01100b901b6008806c833b00441cc40f3802203ca0ccc01105a90656008830683270044186419180220f9a0c7c01103cd01ee008807a831b00440f0418b80220cca0c4c01112c5061e0088d6a830b00447c3418380223e920c0c0111ecd05f60088a8882f700444c441798022270a0bbc011150105c6008892482df004450e4169802225c20b3c011121905960088a2c82c7004451f416180221c520afc0110ee50576008878882b700443c9415980221cb20abc01111d9055600888e082a700444b04151802220ea0a4c0111155051600888ce82870044461413f8022223a09ec011154d04e6008899a826f00444dd4133802221fa098c01113b104ae008894e82330044436411580222692086c0110fd9041e008880e81ff004445840fb802220a2073c01110b5037e00887ac81b700443e240d980221ffa06bc0110fb5032e008881c817700440018b0e814f0044422405f8102044a008c0070021014e6cb82ab0c8500ee20686b4806f106c21684a90092017a012c0e507ca37e2008c011006e08f401b858901c6032c01282390061009601b823d019616242b580110b221adc6c386bf0bbe1ae42b1808b003a01bc05d802501ae))) (q (q (ReplayFast.packedGroup 6 0x2c3dc400f8006003c00b87bd0016005403187b904d6037200bc015002d008e2168048802f00240018b4b001610b402480550b4d005600a8003001e186a00ac003001e15f426c85990016106400487bd070e018c3dc83fb179627cc0cb814101221f02009c0130f9900260018147001200541f980291bee06ec00b88210e12204405a8022802f000c014801f002a0fcc00b8025102e010401940258006005c00f8147001200541f9802d160e38d400780250e1e0444018402d8006005c00a83f3005a00ce0078030805b198434181e2804f19ac6c3844100a1005e00180170af600a40dd801f002a0fcc41a8027102a0bb41c883a70cbe361c33583d1001e08b46fd8030802f000c0dd8101000600b400f8147001200541f98029000e1f343ea86ff002e11041768d651c6900b60018df7025d009e0a68147001200a44934025829a0024014803106fe249a004c003000206ec3de80090f6a0de401280290f6e00b43dc801507e6003c743803100ca1efa012c009000200a45054009828e007c001802d002a0fcc0008033004e00243de800d00720094411403980060dfc00a83f30002024c3e04027800600cc016801507e600040078009124624e43de85790882003428880268067000401487b70006003c2b2802d000200c43df87b90f2a0f042808b11025900b66fb8002805706d43df4029823e000a000c007000637dc000402380ee0032000c0230001007e743800280030004075809d1651000600180010052007c015802d007e016407c82271b7a072c0ec8de5071a00c401c803300761a34748403b9a06349c2908d208073309c6098521184100ce18c8301062634d425a8d28805b000400f83f3029e031453089e0805700b400f8029089e00ac658402d803e00a4019802d0066007c1028b3f174a00ae015800c8067000c00f81270066113c5d283c71022100441040338f9e1f4c1fa87cc805b1f4c58087ce80470004019401f8052000c0008007005a103c20d88b7161a154c2be801f00b20a9c0078489043e01fc11180390046309c18b8d268067007c153402d863e000a015c443087e2082014c01f015900961bf8086803f37c4101805a803b136400140198006005421a842d029d00460078002800b36cc001c0050006038a002c011019e0012008c005000637a408680a5001a001400580fb0d8a0582001c14d004a00140058003000e00740068029002205c40bb817d02f6069c2b3827d0146007c280807101fd00460148005001600340c080071172000c01280110ace09f40158019027a04e414c851b0d8a1b640ae80330b5500661fd8019022a0dfc04980a680330fec00c40118f7a055400883fb1ccd00ae00e8007004a0674014800d0006159c015813d0272050c28082991ba900ae0d48567072a0014005818111720fec015802d014d00ae002800b01c205140c74029800a002c00e800302621f940bc837f013e037200fc0050016064c02680c9005213fc0be801f022900a6002800b02ca05a400fc3fb015d007600e8ec90009007600f8025003a00a406d401f8176029c01280db000e000c0188567000a002c45c85090c860604006401d800600c40018185000a00ac0128109003a0f7400f8a15068900ae0128109000600ec2b3816700be00aa01dc0f30b561b64002800b02a203ec29c80a680570014005817101ba1ef2001c01d000a0dbc001802500de03cc0154029851600ea00ec01d0006001400584df02da00a2015c0050016036c06f80fb020e05440d085670a0608a2013c2ed1cc500760128027003a068c002800b035a03cc00680a70302036c06f85670155009e002800b09be00f4013802b094e1974247403d800a002c0128e1705f2137c014c0290057068c0da84df000a002c04b804b07163542014c755000900960358005804a070c01e810d000a0a2c0158160800b011c0a8800d0ace00a42d586d90b261784363843f014e0014284802901a216c42d48614807b00f4023c14d004900f613e8567005200f400385ab0db2001409c857705322bb4053403d805605842b3802904fa1b1c33880cb084a0032015c1470049001601e80250062000c01480cb008e0014086806f02c203c4015800c808f00c400e80fb007a036c01280310006037c1448135005205447e88eea807b0004012c047007a036402781610196009405385650a12013c0cc80830db2384c02980290b4617fc1498b530a8a042c082800c804b029c2848047009e032c2b280a7004a065404186a5005200142d685e7031a14a4293831106362ecc07d404f800e04240c48047009e08540368567005201740b781530aee2d4c28480a680bb013c12580d6809f013c084810c809f036406d825b054e0624023802910f206340fb8b7f0c01011e014804f01b2032c02380df050a01a404785ff00e60434002805c80e72f5c0534069835a036402380df050a032c2b2804f005204742d5868300d204340028ed9024a3f44720815080d303f4006405180e61ba2014c05100f200a410a808a80a30034034800500a204cc27e80a680a301e4028801d02c2001c0a8819b01ad00a603c80db0052029c27e80de80a301bc0284069814e13f4034807900f6021404580de810b001c0148119029203fc0a1810f027d01ee000807b014e13f403c800300d2050c07f814901b6) (ReplayFast.packedGroup 5 0x5e000802d004a001400b801b005e0bdc1fd83f70066004c16d80230716019a00bc001005a00942ce800107f60fdc01980130d5e005a00ec01f0f6a092c3e5401380260082007c007001e1e541258796800b0074002402780620dfc0194025804a009a004c009006900ce00480b8800722dc001402f80122a5a016cad7000500ae20d80028053166c001402780121fca010c0090fe1007e00487ee803700241534015801207da007c0090f35002e00480030002002c58680270171002e00a80010036004c0038021001e092c00480030002005400d8013004e02e4254843b116e15f426680070faa002c03a87d68017002400180150002006c009801f000e008420c8019004e02e4076800b006e1a3401288b70afa1f541768cb7009230d442486ff005202c40158d0d055a040c030813b02461b62015c00300120054000801b0026001c01380b9001600dc3468025116e15f43ea82ed039e354c28787d680530024003803f1972353c67782ed045e1f52013c0090002005400d8013000e008422b814e804b001c061401f8006106400c800b000e007c1dd40218006106400c800b018e150400fc39b009213d2007c00f0df9006e0018df70012000c00a801b0002092c14a87b907ee011405c841b116e15f43df82f70049006e00080070f5e000c00f83f70786006c00a80070042106c74382f70faa00961768d4e80430a0c1d18007008613e43eb401f80360024001800700021f3c2078bb501721004001800709b203041a587d4803700cc0014013800e004a00ac0090006007c00a84190fe2104c3f9839107e6004401080250012001c00d895e804b0024003801b0222256a010c00300120054000841b017100560018fa30012005400880070ff21f24018803f0a1633bc6af822b03b634ca00ac0030012000400a857d116e02e41fd8401005e1fca00ac0030012000400a800b081e1fc420080b8802b002400087f307f60fdc3f88015004a02e40048007012a1f2404e8021196d009600480030fe60fdc3f8801907f6001c18582ed0792283445b855107c60eec07b8bf8804308bc1168ceb03ae34a200dc027088218e200bc0030832006416d80890036015a00ac01900161974166400f8016003c00b80150f72000c005841508660fbc02480d3093a0be401085a6802b005400487b2802b00540128030801b110c0064025850e005c0078081000615d4012859f05c2272c01b800d06ee2442012c0290aea00ac01287c0805302cc0014025800613e430980bd0c85005e00587b9002e1ef400781b30d02361c25c826b17b2000a00bc0031bca1ef400a81b30d02361c57084b8802b)) (q (ReplayFast.packedGroup 2 0x6a00ec02500120bb417b803307f611042278d5480370014005800100360044013401b800200b40128007074a002c001855100360fdc009801117ee00c41bd801c8037003400482ed002200c41bd8e7f003a1b6c5fb86111786004a00bc007002200040028009005a009401880170a160bdc17685171ab1) (q (ReplayFast.packedGroup 1 0x24176801d0052000c2a8801f001a14c400a400d801e009401083f7002600641dd83b907c6388c03e800d190a06bc2448cd6804300346aa401f88ce) (ReplayFast.packedGroup 0 0x440018001004e0e3400540038056006c002802d05ee001c00b8001004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29038 : (runProg 6 (evenMask 217) (s29038,get4 s29038 0) p29038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 30] [57] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h63 h64 h76 h80 h84 h87 h94 h100 h103 h109 h114 h117 h118 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s29038 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5138 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u121 Z1265 121),Z5623,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u36 Z2253 36),Z6774,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3489⟩,⟨⟨(R u7 Z315 7),Z5236,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u62 Z1510 62),Z5800,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u121 Z2548 121),Z7017,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3758⟩,⟨⟨Z599,Z5363,Z599,Z599⟩,⟨(R u36 Z1822 36),Z6088,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u62 Z2787 62),Z7683,(R u62 Z2787 62),(R u62 Z2787 62)⟩,(R (R Z4907 u20 20) u84 84)⟩,⟨⟨Z917,(R Z5473 u109 109),Z917,Z917⟩,⟨(R u36 Z2049 36),Z6500,(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R u121 Z3048 121),(R Z5033 u109 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5158 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5712,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2310,Z6851,Z2310,Z2310⟩,Z3547⟩,⟨⟨(R u65 Z421 65),(R Z5269 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u87 Z1581 87),Z5844,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨Z2631,Z7223,Z2631,Z2631⟩,Z3825⟩,⟨⟨Z657,Z5385,Z657,Z657⟩,⟨(R u36 Z1838 36),Z6200,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2888,Z7771,Z2888,Z2888⟩,Z4927⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z5503 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R Z2131 u109 109),Z6593,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u62 Z3192 62),(R (R Z5064 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5185 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1389 u92 92),(R Z5743 u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u63 Z2407 63),Z6878,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3619⟩,⟨⟨Z472,Z5295,Z472,Z472⟩,⟨(R u1 Z1678 1),Z5942,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2660,Z7366,Z2660,Z2660⟩,Z3863⟩,⟨⟨(R u7 Z722 7),Z5421,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1928,Z6280,Z1928,Z1928⟩,⟨(R u57 Z2939 57),Z7801,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4950⟩,⟨⟨(R (R Z1124 u94 94) u118 118),Z5549,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2188 u122 122),Z6656,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3323,(R (R (R Z5084 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨Z247,Z5211,Z247,Z247⟩,⟨Z1459,Z5769,Z1459,Z1459⟩,⟨(R u80 Z2484 80),Z6899,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3708⟩,⟨⟨Z519,Z5325,Z519,Z519⟩,⟨(R u114 Z1755 114),Z6020,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2720,Z7600,Z2720,Z2720⟩,Z3886⟩,⟨⟨(R u65 Z845 65),Z5441,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1976 u118 118),Z6428,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7846,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,Z4980⟩,⟨⟨Z1197,Z5601,Z1197,Z1197⟩,⟨Z2230,Z6715,Z2230,Z2230⟩,Z3384,(R (R Z5106 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5143 u20 20) u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u121 Z1274 121),(R Z5629 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2269,Z6811,Z2269,Z2269⟩,Z3503⟩,⟨⟨(R u7 Z338 7),Z5242,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u62 Z1518 62),Z5814,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u114 Z2602 114),Z7027,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3763⟩,⟨⟨Z620,(R Z5369 u117 117),Z620,Z620⟩,⟨(R u36 Z1826 36),Z6120,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u63 Z2827 63),Z7707,(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R (R Z4912 u20 20) u84 84)⟩,⟨⟨(R Z943 u23 23),Z5479,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z6520,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,Z3071,Z5040⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5163 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1341,Z5718,Z1341,Z1341⟩,⟨(R (R Z2319 u46 46) u61 61),Z6856,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3581⟩,⟨⟨(R u65 Z428 65),Z5274,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1606,(R Z5863 u117 117),Z1606,Z1606⟩,⟨Z2637,Z7258,Z2637,Z2637⟩,Z3830⟩,⟨⟨(R u80 Z680 80),(R Z5392 u109 109),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1879,Z6220,Z1879,Z1879⟩,⟨(R Z2902 u64 64),Z7777,(R Z2902 u64 64),(R Z2902 u64 64)⟩,(R Z4933 u117 117)⟩,⟨⟨Z1079,Z5512,Z1079,Z1079⟩,⟨(R Z2161 u46 46),Z6608,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u63 Z3228 63),(R (R (R Z5069 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨Z87,Z5194,Z87,Z87⟩,⟨Z1393,(R Z5748 u117 117),Z1393,Z1393⟩,⟨(R u63 Z2420 63),Z6885,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3651⟩,⟨⟨(R u76 Z480 76),Z5305,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u65 Z1695 65),Z5964,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2664,Z7508,Z2664,Z2664⟩,Z3874⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z5426,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1951,Z6352,Z1951,Z1951⟩,⟨(R u57 Z2947 57),Z7810,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4957⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R Z5563 u109 109),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2198,Z6672,Z2198,Z2198⟩,Z3335,(R (R Z5089 u20 20) u84 84)⟩⟩,⟨⟨⟨Z269,(R Z5218 u117 117),Z269,Z269⟩,⟨(R Z1470 u61 61),(R Z5779 u117 117),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u80 Z2493 80),Z6947,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3715⟩,⟨⟨Z535,Z5335,Z535,Z535⟩,⟨(R Z1760 u100 100),Z6036,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2731,Z7608,Z2731,Z2731⟩,(R (R (R Z4175 u20 20) u84 84) u117 117)⟩,⟨⟨Z859,Z5457,Z859,Z859⟩,⟨(R u7 Z1987 7),Z6448,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3018,Z4986⟩,⟨⟨(R (R Z1205 u20 20) u23 23),Z5606,(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨Z2237,Z6726,Z2237,Z2237⟩,Z3413,(R (R (R Z5111 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5148 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 Z1280 121),Z5635,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u76 Z2275 76),Z6824,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3519⟩,⟨⟨Z387,Z5258,Z387,Z387⟩,⟨Z1554,(R Z5821 u109 109),Z1554,Z1554⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z7140,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,Z3791⟩,⟨⟨Z625,(R Z5374 u109 109),Z625,Z625⟩,⟨(R u36 Z1830 36),Z6152,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u63 Z2839 63),Z7715,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R (R Z4917 u20 20) u84 84) u117 117)⟩,⟨⟨Z1023,(R Z5485 u109 109),Z1023,Z1023⟩,⟨(R u57 Z2086 57),Z6532,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3092 u64 64),(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5169 u20 20) u84 84) u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1352,(R Z5727 u109 109),Z1352,Z1352⟩,⟨(R u126 Z2390 126),Z6861,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3589⟩,⟨⟨Z440,Z5283,Z440,Z440⟩,⟨(R (R Z1630 u16 16) u64 64),Z5878,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2645,Z7262,Z2645,Z2645⟩,Z3837⟩,⟨⟨(R u80 Z689 80),Z5398,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1894,Z6244,Z1894,Z1894⟩,⟨Z2923,Z7783,Z2923,Z2923⟩,Z4938⟩,⟨⟨Z1089,(R Z5517 u117 117),Z1089,Z1089⟩,⟨Z2171,Z6624,Z2171,Z2171⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5074 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5200 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z1407 28),Z5756,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),Z6890,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,Z3665⟩,⟨⟨Z485,Z5314,Z485,Z485⟩,⟨(R u65 Z1703 65),Z5984,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u36 Z2672 36),Z7535,(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z3878⟩,⟨⟨Z811,Z5432,Z811,Z811⟩,⟨Z1961,Z6392,Z1961,Z1961⟩,⟨(R u121 Z2956 121),Z7825,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4963⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),Z5578,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2213,Z6688,Z2213,Z2213⟩,Z3352,(R (R (R Z5094 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨Z293,Z5224,Z293,Z293⟩,⟨Z1487,(R Z5784 u117 117),Z1487,Z1487⟩,⟨Z2507,Z6987,Z2507,Z2507⟩,Z3733⟩,⟨⟨(R u76 Z576 76),Z5342,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1805,Z6056,Z1805,Z1805⟩,⟨(R Z2741 u61 61),Z7627,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z4441⟩,⟨⟨Z895,Z5462,Z895,Z895⟩,⟨(R u7 Z1995 7),Z6468,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3022 57),Z5007⟩,⟨⟨(R u87 Z1212 87),Z5612,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2241,Z6751,Z2241,Z2241⟩,Z3427,(R (R Z5117 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z1300 28),(R Z5647 u117 117),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u76 Z2284 76),Z6834,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3528⟩,⟨⟨(R u1 Z404 1),(R Z5264 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u63 Z1566 63),(R (R Z5832 u109 109) u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2620,Z7165,Z2620,Z2620⟩,Z3805⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),Z5379,(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨(R u36 Z1834 36),Z6180,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2878,Z7728,Z2878,Z2878⟩,Z4922⟩,⟨⟨(R Z1047 u23 23),Z5491,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u121 Z2117 121),Z6580,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3121 u92 92) u122 122),(R (R Z5059 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5175 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1381,Z5733,Z1381,Z1381⟩,⟨(R Z2396 u109 109),Z6867,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3608⟩,⟨⟨(R Z462 u12 12),(R Z5289 u109 109),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u1 Z1663 1),Z5910,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2655,Z7283,Z2655,Z2655⟩,Z3859⟩,⟨⟨(R Z703 u94 94),Z5409,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),Z6264,(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R Z2929 u128 128),Z7793,(R Z2929 u128 128),(R Z2929 u128 128)⟩,Z4945⟩,⟨⟨Z1105,Z5537,Z1105,Z1105⟩,⟨(R Z2183 u122 122),Z6640,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3318,(R (R Z5079 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5205,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 (R (R Z1420 u12 12) u20 20) 28),(R Z5763 u109 109),(R u28 (R (R Z1420 u12 12) u20 20) 28),(R u28 (R (R Z1420 u12 12) u20 20) 28)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6895,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3675⟩,⟨⟨(R Z514 u12 12),(R Z5319 u109 109),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u36 Z1723 36),Z6004,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u114 Z2694 114),Z7557,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3882⟩,⟨⟨(R u1 Z828 1),Z5436,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1971 u118 118),Z6413,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2960 121),Z7829,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4972⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),Z5584,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2222,Z6708,Z2222,Z2222⟩,Z3372,(R (R Z5099 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5230,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1498 u94 94),(R Z5794 u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7005,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3739⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z5347,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6076,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u62 Z2774 62),Z7662,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z4667⟩,⟨⟨(R u114 Z908 114),Z5468,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u36 Z2041 36),Z6484,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u57 Z3032 57),Z5022⟩,⟨⟨Z1235,(R Z5617 u109 109),Z1235,Z1235⟩,⟨Z2245,Z6759,Z2245,Z2245⟩,Z3446,(R (R Z5122 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5139 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u121 Z1268 121),(R Z5625 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2254,Z6799,Z2254,Z2254⟩,Z3498⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z5237,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u62 Z1513 62),Z5808,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u114 Z2589 114),Z7018,(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3759⟩,⟨⟨Z606,(R Z5365 u109 109),Z606,Z606⟩,⟨(R u36 Z1823 36),Z6092,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u62 Z2792 62),Z7697,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4908 u20 20) u84 84)⟩,⟨⟨(R (R Z938 u20 20) u23 23),Z5474,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z2054,Z6508,Z2054,Z2054⟩,(R u121 Z3058 121),(R Z5034 u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5160 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5713 u117 117),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2313,Z6852,Z2313,Z2313⟩,Z3550⟩,⟨⟨(R u65 Z422 65),Z5270,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u87 Z1584 87),(R Z5847 u117 117),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2632,Z7224,Z2632,Z2632⟩,Z3826⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z5387,(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u36 Z1839 36),Z6208,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2897,Z7772,Z2897,Z2897⟩,Z4928⟩,⟨⟨Z1076,(R Z5504 u117 117),Z1076,Z1076⟩,⟨Z2136,Z6596,Z2136,Z2136⟩,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R (R Z5065 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5187 u20 20) u84 84) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1390 u92 92),Z5744,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u63 Z2413 63),Z6879,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3620⟩,⟨⟨Z476,Z5296,Z476,Z476⟩,⟨(R u65 Z1689 65),Z5950,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2661,Z7367,Z2661,Z2661⟩,Z3866⟩,⟨⟨(R u7 Z723 7),Z5422,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1945 u46 46),Z6284,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2940 57),Z7802,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4952⟩,⟨⟨(R (R Z1126 u94 94) u118 118),Z5557,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2189,Z6660,Z2189,Z2189⟩,Z3324,(R (R Z5085 u20 20) u84 84)⟩⟩,⟨⟨⟨Z259,Z5212,Z259,Z259⟩,⟨Z1461,(R Z5770 u117 117),Z1461,Z1461⟩,⟨Z2485,Z6900,Z2485,Z2485⟩,Z3710⟩,⟨⟨(R u76 Z522 76),Z5327,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1756,Z6024,Z1756,Z1756⟩,⟨Z2722,Z7601,Z2722,Z2722⟩,(R (R Z4125 u20 20) u84 84)⟩,⟨⟨(R u65 Z847 65),Z5454,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1981 7),Z6432,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7847,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4981⟩,⟨⟨Z1198,Z5603,Z1198,Z1198⟩,⟨Z2233,Z6718,Z2233,Z2233⟩,Z3385,(R (R (R Z5107 u20 20) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u121 Z1276 121),(R Z5630 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2271,Z6813,Z2271,Z2271⟩,Z3505⟩,⟨⟨(R u7 Z340 7),(R Z5243 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u62 Z1519 62),(R Z5818 u109 109),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R (R u114 Z2607 114) u118 118) u122 122),Z7029,(R (R (R u114 Z2607 114) u118 118) u122 122),(R (R (R u114 Z2607 114) u118 118) u122 122)⟩,Z3786⟩,⟨⟨Z621,Z5370,Z621,Z621⟩,⟨(R u36 Z1827 36),Z6124,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u63 Z2830 63),Z7708,(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R (R (R Z4913 u20 20) u84 84) u109 109)⟩,⟨⟨Z958,(R Z5481 u109 109),Z958,Z958⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z6524,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,(R u28 Z3080 28),(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5165 u20 20) u84 84) u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z1346 28),Z5720,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6858,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3583⟩,⟨⟨(R u65 Z430 65),Z5275,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1608,(R Z5864 u117 117),Z1608,Z1608⟩,⟨Z2638,Z7259,Z2638,Z2638⟩,Z3831⟩,⟨⟨(R u80 Z682 80),(R (R Z5393 u109 109) u117 117),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1885,Z6224,Z1885,Z1885⟩,⟨(R Z2904 u64 64),Z7778,(R Z2904 u64 64),(R Z2904 u64 64)⟩,Z4934⟩,⟨⟨Z1080,(R Z5513 u109 109),Z1080,Z1080⟩,⟨(R Z2162 u46 46),Z6612,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u63 Z3229 63),(R (R Z5070 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5195,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z1395 28),Z5750,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2423,Z6887,Z2423,Z2423⟩,Z3653⟩,⟨⟨(R u76 Z481 76),(R Z5307 u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u65 Z1698 65),Z5968,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,Z7518,Z2665,Z2665⟩,Z3875⟩,⟨⟨(R u80 Z800 80),(R Z5427 u117 117),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1952,Z6356,Z1952,Z1952⟩,⟨(R (R u57 Z2948 57) u61 61),Z7813,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4959⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R Z5564 u109 109),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2207,Z6673,Z2207,Z2207⟩,Z3337,(R (R Z5091 u20 20) u84 84)⟩⟩,⟨⟨⟨Z270,Z5219,Z270,Z270⟩,⟨(R Z1471 u61 61),Z5780,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u80 Z2495 80),Z6955,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3716⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5337,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1765,Z6040,Z1765,Z1765⟩,⟨Z2735,Z7613,Z2735,Z2735⟩,Z4197⟩,⟨⟨Z864,Z5459,Z864,Z864⟩,⟨(R u7 Z1990 7),Z6452,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u63 (R u57 Z3019 57) 63),(R Z4987 u117 117)⟩,⟨⟨(R Z1206 u23 23),Z5608,(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z2238,Z6727,Z2238,Z2238⟩,Z3415,(R (R Z5112 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5149 u20 20) u84 84) u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1282,Z5636,Z1282,Z1282⟩,⟨(R u76 Z2278 76),Z6830,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3521⟩,⟨⟨(R u1 Z389 1),(R Z5260 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u63 Z1557 63),(R (R Z5828 u109 109) u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z7142,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,Z3792⟩,⟨⟨Z631,Z5375,Z631,Z631⟩,⟨(R u36 Z1831 36),Z6160,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2848 u23 23),Z7723,(R Z2848 u23 23),(R Z2848 u23 23)⟩,(R (R Z4918 u20 20) u84 84)⟩,⟨⟨Z1032,(R Z5486 u109 109),Z1032,Z1032⟩,⟨(R u57 Z2089 57),Z6572,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3118 u122 122) u128 128),Z5054⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1358,(R (R Z5728 u109 109) u117 117),Z1358,Z1358⟩,⟨(R u126 Z2391 126),Z6862,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3591⟩,⟨⟨Z450,(R Z5285 u109 109),Z450,Z450⟩,⟨(R u80 Z1640 80),Z5890,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2647,Z7265,Z2647,Z2647⟩,Z3840⟩,⟨⟨(R u80 Z691 80),(R Z5399 u117 117),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1895,Z6248,Z1895,Z1895⟩,⟨(R (R Z2925 u118 118) u128 128),Z7787,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩,Z4939⟩,⟨⟨Z1098,Z5518,Z1098,Z1098⟩,⟨Z2173,Z6628,Z2173,Z2173⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5075 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,Z5201,Z141,Z141⟩,⟨(R u28 (R (R Z1415 u12 12) u20 20) 28),(R Z5757 u117 117),(R u28 (R (R Z1415 u12 12) u20 20) 28),(R u28 (R (R Z1415 u12 12) u20 20) 28)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6892,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3666⟩,⟨⟨Z486,Z5316,Z486,Z486⟩,⟨(R u65 Z1704 65),Z5988,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u36 Z2674 36),Z7547,(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z3879⟩,⟨⟨(R u1 Z814 1),Z5433,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1963,Z6400,Z1963,Z1963⟩,⟨(R u121 Z2957 121),Z7826,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4964⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),Z5579,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2214,Z6696,Z2214,Z2214⟩,Z3353,(R (R Z5095 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5226,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1495 u94 94),(R Z5791 u109 109),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u57 Z2518 57),Z6988,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3735⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z5343,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z6057,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R Z2743 u61 61),Z7628,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z4443⟩,⟨⟨(R u114 Z897 114),Z5464,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u7 Z1996 7),Z6472,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u63 (R u57 Z3029 57) 63),Z5010⟩,⟨⟨(R u87 Z1217 87),(R Z5613 u117 117),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z2242,Z6752,Z2242,Z2242⟩,Z3428,(R (R Z5118 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5154 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z1302 28),(R Z5648 u117 117),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u76 Z2287 76),Z6848,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3531⟩,⟨⟨(R u1 Z405 1),Z5265,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u63 Z1569 63),(R (R Z5833 u109 109) u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2623,Z7179,Z2623,Z2623⟩,Z3806⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5380,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u36 Z1835 36),Z6184,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2882,Z7729,Z2882,Z2882⟩,Z4923⟩,⟨⟨(R Z1049 u23 23),Z5492,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u121 Z2119 121),Z6584,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R Z5060 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5176 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1384,(R Z5734 u117 117),Z1384,Z1384⟩,⟨Z2401,Z6868,Z2401,Z2401⟩,Z3613⟩,⟨⟨(R u76 Z467 76),(R Z5290 u109 109),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u1 Z1666 1),Z5918,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2656,Z7323,Z2656,Z2656⟩,Z3860⟩,⟨⟨(R u7 Z716 7),(R Z5413 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),Z6268,(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R (R Z2930 u118 118) u128 128),Z7796,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩,Z4947⟩,⟨⟨Z1108,Z5540,Z1108,Z1108⟩,⟨(R Z2185 u122 122),Z6644,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3319,(R (R (R Z5080 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5206,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1447,(R (R Z5764 u109 109) u117 117),Z1447,Z1447⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6896,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3677⟩,⟨⟨(R Z515 u12 12),Z5320,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1743,Z6008,Z1743,Z1743⟩,⟨Z2697,Z7561,Z2697,Z2697⟩,Z3883⟩,⟨⟨(R u1 Z830 1),Z5438,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1973 u118 118),Z6416,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2961 121),Z7835,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4974⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),Z5598,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2223,Z6712,Z2223,Z2223⟩,Z3373,(R (R Z5100 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5231 u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u62 Z1504 62),Z5797,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7006,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3741⟩,⟨⟨(R u76 Z587 76),(R Z5348 u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u36 Z1819 36),Z6080,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u62 Z2780 62),Z7668,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R u114 Z909 114),(R Z5469 u117 117),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u36 Z2042 36),Z6488,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u57 Z3034 57),Z5024⟩,⟨⟨(R u57 Z1239 57),Z5618,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z2247 36),Z6760,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3452,(R (R (R Z5123 u20 20) u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5140 u20 20) u84 84) u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u121 Z1270 121),(R Z5627 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u36 Z2256 36),Z6801,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3500⟩,⟨⟨(R u7 Z335 7),(R Z5239 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u62 Z1515 62),Z5809,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u114 Z2590 114),Z7019,(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3760⟩,⟨⟨Z609,Z5366,Z609,Z609⟩,⟨(R u36 Z1824 36),Z6100,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2825,Z7701,Z2825,Z2825⟩,(R (R Z4910 u20 20) u84 84)⟩,⟨⟨(R (R Z940 u20 20) u23 23),Z5476,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z2070,Z6512,Z2070,Z2070⟩,(R u121 Z3059 121),Z5037⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z5161 u20 20) u84 84) u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5715,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6854,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3566⟩,⟨⟨(R u65 Z424 65),Z5272,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u87 Z1590 87),(R Z5848 u117 117),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2634,Z7241,Z2634,Z2634⟩,Z3827⟩,⟨⟨(R (R Z678 u16 16) u46 46),Z5388,(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R u36 Z1842 36),Z6212,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R Z2899 u64 64),Z7774,(R Z2899 u64 64),(R Z2899 u64 64)⟩,Z4930⟩,⟨⟨Z1077,Z5506,Z1077,Z1077⟩,⟨(R Z2157 u46 46),Z6600,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u126 Z3198 126),(R (R Z5066 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1391 u92 92),Z5745,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u63 Z2415 63),Z6880,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3645⟩,⟨⟨(R u76 Z478 76),(R Z5303 u117 117),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u65 Z1692 65),Z5956,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2662,Z7390,Z2662,Z2662⟩,Z3868⟩,⟨⟨(R u7 Z725 7),(R Z5423 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1949 u46 46),Z6288,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2941 57),Z7804,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4953⟩,⟨⟨(R (R Z1127 u94 94) u118 118),(R Z5561 u109 109),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2194,Z6664,Z2194,Z2194⟩,Z3326,(R (R Z5086 u20 20) u84 84)⟩⟩,⟨⟨⟨Z267,(R Z5214 u109 109),Z267,Z267⟩,⟨Z1464,Z5771,Z1464,Z1464⟩,⟨(R u80 Z2487 80),Z6914,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3712⟩,⟨⟨(R u76 Z523 76),Z5329,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u114 Z1757 114),Z6028,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2723,Z7602,Z2723,Z2723⟩,(R (R Z4127 u20 20) u84 84)⟩,⟨⟨(R u65 Z854 65),Z5455,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1984 7),Z6436,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7848,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4983 u109 109)⟩,⟨⟨Z1202,(R Z5604 u117 117),Z1202,Z1202⟩,⟨Z2235,Z6723,Z2235,Z2235⟩,Z3386,(R (R Z5108 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5145 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u121 Z1277 121),Z5633,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2272 76),Z6814,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3506⟩,⟨⟨(R u7 Z341 7),Z5244,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u62 Z1520 62),(R (R Z5819 u109 109) u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),Z7032,(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩,Z3787⟩,⟨⟨Z623,Z5371,Z623,Z623⟩,⟨(R u36 Z1828 36),Z6128,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u63 Z2833 63),Z7713,(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R (R Z4914 u20 20) u84 84)⟩,⟨⟨(R u87 Z961 87),(R Z5483 u109 109),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z6525,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,(R u28 Z3081 28),Z5048⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5167 u20 20) u84 84) u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z1347 28),Z5723,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u126 Z2386 126),Z6859,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3585⟩,⟨⟨(R u65 Z431 65),(R Z5277 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1611 28),Z5866,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2642,Z7260,Z2642,Z2642⟩,Z3833⟩,⟨⟨Z683,(R Z5394 u109 109),Z683,Z683⟩,⟨Z1888,Z6232,Z1888,Z1888⟩,⟨Z2910,Z7780,Z2910,Z2910⟩,Z4935⟩,⟨⟨Z1082,Z5514,Z1082,Z1082⟩,⟨Z2163,Z6616,Z2163,Z2163⟩,(R u63 Z3230 63),(R (R Z5071 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5197,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z1398 28),(R Z5753 u109 109),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z6888,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,Z3656⟩,⟨⟨(R u76 Z482 76),(R Z5308 u117 117),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u65 Z1700 65),Z5976,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,Z7531,Z2666,Z2666⟩,Z3876⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z5428,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1954,Z6368,Z1954,Z1954⟩,⟨(R u121 Z2954 121),Z7814,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4961⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),Z5570,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2210,Z6676,Z2210,Z2210⟩,Z3341,(R (R Z5092 u20 20) u84 84)⟩⟩,⟨⟨⟨Z290,Z5220,Z290,Z290⟩,⟨(R Z1472 u61 61),Z5781,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u80 Z2498 80),Z6968,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3719⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z5338,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u36 Z1773 36),Z6048,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2738,Z7614,Z2738,Z2738⟩,Z4313⟩,⟨⟨(R (R Z887 u20 20) u50 50),(R Z5460 u117 117),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u7 Z1992 7),Z6460,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3020 57),Z4988⟩,⟨⟨(R (R Z1207 u20 20) u23 23),(R Z5609 u109 109),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨Z2239,Z6729,Z2239,Z2239⟩,Z3422,(R (R Z5113 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5150 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1288,(R Z5643 u117 117),Z1288,Z1288⟩,⟨Z2280,Z6831,Z2280,Z2280⟩,Z3522⟩,⟨⟨(R u1 Z392 1),Z5261,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u63 Z1560 63),(R Z5829 u109 109),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2613,Z7153,Z2613,Z2613⟩,Z3801⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5377,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u36 Z1832 36),Z6168,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u87 Z2858 87),Z7725,(R u87 Z2858 87),(R u87 Z2858 87)⟩,(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R Z1044 u23 23),Z5489,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u57 Z2095 57),Z6573,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R Z5057 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5173 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1359,(R Z5729 u109 109),Z1359,Z1359⟩,⟨(R u126 Z2393 126),Z6864,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3594⟩,⟨⟨Z459,(R Z5287 u109 109),Z459,Z459⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5898,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2649,Z7267,Z2649,Z2649⟩,Z3854⟩,⟨⟨(R u80 Z693 80),Z5400,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1897,Z6252,Z1897,Z1897⟩,⟨(R (R Z2926 u118 118) u128 128),Z7789,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩,Z4941⟩,⟨⟨Z1102,Z5519,Z1102,Z1102⟩,⟨Z2175,Z6632,Z2175,Z2175⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5077 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5203,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u28 (R Z1417 u12 12) 28),Z5759,(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),Z6893,(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,Z3668⟩,⟨⟨Z491,Z5317,Z491,Z491⟩,⟨Z1706,Z5996,Z1706,Z1706⟩,⟨(R u36 Z2683 36),Z7548,(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z3880⟩,⟨⟨(R u1 Z817 1),Z5434,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1965,Z6404,Z1965,Z1965⟩,⟨(R u121 Z2958 121),Z7827,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4966⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),(R Z5581 u117 117),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2217,Z6700,Z2217,Z2217⟩,Z3355,(R (R Z5097 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5227 u109 109),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1496 u94 94),(R (R Z5792 u109 109) u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u57 Z2524 57),Z7001,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3737⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z5344 u109 109),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z6060,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R Z2744 u61 61),Z7639,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z4603⟩,⟨⟨(R u114 Z899 114),(R Z5465 u109 109),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u7 Z1997 7),Z6476,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u63 (R u57 Z3030 57) 63),Z5016⟩,⟨⟨Z1223,Z5614,Z1223,Z1223⟩,⟨Z2243,Z6756,Z2243,Z2243⟩,Z3443,(R (R (R Z5119 u20 20) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5155 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1313,Z5650,Z1313,Z1313⟩,⟨(R Z2289 u100 100),Z6849,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3545⟩,⟨⟨(R u65 Z415 65),Z5266,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1574 u23 23),(R Z5835 u109 109),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2626,Z7185,Z2626,Z2626⟩,Z3823⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R Z5382 u109 109),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R u36 Z1836 36),Z6188,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2884,Z7769,Z2884,Z2884⟩,Z4924⟩,⟨⟨Z1054,(R Z5499 u117 117),Z1054,Z1054⟩,⟨(R u121 Z2123 121),Z6588,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z5062 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1386,Z5735,Z1386,Z1386⟩,⟨Z2402,Z6874,Z2402,Z2402⟩,Z3614⟩,⟨⟨(R u76 Z469 76),Z5293,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u1 Z1672 1),Z5922,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2658,Z7362,Z2658,Z2658⟩,Z3861⟩,⟨⟨(R u7 Z719 7),Z5415,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1924,Z6272,Z1924,Z1924⟩,⟨(R u57 Z2935 57),Z7798,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4948 u117 117)⟩,⟨⟨Z1114,Z5544,Z1114,Z1114⟩,⟨(R Z2186 u122 122),Z6648,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3320,(R (R Z5081 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5208,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1450,(R Z5765 u109 109),Z1450,Z1450⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6897,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3689⟩,⟨⟨(R Z517 u12 12),Z5322,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u114 Z1744 114),Z6012,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u114 Z2703 114),Z7598,(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z3884⟩,⟨⟨(R u65 Z840 65),(R Z5439 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1974 u118 118),Z6420,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2962 121),Z7844,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4976⟩,⟨⟨(R u87 Z1177 87),Z5599,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2224,Z6713,Z2224,Z2224⟩,Z3375,(R (R Z5102 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5232,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u62 Z1507 62),(R Z5798 u117 117),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7011,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3754⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z5349,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u36 Z1820 36),Z6081,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u62 Z2781 62),Z7681,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4905 u20 20) u84 84)⟩,⟨⟨(R u114 Z910 114),Z5470,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z2044,Z6492,Z2044,Z2044⟩,(R u121 Z3046 121),Z5027⟩,⟨⟨(R u57 Z1242 57),Z5620,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2248,Z6766,Z2248,Z2248⟩,Z3454,(R (R Z5124 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5141 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u121 Z1271 121),(R (R Z5628 u109 109) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u36 Z2259 36),Z6802,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3501⟩,⟨⟨(R u7 Z337 7),Z5240,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u62 Z1516 62),(R Z5812 u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u114 Z2596 114),Z7020,(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3762⟩,⟨⟨Z615,Z5368,Z615,Z615⟩,⟨(R u36 Z1825 36),Z6104,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2826,Z7705,Z2826,Z2826⟩,(R (R Z4911 u20 20) u84 84)⟩,⟨⟨(R (R Z942 u20 20) u23 23),Z5478,(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R (R Z2077 u100 100) u103 103),Z6516,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,(R u121 Z3060 121),Z5039⟩⟩,⟨⟨⟨Z35,(R (R Z5162 u20 20) u84 84),Z35,Z35⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5717 u109 109),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6855,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3570⟩,⟨⟨(R u65 Z427 65),(R Z5273 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5850,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2635,Z7245,Z2635,Z2635⟩,Z3829⟩,⟨⟨(R u80 Z679 80),(R Z5390 u109 109),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1871,Z6216,Z1871,Z1871⟩,⟨(R Z2900 u64 64),Z7775,(R Z2900 u64 64),(R Z2900 u64 64)⟩,Z4932⟩,⟨⟨Z1078,Z5511,Z1078,Z1078⟩,⟨(R Z2159 u46 46),Z6604,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R Z5068 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5190 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1392 u92 92),(R Z5747 u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u63 Z2417 63),Z6884,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3649⟩,⟨⟨(R u76 Z479 76),Z5304,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u65 Z1694 65),Z5960,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2663,Z7393,Z2663,Z2663⟩,Z3873⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z5424,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R Z1950 u46 46),Z6292,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2945 57),Z7808,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4956⟩,⟨⟨(R (R Z1128 u94 94) u118 118),(R (R Z5562 u109 109) u117 117),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2196,Z6668,Z2196,Z2196⟩,Z3333,(R (R Z5088 u20 20) u84 84)⟩⟩,⟨⟨⟨Z268,Z5215,Z268,Z268⟩,⟨(R Z1469 u61 61),Z5772,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u80 Z2489 80),Z6920,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3713⟩,⟨⟨(R u76 Z529 76),Z5333,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u114 Z1758 114),Z6032,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2729,Z7603,Z2729,Z2729⟩,(R (R Z4171 u20 20) u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z5456 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1986 7),Z6440,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7851,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4984⟩,⟨⟨(R (R Z1203 u20 20) u23 23),Z5605,(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨Z2236,Z6724,Z2236,Z2236⟩,Z3388,(R (R Z5110 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5146 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u121 Z1279 121),(R Z5634 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2274,Z6815,Z2274,Z2274⟩,Z3517⟩,⟨⟨(R u7 Z344 7),Z5245,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1553,(R Z5820 u109 109),Z1553,Z1553⟩,⟨(R (R u114 Z2610 114) u122 122),Z7137,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3789⟩,⟨⟨Z624,Z5373,Z624,Z624⟩,⟨(R u36 Z1829 36),Z6136,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u63 Z2836 63),Z7714,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z4916 u20 20) u84 84)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5484 u109 109) u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2083,Z6529,Z2083,Z2083⟩,(R u28 Z3091 28),Z5049⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z1349 28),(R Z5725 u109 109),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u126 Z2388 126),Z6860,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3586⟩,⟨⟨Z436,Z5278,Z436,Z436⟩,⟨(R u28 Z1617 28),(R Z5869 u117 117),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2643,Z7261,Z2643,Z2643⟩,Z3835⟩,⟨⟨Z687,(R Z5395 u109 109),Z687,Z687⟩,⟨Z1893,Z6240,Z1893,Z1893⟩,⟨Z2911,Z7781,Z2911,Z2911⟩,Z4937⟩,⟨⟨Z1088,Z5516,Z1088,Z1088⟩,⟨Z2167,Z6620,Z2167,Z2167⟩,(R u63 Z3231 63),(R (R Z5073 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5198,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z1401 28),Z5754,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),Z6889,(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,Z3663⟩,⟨⟨Z483,Z5310,Z483,Z483⟩,⟨(R u65 Z1701 65),Z5980,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2671,Z7534,Z2671,Z2671⟩,Z3877⟩,⟨⟨(R u80 (R (R Z808 u72 72) u79 79) 80),Z5429,(R u80 (R (R Z808 u72 72) u79 79) 80),(R u80 (R (R Z808 u72 72) u79 79) 80)⟩,⟨Z1957,Z6376,Z1957,Z1957⟩,⟨(R u121 Z2955 121),Z7823,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4962 u117 117)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R Z5577 u117 117),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2212,Z6680,Z2212,Z2212⟩,Z3351,(R (R Z5093 u20 20) u84 84)⟩⟩,⟨⟨⟨Z291,Z5222,Z291,Z291⟩,⟨Z1485,(R Z5783 u117 117),Z1485,Z1485⟩,⟨(R Z2501 u128 128),Z6978,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3722⟩,⟨⟨(R u76 Z574 76),Z5341,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1791,Z6052,Z1791,Z1791⟩,⟨(R Z2740 u61 61),Z7623,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z4369⟩,⟨⟨(R (R Z888 u20 20) u50 50),Z5461,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨(R u7 Z1993 7),Z6464,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3021 57),Z4989⟩,⟨⟨(R u87 Z1210 87),Z5610,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2240,Z6743,Z2240,Z2240⟩,Z3425,(R (R Z5116 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5152 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z1291 28),Z5644,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u76 Z2281 76),Z6832,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3524⟩,⟨⟨(R u1 Z398 1),Z5263,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u63 Z1563 63),(R Z5830 u109 109),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2619,Z7163,Z2619,Z2619⟩,Z3803⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R Z5378 u117 117),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R u36 Z1833 36),Z6172,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z7727,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z4921⟩,⟨⟨(R Z1046 u23 23),(R Z5490 u117 117),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u121 Z2112 121),Z6576,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R Z5058 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1379,(R Z5730 u109 109),Z1379,Z1379⟩,⟨(R u126 Z2394 126),Z6865,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3596⟩,⟨⟨(R Z461 u12 12),(R (R Z5288 u109 109) u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1659,Z5906,Z1659,Z1659⟩,⟨Z2651,Z7273,Z2651,Z2651⟩,Z3858⟩,⟨⟨Z696,Z5401,Z696,Z696⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),Z6260,(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7792,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,Z4942⟩,⟨⟨Z1103,(R Z5534 u109 109),Z1103,Z1103⟩,⟨Z2180,Z6636,Z2180,Z2180⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z5078 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R Z5204 u117 117),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100)⟩,⟨(R u28 (R (R Z1419 u12 12) u20 20) 28),(R Z5761 u109 109),(R u28 (R (R Z1419 u12 12) u20 20) 28),(R u28 (R (R Z1419 u12 12) u20 20) 28)⟩,⟨Z2454,Z6894,Z2454,Z2454⟩,Z3672⟩,⟨⟨Z493,Z5318,Z493,Z493⟩,⟨Z1712,Z6000,Z1712,Z1712⟩,⟨(R u114 Z2693 114),Z7549,(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3881⟩,⟨⟨(R u1 Z823 1),(R Z5435 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1968,Z6408,Z1968,Z1968⟩,⟨(R u121 Z2959 121),Z7828,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4969⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R Z5582 u117 117),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2220,Z6704,Z2220,Z2220⟩,Z3357,(R (R (R Z5098 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5228,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1497 u94 94),(R Z5793 u109 109),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u57 Z2525 57),Z7004,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3738⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z5345,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z6068,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R Z2745 u61 61),Z7656,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4665⟩,⟨⟨Z907,Z5466,Z907,Z907⟩,⟨Z2030,Z6480,Z2030,Z2030⟩,(R u63 (R u57 Z3031 57) 63),(R Z5021 u109 109)⟩,⟨⟨(R (R Z1234 u72 72) u84 84),Z5615,(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R u36 Z2244 36),Z6757,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3445,(R (R Z5120 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5157 u20 20) u84 84) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1322,Z5710,Z1322,Z1322⟩,⟨Z2308,Z6850,Z2308,Z2308⟩,Z3546⟩,⟨⟨(R u65 Z418 65),Z5268,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1580,(R Z5843 u117 117),Z1580,Z1580⟩,⟨Z2629,Z7221,Z2629,Z2629⟩,Z3824⟩,⟨⟨Z652,Z5383,Z652,Z652⟩,⟨(R u36 Z1837 36),Z6192,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2885,Z7770,Z2885,Z2885⟩,Z4926⟩,⟨⟨(R u87 Z1060 87),Z5500,(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨(R u121 Z2125 121),Z6592,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u62 Z3188 62),(R (R Z5063 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5184 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1388 u92 92),Z5736,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u63 Z2404 63),Z6876,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3615⟩,⟨⟨(R u76 Z470 76),(R Z5294 u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u1 Z1677 1),Z5930,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2659,Z7365,Z2659,Z2659⟩,Z3862⟩,⟨⟨(R u7 Z720 7),Z5418,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1925,Z6276,Z1925,Z1925⟩,⟨(R u57 Z2936 57),Z7799,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4949⟩,⟨⟨(R Z1123 u94 94),Z5546,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2187 u122 122),Z6652,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3322,(R (R Z5083 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5209,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1455,(R Z5766 u109 109),Z1455,Z1455⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6898,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3707⟩,⟨⟨(R Z518 u12 12),Z5324,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u114 Z1746 114),Z6016,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R (R Z2717 u84 84) u100 100),Z7599,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3885⟩,⟨⟨(R u65 Z843 65),Z5440,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1975 u118 118),Z6424,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2963 121),Z7845,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4977⟩,⟨⟨Z1182,(R Z5600 u109 109),Z1182,Z1182⟩,⟨Z2226,Z6714,Z2226,Z2226⟩,Z3382,(R (R Z5105 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5233,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u62 Z1509 62),Z5799,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u121 Z2547 121),Z7012,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3756⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5350,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u36 Z1821 36),Z6084,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u62 Z2786 62),Z7682,(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R (R Z4906 u20 20) u84 84)⟩,⟨⟨(R Z911 u84 84),Z5471,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u36 Z2047 36),Z6497,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u121 Z3047 121),(R Z5031 u109 109)⟩,⟨⟨(R u57 Z1248 57),(R Z5621 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 Z2250 36),Z6767,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3456,(R (R Z5125 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29038 ok29038)
