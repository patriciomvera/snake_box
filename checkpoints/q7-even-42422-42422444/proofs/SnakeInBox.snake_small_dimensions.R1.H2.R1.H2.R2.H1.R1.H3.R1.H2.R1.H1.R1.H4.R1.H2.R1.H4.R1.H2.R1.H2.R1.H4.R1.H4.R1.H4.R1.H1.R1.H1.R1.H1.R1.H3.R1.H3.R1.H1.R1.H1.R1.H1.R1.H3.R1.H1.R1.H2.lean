import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s31192 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12214951990) (lf 57349) (lf 57349)) (node (lf 1319069) (lf 14227767348) (lf 1319069) (lf 1319069)) (node (lf 99740291179273090748661770) (lf 16442818572) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712130743) (lf 101165002522644) (lf 16712130743) (lf 16712130743))) (node (node (lf 9740205152083120300038) (lf 1117018060974129252) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11476942986) (lf 963870381855916086) (lf 11476942986) (lf 11476942986)) (node (lf 48933972254741) (lf 137999447474208) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195157) (lf 828759099465662500) (lf 3195157) (lf 3195157))) (node (node (lf 10805715081) (lf 8855355975473992138780) (lf 10805715081) (lf 10805715081)) (node (lf 105015642742935) (lf 16107044970) (lf 105015642742935) (lf 105015642742935)) (node (lf 8523604055) (lf 16845832286) (lf 8523604055) (lf 8523604055)) (node (lf 3490125) (lf 972886377472131142) (lf 3490125) (lf 3490125))) (node (node (lf 14564139145) (lf 125351037190184) (lf 14564139145) (lf 14564139145)) (node (lf 125907840344261) (lf 1144031961552732246) (lf 125907840344261) (lf 125907840344261)) (node (lf 61030076833871) (lf 90169080578056) (lf 61030076833871) (lf 61030076833871)) (lf 3473791))) (node (node (node (lf 1204357) (lf 14227767307) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 1144024264971190324) (lf 15235113123) (lf 15235113123)) (node (lf 1495239061920055308) (lf 16442884116) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1121531563521802424) (lf 738672808569372694) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 80999653353768227677749252) (lf 774704901304713244) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96768634470540) (lf 9372026953419035902006) (lf 96768634470540) (lf 96768634470540)) (node (lf 1761367) (lf 16443015204) (lf 1761367) (lf 1761367)) (node (lf 3293473) (lf 101166210596902) (lf 3293473) (lf 3293473))) (node (node (lf 14161240211) (lf 1144000075715657756) (lf 14161240211) (lf 14161240211)) (node (lf 1432213954964602910) (lf 9371900862525073948744) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 6913024067) (lf 1130514570432561222) (lf 6913024067) (lf 6913024067)) (lf 3473755)) (node (node (lf 85772310036618) (lf 900814488306352172) (lf 85772310036618) (lf 85772310036618)) (node (lf 47834058006599) (lf 1144050653250650202) (lf 47834058006599) (lf 47834058006599)) (node (lf 202317723713616) (lf 7969876220142187741192) (lf 202317723713616) (lf 202317723713616)) (lf 918820095219302428))) (node (node (node (lf 4630585349) (lf 16107044871) (lf 4630585349) (lf 4630585349)) (node (lf 125355869642884) (lf 1117010363385823284) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731147) (lf 137998776385558) (lf 7449731147) (lf 7449731147)) (node (lf 140204511707326) (lf 118757322850326) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 7527046286980775231620) (lf 963856087936040988) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62125695639569) (lf 13691076684) (lf 62125695639569) (lf 62125695639569)) (node (lf 1777753) (lf 1130534359494672422) (lf 1777753) (lf 1777753)) (node (lf 3391797) (lf 972874282844225584) (lf 3391797) (lf 3391797))) (node (node (lf 1237015) (lf 116553870114856) (lf 1237015) (lf 1237015)) (node (lf 12349472928) (lf 7896161338824648720460) (lf 12349472928) (lf 12349472928)) (node (lf 134155788124324) (lf 2056272) (lf 134155788124324) (lf 134155788124324)) (lf 3424615)) (node (node (lf 121506572181645) (lf 125355869110316) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466154191170060422) (lf 1103478674856214536) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056437) (lf 7969660049559096819724) (lf 2056437) (lf 2056437)) (lf 112155286634507))) (node (node (node (lf 13221798021) (lf 963886877550231636) (lf 13221798021) (lf 13221798021)) (node (lf 126456052375686) (lf 126456051843126) (lf 126456052375686) (lf 126456052375686)) (node (lf 7583965201) (lf 137999044821018) (lf 7583965201) (lf 7583965201)) (node (lf 3227913) (lf 747685505382268960) (lf 3227913) (lf 3227913))) (node (node (lf 1695903) (lf 109961632350236) (lf 1695903) (lf 1695903)) (node (lf 3557187605) (lf 136353804124246) (lf 3557187605) (lf 3557187605)) (node (lf 136903762026697) (lf 1130512369932877872) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211591) (lf 1507422) (lf 3211591) (lf 3211591))) (node (node (lf 14563860629) (lf 16107044904) (lf 14563860629) (lf 14563860629)) (node (lf 1613893) (lf 9150666036628746534988) (lf 1613893) (lf 1613893)) (node (lf 1108016365720617126) (lf 666607517010395144) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3424627)) (node (node (lf 6375858207) (lf 8855473077860397006892) (lf 6375858207) (lf 6375858207)) (node (lf 119310502125765) (lf 1130485979237498892) (lf 119310502125765) (lf 119310502125765)) (node (lf 2007269) (lf 972854491634925580) (lf 2007269) (lf 2007269)) (lf 1105972)))) (node (node (node (node (lf 548869) (lf 1035927978913873974) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 15435874356) (lf 2885984291) (lf 2885984291)) (node (lf 927853687049044106) (lf 1130488178797658132) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16577781975) (lf 7969885233938512265236) (lf 16577781975) (lf 16577781975))) (node (node (lf 900799099506311300) (lf 1144040758250029158) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131661) (lf 9371909859828724056118) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531272257522401300) (lf 1130494776941264932) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3227927) (lf 12349374500) (lf 3227927) (lf 3227927))) (node (node (lf 1204243) (lf 9371900838335818137628) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 139654083887216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 105785658223678075989245982) (lf 1130511271360757822) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3342673) (lf 13556645962) (lf 3342673) (lf 3342673))) (node (node (lf 972878684649324680) (lf 139646433181736) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 125908377247941) (lf 9371981935014948159574) (lf 125908377247941) (lf 125908377247941)) (node (lf 110621361578709332567638062) (lf 7969741112153366380552) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 85764591550475))) (node (node (node (lf 1335431) (lf 14362001419) (lf 1335431) (lf 1335431)) (node (lf 55528088969251) (lf 1035940071326974004) (lf 55528088969251) (lf 55528088969251)) (node (lf 120960038027460) (lf 1130491477466808342) (lf 120960038027460) (lf 120960038027460)) (node (lf 2056413) (lf 91269531746326) (lf 2056413) (lf 2056413))) (node (node (lf 95117487743109) (lf 7527046286976412385308) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719399) (lf 13422510152) (lf 3288719399) (lf 3288719399)) (node (lf 52232641470535) (lf 1130500274633703462) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227943) (lf 111061815083046) (lf 3227943) (lf 3227943))) (node (node (lf 46732801187861) (lf 954857684640038952) (lf 46732801187861) (lf 46732801187861)) (node (lf 17114325175) (lf 1035937872303833160) (lf 17114325175) (lf 17114325175)) (node (lf 15369789603) (lf 16845946950) (lf 15369789603) (lf 15369789603)) (lf 3375457)) (node (node (lf 18143888236557) (lf 1035922479140732972) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217785703672605851654) (lf 1117024657037197418) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175186096) (lf 891787499318853640) (lf 16175186096) (lf 16175186096)) (lf 1116978478555529244))) (node (node (node (lf 2483200005) (lf 16644137080) (lf 2483200005) (lf 2483200005)) (node (lf 56628540153895) (lf 139646433181748) (lf 56628540153895) (lf 56628540153895)) (node (lf 13893198023) (lf 1130491477735243802) (lf 13893198023) (lf 13893198023)) (node (lf 3219847) (lf 747682206847385626) (lf 3219847) (lf 3219847))) (node (node (lf 385055) (lf 1080949679992504348) (lf 385055) (lf 385055)) (node (lf 11216124826914795094032) (lf 117661971955796) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5973401673) (lf 1130511270018580522) (lf 5973401673) (lf 5973401673)) (node (lf 3359031) (lf 909834889216999492) (lf 3359031) (lf 3359031))) (node (node (lf 10256777044238822162438) (lf 136347495333928) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 5033746499) (lf 9150539935839179931724) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 16443441240) (lf 61029808136231) (lf 61029808136231)) (lf 3441003)) (node (node (lf 990878240020267148) (lf 136350985551916) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535120453701) (lf 1130511267736879112) (lf 44535120453701) (lf 44535120453701)) (node (lf 2056439) (lf 828750301761896460) (lf 2056439) (lf 2056439)) (lf 126453166161960))) (node (node (node (lf 319495) (lf 1035944471588290644) (lf 319495) (lf 319495)) (node (lf 26940786663433) (lf 139650191573046) (lf 26940786663433) (lf 26940786663433)) (node (lf 6107603027) (lf 1130494776672829472) (lf 6107603027) (lf 6107603027)) (node (lf 3178765) (lf 12349341728) (lf 3178765) (lf 3178765))) (node (node (lf 2214731789) (lf 10469720092) (lf 2214731789) (lf 2214731789)) (node (lf 34638307581975) (lf 868442) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117012018962530504) (lf 1103500667773452336) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3342663) (lf 118760007204926) (lf 3342663) (lf 3342663))) (node (node (lf 12416376969) (lf 954873077803057192) (lf 12416376969) (lf 12416376969)) (node (lf 55530505183301) (lf 9150548947436481200212) (lf 55530505183301) (lf 55530505183301)) (node (lf 1630363545429098538) (lf 675614717204676616) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3424633)) (node (node (lf 10671579287) (lf 12214255668) (lf 10671579287) (lf 10671579287)) (node (lf 118760746303684) (lf 1103473177566429196) (lf 118760746303684) (lf 118760746303684)) (node (lf 8121147495) (lf 82473304375316) (lf 8121147495) (lf 8121147495)) (lf 112155286732807)))) (node (node (node (node (lf 286731) (lf 1144014369366392839) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 17046683700) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 1130494775867523092) (lf 1679437) (lf 1679437)) (node (lf 2039929) (lf 9932767252) (lf 2039929) (lf 2039929))) (node (node (lf 352267) (lf 1144050653854679160) (lf 352267) (lf 352267)) (node (lf 26941055082509) (lf 1116992771199811638) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510599237781) (lf 1103486373316771876) (lf 121510599237781) (lf 121510599237781)) (node (lf 3162395) (lf 118758262374436) (lf 3162395) (lf 3162395))) (node (node (lf 10134659219) (lf 1035913683048022044) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 8486421118188385828936) (lf 16711622839) (lf 16711622839)) (node (lf 5973352481) (lf 138001460740158) (lf 5973352481) (lf 5973352481)) (node (lf 3473749) (lf 1071967769371328586) (lf 3473749) (lf 3473749))) (node (node (lf 50029725442067) (lf 1144040757645852712) (lf 50029725442067) (lf 50029725442067)) (node (lf 8412670172896167502018) (lf 1144039658134208602) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 140203907735759) (lf 7969786148149640167432) (lf 140203907735759) (lf 140203907735759)) (lf 85765396856839))) (node (node (node (lf 1335443) (lf 737291) (lf 1335443) (lf 1335443)) (node (lf 55528088969221) (lf 963886874261880884) (lf 55528088969221) (lf 55528088969221)) (node (lf 120960037978252) (lf 1130500273559961622) (lf 120960037978252) (lf 120960037978252)) (node (lf 69826438225983) (lf 12349259798) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 95118293049477) (lf 8486276978811053899804) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243499) (lf 131954818023496) (lf 4228243499) (lf 4228243499)) (node (lf 103367511432038939215151126) (lf 1130512369261789222) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162411) (lf 11140841510) (lf 3162411) (lf 3162411))) (node (node (lf 10537312403) (lf 94565113888808) (lf 10537312403) (lf 10537312403)) (node (lf 12819308721) (lf 1035937872572366920) (lf 12819308721) (lf 12819308721)) (node (lf 195719848542276) (lf 138002266046538) (lf 195719848542276) (lf 195719848542276)) (lf 3514795)) (node (node (lf 2214830101) (lf 100067101294636) (lf 2214830101) (lf 2214830101)) (node (lf 118210990497987) (lf 1130484879457419272) (lf 118210990497987) (lf 118210990497987)) (node (lf 974947) (lf 74773099577352) (lf 974947) (lf 974947)) (lf 3489988615))) (node (node (node (lf 10000343173) (lf 963880280480464968) (lf 10000343173) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 1144040757645852724) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465225) (lf 1130500273828397082) (lf 5436465225) (lf 5436465225)) (node (lf 3285391) (lf 108861986488346) (lf 3285391) (lf 3285391))) (node (node (lf 1187979) (lf 7527091322972686172188) (lf 1187979) (lf 1187979)) (node (lf 132503030833297) (lf 131955623329876) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426865737) (lf 1130522265135022122) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309887) (lf 108863999950918) (lf 3309887) (lf 3309887))) (node (node (lf 14429642899) (lf 13422362664) (lf 14429642899) (lf 14429642899)) (node (lf 14161584323) (lf 9371909871923351961676) (lf 14161584323) (lf 14161584323)) (node (lf 127008828350631) (lf 2056286) (lf 127008828350631) (lf 127008828350631)) (lf 3309935)) (node (node (lf 2214846487) (lf 8486457131592242069548) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453641) (lf 137997836746760) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056419) (lf 792710505600253964) (lf 2056419) (lf 2056419)) (lf 139647037456424))) (node (node (node (lf 1368199) (lf 1026938371845161046) (lf 1368199) (lf 1368199)) (node (lf 1333091880732491784) (lf 900819988146356278) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5839151123) (lf 1130507970812559392) (lf 5839151123) (lf 5839151123)) (node (lf 3326221) (lf 972865486751203360) (lf 3326221) (lf 3326221))) (node (node (lf 3288473609) (lf 131951865233436) (lf 3288473609) (lf 3288473609)) (node (lf 11437512780695877238806) (lf 15301689444) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558297154224209946) (lf 16845766704) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195211) (lf 972885277557784644) (lf 3195211) (lf 3195211))) (node (node (lf 12416458901) (lf 112157300195368) (lf 12416458901) (lf 12416458901)) (node (lf 97926681079912863791333380) (lf 9371981933915436531796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69826572574827) (lf 6125039683181291503624) (lf 69826572574827) (lf 69826572574827)) (lf 3539321)) (node (node (lf 1318945) (lf 963870381587218484) (lf 1318945) (lf 1318945)) (node (lf 118760746303624) (lf 1130500272888872972) (lf 118760746303624) (lf 118760746303624)) (node (lf 8523800663) (lf 828747003763834900) (lf 8523800663) (lf 8523800663)) (lf 117656804573236)))) (node (node (node (node (lf 548899) (lf 13422362635) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 109957203165236) (lf 11476983971) (lf 11476983971)) (node (lf 44535388872717) (lf 1130512368053829652) (lf 44535388872717) (lf 44535388872717)) (node (lf 25233924184) (lf 7010456384819777716246) (lf 25233924184) (lf 25233924184))) (node (node (lf 1400971) (lf 918820090991149084) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 9150620988537844842550) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834406036) (lf 1130514568150859812) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178785) (lf 7969786164642314584102) (lf 3178785) (lf 3178785))) (node (node (lf 10403111059) (lf 1144000075715526684) (lf 10403111059) (lf 10403111059)) (node (lf 434205) (lf 8486457146985404858440) (lf 434205) (lf 434205)) (node (lf 1859683) (lf 1130512371275055172) (lf 1859683) (lf 1859683)) (node (lf 3424599) (lf 15972810832) (lf 3424599) (lf 3424599))) (node (node (lf 10404368998033136959498) (lf 1117024657037197352) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8412670172895966150788) (lf 1144040757645852762) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139654084813006) (lf 972878683709308936) (lf 139654084813006) (lf 139654084813006)) (lf 10469212167))) (node (node (node (lf 1089541) (lf 15435874315) (lf 1089541) (lf 1089541)) (node (lf 125905692565637) (lf 1144030862041055284) (lf 125905692565637) (lf 125905692565637)) (node (lf 6376005711) (lf 1130514567211335702) (lf 6376005711) (lf 6376005711)) (node (lf 140204310388927) (lf 108861718052886) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6346382602072256233604) (lf 10469408796) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 117661435084876) (lf 7449600047) (lf 7449600047)) (node (lf 1108004270019068054) (lf 1103500667102363686) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3211569) (lf 118758665027626) (lf 3211569) (lf 3211569))) (node (node (lf 14295474325) (lf 100059182432296) (lf 14295474325) (lf 14295474325)) (node (lf 104465954111648) (lf 1144024264971468872) (lf 104465954111648) (lf 104465954111648)) (node (lf 125909316706469) (lf 138003205521488) (lf 125909316706469) (lf 125909316706469)) (lf 3457381)) (node (node (lf 86322065875085) (lf 112161729380396) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023060679) (lf 1103472077786349576) (lf 127008023060679) (lf 127008023060679)) (node (lf 811059) (lf 9127575560) (lf 811059) (lf 811059)) (lf 1105960))) (node (node (node (lf 11074117765) (lf 1117002667811340360) (lf 11074117765) (lf 11074117765)) (node (lf 127005875298467) (lf 116560447045686) (lf 127005875298467) (lf 127005875298467)) (node (lf 62127843418185) (lf 1130512368456482842) (lf 62127843418185) (lf 62127843418185)) (node (lf 3514795) (lf 6493992592248802672672) (lf 3514795) (lf 3514795))) (node (node (lf 1302667) (lf 8412535038512355262492) (lf 1302667) (lf 1302667)) (node (lf 3691421747) (lf 125358687682646) (lf 3691421747) (lf 3691421747)) (node (lf 14564384981) (lf 1130534359763107882) (lf 14564384981) (lf 14564384981)) (node (lf 3227973) (lf 12348801104) (lf 3227973) (lf 3227973))) (node (node (lf 7896026205551422750854) (lf 737320) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15235342531) (lf 1144026463994593356) (lf 15235342531) (lf 15235342531)) (node (lf 1108016365720846534) (lf 7305541231908302716936) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3457393)) (node (node (lf 4228112411) (lf 1080958476085837868) (lf 4228112411) (lf 4228112411)) (node (lf 48933166948361) (lf 16442785800) (lf 48933166948361) (lf 48933166948361)) (node (lf 1859763) (lf 972878683977744396) (lf 1859763) (lf 1859763)) (lf 94564040146951))) (node (node (node (lf 40134926016521) (lf 1144031962157006934) (lf 40134926016521) (lf 40134926016521)) (node (lf 10994736874783114616842) (lf 918834386655871030) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 14430134467) (lf 137999447359520) (lf 14430134467) (lf 14430134467)) (node (lf 3260687) (lf 828753601907441700) (lf 3260687) (lf 3260687))) (node (node (lf 5436219409) (lf 8486403079600620503068) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091735) (lf 15435907174) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832738461) (lf 138001998348358) (lf 14832738461) (lf 14832738461)) (node (lf 3342667) (lf 130855037943876) (lf 3342667) (lf 3342667))) (node (node (lf 14564139157) (lf 1026937269984591912) (lf 14564139157) (lf 14564139157)) (node (lf 117111747289283) (lf 9372062998708729348180) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856897103) (lf 720650712538939400) (lf 62129856897103) (lf 62129856897103)) (lf 3359103)) (node (node (lf 10805829789) (lf 1080963973643681844) (lf 10805829789) (lf 10805829789)) (node (lf 58829979623499) (lf 1130512367516958732) (lf 58829979623499) (lf 58829979623499)) (node (lf 7986667575) (lf 7969714097152671875092) (lf 7986667575) (lf 7986667575)) (lf 139646432870407))))) (node (node (node (node (node (lf 90117) (lf 900819990092513334) (lf 90117) (lf 90117)) (node (lf 10805813393) (lf 14362001460) (lf 10805813393) (lf 10805813393)) (node (lf 99740291233317385855918090) (lf 16845471756) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 17114783975) (lf 12349243412) (lf 17114783975) (lf 17114783975))) (node (node (lf 9731907717) (lf 126453166194790) (lf 9731907717) (lf 9731907717)) (node (lf 1417261) (lf 8412679167994082541622) (lf 1417261) (lf 1417261)) (node (lf 1531272257522516036) (lf 16442982432) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227925) (lf 7969786163542802956324) (lf 3227925) (lf 3227925))) (node (node (lf 11879456905) (lf 8486457122796149047324) (lf 11879456905) (lf 11879456905)) (node (lf 7010591510958326464662) (lf 16643981418) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8523604047) (lf 2007224) (lf 8523604047) (lf 8523604047)) (node (lf 3178833) (lf 118760544075846) (lf 3178833) (lf 3178833))) (node (node (lf 828750302433935496) (lf 7114276904) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 125908377215173) (lf 1026938369899003990) (lf 125908377215173) (lf 125908377215173)) (node (lf 69826438324303) (lf 828753600028393480) (lf 69826438324303) (lf 69826438324303)) (lf 3506559))) (node (node (node (lf 1335429) (lf 14228217940) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 954875276826345524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713566560397) (lf 16845537300) (lf 112713566560397) (lf 112713566560397)) (node (lf 1121531563521802424) (lf 7305658333195195957270) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 81000833945388945089052676) (lf 6715389547731715719196) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95119165653132) (lf 112163608428616) (lf 95119165653132) (lf 95119165653132)) (node (lf 52232775721031) (lf 16845668388) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227941) (lf 12349390886) (lf 3227941) (lf 3227941))) (node (node (lf 7748434236364146507923) (lf 94561490010152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11732696719070564040734) (lf 963880277460566088) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6913024035) (lf 138001997496390) (lf 6913024035) (lf 6913024035)) (lf 3490139)) (node (node (lf 86871821664394) (lf 918828887084269612) (lf 86871821664394) (lf 86871821664394)) (node (lf 56630687899719) (lf 1117019159479009382) (lf 56630687899719) (lf 56630687899719)) (node (lf 202317723713584) (lf 107761266884616) (lf 202317723713584) (lf 202317723713584)) (lf 963856091224653852))) (node (node (node (lf 1409392645) (lf 16107266160) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 1144031961552699444) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 16442900502) (lf 6375989319) (lf 6375989319)) (node (lf 3162371) (lf 10067099670) (lf 3162371) (lf 3162371))) (node (node (lf 253969) (lf 85767947190300) (lf 253969) (lf 253969)) (node (lf 11215841098488869093392) (lf 131955086458956) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5973401685) (lf 1130500274902138922) (lf 5973401685) (lf 5973401685)) (node (lf 3473717) (lf 118759067680816) (lf 3473717) (lf 3473717))) (node (node (lf 47832447049751) (lf 117653515960360) (lf 47832447049751) (lf 47832447049751)) (node (lf 1597507) (lf 8486457149184428113996) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 138004682096720) (lf 1892455) (lf 1892455)) (lf 3457383)) (node (node (lf 720662262378037388) (lf 126455380754476) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8486466157489772093574) (lf 1130500272620437512) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2007267) (lf 82472767504396) (lf 2007267) (lf 2007267)) (lf 116557292929064))) (node (node (node (lf 1105927) (lf 963886874261880843) (lf 1105927) (lf 1105927)) (node (lf 1035927981061849222) (lf 12214681654) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 101553901283135817486237712) (lf 16845586458) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3260681) (lf 91270202834976) (lf 3260681) (lf 3260681))) (node (node (lf 927828394321723526) (lf 112160655638556) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 3557072917) (lf 139652339056726) (lf 3557072917) (lf 3557072917)) (node (lf 14564368585) (lf 1130514568956166192) (lf 14564368585) (lf 14564368585)) (node (lf 3227975) (lf 130854232637534) (lf 3227975) (lf 3227975))) (node (node (lf 10805764233) (lf 16643981352) (lf 10805764233) (lf 10805764233)) (node (lf 46734412128323) (lf 9372062994310682837068) (lf 46734412128323) (lf 46734412128323)) (node (lf 9076870067985174806694) (lf 7969660047360073564168) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3252619)) (node (node (lf 10805829787) (lf 9371981911925203976236) (lf 10805829787) (lf 10805829787)) (node (lf 110514274869385) (lf 1130488178260787212) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007253) (lf 118756651761676) (lf 2007253) (lf 2007253)) (lf 425995)))) (node (node (node (node (lf 286727) (lf 100064887128118) (lf 286727) (lf 286727)) (node (lf 2886000675) (lf 868404) (lf 2886000675) (lf 2886000675)) (node (lf 113263389532298) (lf 1130491477332590612) (lf 113263389532298) (lf 113263389532298)) (node (lf 16577781943) (lf 891794096388620308) (lf 16577781943) (lf 16577781943))) (node (node (lf 1138699) (lf 1144040757645852683) (lf 1138699) (lf 1138699)) (node (lf 3020251173) (lf 1026920777310224438) (lf 3020251173) (lf 3020251173)) (node (lf 119311307530437) (lf 1130496975964553252) (lf 119311307530437) (lf 119311307530437)) (node (lf 3277079) (lf 891802892481642532) (lf 3277079) (lf 3277079))) (node (node (lf 1543675923) (lf 963856088204754972) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 139654620758136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376071249) (lf 1130512370872401982) (lf 6376071249) (lf 6376071249)) (node (lf 3375445) (lf 972888576495386698) (lf 3375445) (lf 3375445))) (node (node (lf 972878685320429704) (lf 1117018059967332392) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 117111747289221) (lf 9372026971011221946454) (lf 117111747289221) (lf 117111747289221)) (node (lf 110621361578709332299202606) (lf 747672311242735624) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 774704900767711239))) (node (node (node (lf 1597575) (lf 14362435670) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 1080976068271767604) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713499443340) (lf 1130493676490096662) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007261) (lf 93468555034646) (lf 2007261) (lf 2007261))) (node (node (lf 95118293082253) (lf 7822194192156302082076) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228259887) (lf 125357748158536) (lf 4228259887) (lf 4228259887)) (node (lf 47834326425623) (lf 138001058676774) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260711) (lf 11140726822) (lf 3260711) (lf 3260711))) (node (node (lf 46732801122309) (lf 94564040146984) (lf 46732801122309) (lf 46732801122309)) (node (lf 17114325151) (lf 109958277054536) (lf 17114325151) (lf 17114325151)) (node (lf 15504007363) (lf 1130534361642156102) (lf 15504007363) (lf 15504007363)) (lf 3408225)) (node (node (lf 2214830107) (lf 94565113954348) (lf 2214830107) (lf 2214830107)) (node (lf 98531217821735768226848774) (lf 1144050653250650218) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175186096) (lf 108860778528776) (lf 16175186096) (lf 16175186096)) (lf 1144000076319801372))) (node (node (node (lf 4630683653) (lf 17046757502) (lf 4630683653) (lf 4630683653)) (node (lf 30239724199971) (lf 1117018059967332404) (lf 30239724199971) (lf 30239724199971)) (node (lf 16040714443) (lf 1130493676758532122) (lf 16040714443) (lf 16040714443)) (node (lf 3227907) (lf 972878684917268506) (lf 3227907) (lf 3227907))) (node (node (lf 647199) (lf 1144000075715215388) (lf 647199) (lf 647199)) (node (lf 11216124826914660876304) (lf 14227816532) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8120901719) (lf 1130512369530224682) (lf 8120901719) (lf 8120901719)) (node (lf 3424567) (lf 107764488208452) (lf 3424567) (lf 3424567))) (node (node (lf 10256777044239291965446) (lf 139646432870440) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 5570617411) (lf 9371900864724097204300) (lf 5570617411) (lf 5570617411)) (node (lf 13208400242012121219142) (lf 16846094424) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3457387)) (node (node (lf 990879889489035404) (lf 139649520484396) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 48933166964805) (lf 1103490769484300296) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023651) (lf 7969714092754625363980) (lf 2023651) (lf 2023651)) (lf 9329000488))) (node (node (node (lf 581639) (lf 1117009264881107028) (lf 581639) (lf 581639)) (node (lf 26940786647049) (lf 7527172402059630149686) (lf 26940786647049) (lf 26940786647049)) (node (lf 5704933443) (lf 1130496975696117792) (lf 5704933443) (lf 5704933443)) (node (lf 3195149) (lf 891800693458386976) (lf 3195149) (lf 3195149))) (node (node (lf 3288473613) (lf 125354795368476) (lf 3288473613) (lf 3288473613)) (node (lf 11437260579116744491030) (lf 16107044954) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232909840411) (lf 1130522265537675312) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457353) (lf 891820483728162884) (lf 3457353) (lf 3457353))) (node (node (lf 14563860617) (lf 1026930672914726952) (lf 14563860617) (lf 14563860617)) (node (lf 55531042054213) (lf 116555346821204) (lf 55531042054213) (lf 55531042054213)) (node (lf 1630361895557480490) (lf 82472499068936) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3449251)) (node (node (lf 12819095707) (lf 900819985864507444) (lf 12819095707) (lf 12819095707)) (node (lf 972888033719779464) (lf 1130494775330652172) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8121147479) (lf 6051225691885624573972) (lf 8121147479) (lf 8121147479)) (lf 112155286732811)))) (node (node (node (node (lf 548875) (lf 1144014369970962486) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 918844280247222324) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921925) (lf 1130496974890811412) (lf 44535388921925) (lf 44535388921925)) (node (lf 206716307161176) (lf 972858889681436692) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 614411) (lf 774704900767809564) (lf 614411) (lf 614411)) (node (lf 3020201997) (lf 1144014369366687798) (lf 3020201997) (lf 3020201997)) (node (lf 119311307415701) (lf 1130507971080994852) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195163) (lf 130852890460196) (lf 3195163) (lf 3195163))) (node (node (lf 10403094675) (lf 85769021243420) (lf 10403094675) (lf 10403094675)) (node (lf 16711622839) (lf 918844282260521032) (lf 16711622839) (lf 16711622839)) (node (lf 193520355442768) (lf 16443228222) (lf 193520355442768) (lf 193520355442768)) (node (lf 3490133) (lf 130855440597066) (lf 3490133) (lf 3490133))) (node (node (lf 10404098780955983101962) (lf 131948912394280) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 7822338331541218279556) (lf 126450951569498) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 140203773452495) (lf 96766150443016) (lf 140203773452495) (lf 140203773452495)) (lf 85765396856843))) (node (node (node (lf 1597587) (lf 1138778) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 1035944469373550644) (lf 55528894341157) (lf 55528894341157)) (node (lf 1695823) (lf 138001058545686) (lf 1695823) (lf 1695823)) (node (lf 1720444884563640414) (lf 855766398881218582) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 112710479093893) (lf 774704904928591900) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468971) (lf 136352864600136) (lf 7449468971) (lf 7449468971)) (node (lf 119311441649815) (lf 1130514568285077542) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195179) (lf 1071947978162028582) (lf 3195179) (lf 3195179))) (node (node (lf 14295408787) (lf 1080958476085461032) (lf 14295408787) (lf 14295408787)) (node (lf 12819308705) (lf 8855473093253559795784) (lf 12819308705) (lf 12819308705)) (node (lf 195719848542244) (lf 16443326538) (lf 195719848542244) (lf 195719848542244)) (lf 3375461)) (node (node (lf 2214830093) (lf 8412535047308448284716) (lf 2214830093) (lf 2214830093)) (node (lf 127007083520195) (lf 1130485978969063432) (lf 127007083520195) (lf 127007083520195)) (node (lf 974931) (lf 9127460872) (lf 974931) (lf 974931)) (lf 9060122664))) (node (node (node (lf 11074084997) (lf 109960223211592) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 1144046255204073524) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62127843434569) (lf 138001058578458) (lf 62127843434569) (lf 62127843434569)) (node (lf 3318163) (lf 972862188216320026) (lf 3318163) (lf 3318163))) (node (node (lf 1187975) (lf 7822239228152575868956) (lf 1187975) (lf 1187975)) (node (lf 16174686353) (lf 136353669906516) (lf 16174686353) (lf 16174686353)) (node (lf 8120901705) (lf 138000118562858) (lf 8120901705) (lf 8120901705)) (node (lf 3350935) (lf 13289062470) (lf 3350935) (lf 3350935))) (node (node (lf 12282224791) (lf 13690830888) (lf 12282224791) (lf 12282224791)) (node (lf 15235326147) (lf 1035940071327088716) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941351) (lf 138004682096734) (lf 135805726941351) (lf 135805726941351)) (lf 3375473)) (node (node (lf 4228128799) (lf 9371900847131911159852) (lf 4228128799) (lf 4228128799)) (node (lf 48933166964745) (lf 1103500665089097736) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056403) (lf 882806691430170636) (lf 2056403) (lf 2056403)) (lf 94567060111404))) (node (node (node (lf 1630343) (lf 1035945571099918422) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 7896125297933001785398) (lf 1400875) (lf 1400875)) (node (lf 14430150867) (lf 1130512368859136032) (lf 14430150867) (lf 14430150867)) (node (lf 3162383) (lf 118757993938976) (lf 3162383) (lf 3162383))) (node (node (lf 5435957257) (lf 136349911810076) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503480342) (lf 131956697071716) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1558295504352788506) (lf 1130534360165761072) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244363) (lf 13153992772) (lf 3244363) (lf 3244363))) (node (node (lf 14563942549) (lf 1080976068271767592) (lf 14563942549) (lf 14563942549)) (node (lf 112713432342723) (lf 1080980466318524500) (lf 112713432342723) (lf 112713432342723)) (node (lf 62129856929871) (lf 6493974564656153624584) (lf 62129856929871) (lf 62129856929871)) (lf 3187075)) (node (node (lf 2214846493) (lf 100061598367796) (lf 2214846493) (lf 2214846493)) (node (lf 118760746287240) (lf 138001058463756) (lf 118760746287240) (lf 118760746287240)) (node (lf 8523800631) (lf 7969687075554907602964) (lf 8523800631) (lf 8523800631)) (lf 9060433972)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13422911560) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 1035937872303685684) (lf 12013854883) (lf 12013854883)) (node (lf 1495239061920104516) (lf 1130514567077117972) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 136905775325369) (lf 693636812295585814) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1663115) (lf 954848888546983964) (lf 1663115) (lf 1663115)) (node (lf 97318390243469) (lf 9371981917422762115126) (lf 97318390243469) (lf 97318390243469)) (node (lf 9002984002601856041108) (lf 137999715794980) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3211553) (lf 96768163708966) (lf 3211553) (lf 3211553))) (node (node (lf 12013723795) (lf 8855464061865049227292) (lf 12013723795) (lf 12013723795)) (node (lf 368669) (lf 954873079279550536) (lf 368669) (lf 368669)) (node (lf 6913040483) (lf 134703328395332) (lf 6913040483) (lf 6913040483)) (node (lf 3490135) (lf 14496284760) (lf 3490135) (lf 3490135))) (node (node (lf 87421711769747) (lf 1144046255204073512) (lf 87421711769747) (lf 87421711769747)) (node (lf 8412670172896167501956) (lf 131948912394330) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 139654017630414) (lf 12349145096) (lf 139654017630414) (lf 139654017630414)) (lf 10470088732))) (node (node (node (lf 872488965) (lf 868359) (lf 872488965) (lf 872488965)) (node (lf 94569074278532) (lf 117653784674356) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449747535) (lf 137998776270870) (lf 7449747535) (lf 7449747535)) (node (lf 140204511772910) (lf 111060741341206) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 7526974222789667537028) (lf 900805692213329948) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 13690945612) (lf 1450033) (lf 1450033)) (node (lf 9076770979996205891734) (lf 137999850127398) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244337) (lf 11409276970) (lf 3244337) (lf 3244337))) (node (node (lf 14295408773) (lf 426024) (lf 14295408773) (lf 14295408773)) (node (lf 12752191664) (lf 9150666034429723279432) (lf 12752191664) (lf 12752191664)) (node (lf 134155788370116) (lf 16442441808) (lf 134155788370116) (lf 134155788370116)) (lf 3506533)) (node (node (lf 121506572230797) (lf 116559775957036) (lf 121506572230797) (lf 121506572230797)) (node (lf 127008023109831) (lf 1130493675550572552) (lf 127008023109831) (lf 127008023109831)) (node (lf 679987) (lf 1071931485487611912) (lf 679987) (lf 679987)) (lf 1138728))) (node (node (node (lf 13221601413) (lf 1144024265575612488) (lf 13221601413) (lf 13221601413)) (node (lf 100066766635142) (lf 117659958689846) (lf 100066766635142) (lf 100066766635142)) (node (lf 7583965261) (lf 1130514567479771162) (lf 7583965261) (lf 7583965261)) (node (lf 3383707) (lf 90170691190816) (lf 3383707) (lf 3383707))) (node (node (lf 1695883) (lf 8486322014807327686684) (lf 1695883) (lf 1695883)) (node (lf 12282388643) (lf 126458199326806) (lf 12282388643) (lf 12282388643)) (node (lf 136903762043081) (lf 138001058758704) (lf 136903762043081) (lf 136903762043081)) (node (lf 3293509) (lf 1507408) (lf 3293509) (lf 3293509))) (node (node (lf 10805764245) (lf 15301640232) (lf 10805764245) (lf 10805764245)) (node (lf 14161633475) (lf 8486529206778466173004) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720846502) (lf 630578719991365640) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3482023)) (node (node (lf 6375596059) (lf 9150611975841031946284) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852041) (lf 16845438984) (lf 48933703852041) (lf 48933703852041)) (node (lf 1728691) (lf 12349177868) (lf 1728691) (lf 1728691)) (lf 1026915282100977708))) (node (node (node (lf 9740061023700435124228) (lf 126450683035659) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 10994736874783047434250) (lf 9150503894947532996662) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14430134419) (lf 1103500666699710496) (lf 14430134419) (lf 14430134419)) (node (lf 3293455) (lf 747687703466000420) (lf 3293455) (lf 3293455))) (node (node (lf 9731940489) (lf 8855337961075482624028) (lf 9731940489) (lf 9731940489)) (node (lf 101717107859607) (lf 131956831289446) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510263619740) (lf 138002266783818) (lf 121510263619740) (lf 121510263619740)) (node (lf 3375437) (lf 111063962566726) (lf 3375437) (lf 3375437))) (node (node (lf 12416458889) (lf 1117009263874179112) (lf 12416458889) (lf 12416458889)) (node (lf 125907840311491) (lf 1026938369496268886) (lf 125907840311491) (lf 125907840311491)) (node (lf 69826572574799) (lf 87970057289736) (lf 69826572574799) (lf 69826572574799)) (lf 3383707)) (node (node (lf 10805829789) (lf 1144014369366392884) (lf 10805829789) (lf 10805829789)) (node (lf 58829979639883) (lf 1130514566540247052) (lf 58829979639883) (lf 58829979639883)) (node (lf 17114800375) (lf 7305658332095684329492) (lf 17114800375) (lf 17114800375)) (lf 139647037456436))))) (node (node (node (node (node (lf 155653) (lf 954863185621057590) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 737332) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385788735498) (lf 1130534357749841932) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114783959) (lf 107762072190996) (lf 17114783959) (lf 17114783959))) (node (node (lf 13490004101) (lf 1080990363735162982) (lf 13490004101) (lf 13490004101)) (node (lf 26941055131685) (lf 8486466144289054965814) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531272257522515988) (lf 16845635616) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3162391) (lf 96768029491236) (lf 3162391) (lf 3162391))) (node (node (lf 11879587985) (lf 954848890023739420) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651925158) (lf 17046683754) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8523603999) (lf 2056376) (lf 8523603999) (lf 8523603999)) (node (lf 3211601) (lf 13288325190) (lf 3211601) (lf 3211601))) (node (node (lf 972865490509791368) (lf 131948912263208) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 117111478853765) (lf 9371972927815693402198) (lf 117111478853765) (lf 117111478853765)) (node (lf 69826438324271) (lf 7305658325498614562824) (lf 69826438324271) (lf 69826438324271)) (lf 9060122635))) (node (node (node (lf 1597573) (lf 14362001415) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 963882476215304244) (lf 1351717) (lf 1351717)) (node (lf 121509793849485) (lf 1130534358286712852) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905573990584) (lf 7969741119849947774998) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 81000834017446539126980612) (lf 94568469331996) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96768634421388) (lf 116561655005256) (lf 96768634421388) (lf 96768634421388)) (node (lf 52232775720983) (lf 1130534359360454692) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162407) (lf 7969885243834116915238) (lf 3162407) (lf 3162407))) (node (node (lf 1220629) (lf 11543085096) (lf 1220629) (lf 1220629)) (node (lf 11732696719070564040734) (lf 9150548940839411433544) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15504023779) (lf 138001997611078) (lf 15504023779) (lf 15504023779)) (lf 3318163)) (node (node (lf 1286173) (lf 954857684640104492) (lf 1286173) (lf 1286173)) (node (lf 56630687883331) (lf 9150666050922397696102) (lf 56630687883331) (lf 56630687883331)) (node (lf 202317723467824) (lf 891787498379329544) (lf 202317723467824) (lf 202317723467824)) (lf 85771235835932))) (node (node (node (lf 2483134469) (lf 16644104312) (lf 2483134469) (lf 2483134469)) (node (lf 30239321546787) (lf 126450683035700) (lf 30239321546787) (lf 30239321546787)) (node (lf 7449731143) (lf 16845553686) (lf 7449731143) (lf 7449731143)) (node (lf 3187075) (lf 828750302701420570) (lf 3187075) (lf 3187075))) (node (node (lf 385041) (lf 1035913683047710748) (lf 385041) (lf 385041)) (node (lf 91882494582086001678942224) (lf 136353133035596) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106603593) (lf 138001058709546) (lf 48934106603593) (lf 48934106603593)) (node (lf 3506485) (lf 104465953439806) (lf 3506485) (lf 3506485))) (node (node (lf 10256632915856606773254) (lf 6040223784) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4765294659) (lf 954875278302806092) (lf 4765294659) (lf 4765294659)) (node (lf 61029808365639) (lf 134704670687320) (lf 61029808365639) (lf 61029808365639)) (lf 3359083)) (node (node (lf 990879889489084564) (lf 11543593004) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8486466157489704943750) (lf 138001058430984) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2007251) (lf 828747003226963980) (lf 2007251) (lf 2007251)) (lf 125353386082344))) (node (node (node (lf 73735) (lf 963886877818667092) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 131953610063926) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728595) (lf 1130534358689366042) (lf 1728595) (lf 1728595)) (node (lf 3293449) (lf 891813892027105312) (lf 3293449) (lf 3293449))) (node (node (lf 1187857) (lf 116558702215196) (lf 1187857) (lf 1187857)) (node (lf 1387137825643986964) (lf 15301640282) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711885013) (lf 134701986218032) (lf 16711885013) (lf 16711885013)) (node (lf 3260743) (lf 15973417070) (lf 3260743) (lf 3260743))) (node (node (lf 12416458903) (lf 17046683688) (lf 12416458903) (lf 12416458903)) (node (lf 55530505150531) (lf 963886874530332756) (lf 55530505150531) (lf 55530505150531)) (node (lf 61030076604459) (lf 81372987424776) (lf 61030076604459) (lf 61030076604459)) (lf 3375481)) (node (node (lf 10805829783) (lf 9372026947921477763116) (lf 10805829783) (lf 10805829783)) (node (lf 119310502125705) (lf 1130491476795719692) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023543) (lf 130851279847436) (lf 2023543) (lf 2023543)) (lf 1138740)))) (node (node (node (node (lf 548871) (lf 1080963975456096310) (lf 548871) (lf 548871)) (node (lf 3422871587) (lf 16107044916) (lf 3422871587) (lf 3422871587)) (node (lf 112163810721930) (lf 1103472078591655956) (lf 112163810721930) (lf 112163810721930)) (node (lf 16577650871) (lf 108861583835156) (lf 16577650871) (lf 16577650871))) (node (node (lf 106507) (lf 136348770959466) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 1035927976699183158) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307530389) (lf 1130500274499485732) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293463) (lf 111061680865316) (lf 3293463) (lf 3293463))) (node (node (lf 1812111379) (lf 8412679153700431380508) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 7822338331533634011208) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376071201) (lf 1130514569895690302) (lf 6376071201) (lf 6376071201)) (node (lf 3391829) (lf 118760812511306) (lf 3391829) (lf 3391829))) (node (node (lf 972878685320413320) (lf 1144039658134208552) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 125907840311429) (lf 9372062999808240975958) (lf 125907840311429) (lf 125907840311429)) (node (lf 140203907735783) (lf 91268592222216) (lf 140203907735783) (lf 140203907735783)) (lf 774704900767711243))) (node (node (node (lf 1204363) (lf 737287) (lf 1204363) (lf 1204363)) (node (lf 55528357437477) (lf 1117004865827602484) (lf 55528357437477) (lf 55528357437477)) (node (lf 120960038027404) (lf 1130494776001740822) (lf 120960038027404) (lf 120960038027404)) (node (lf 16779215068) (lf 96767089967126) (lf 16779215068) (lf 16779215068))) (node (node (lf 112710479126669) (lf 7895981168451274506268) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449485359) (lf 126457259802696) (lf 7449485359) (lf 7449485359)) (node (lf 52232641372183) (lf 1130507971215212582) (lf 52232641372183) (lf 52232641372183)) (node (lf 3309863) (lf 972868785286086694) (lf 3309863) (lf 3309863))) (node (node (lf 10182836931262867980292) (lf 1026915279751708712) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 140200551833759) (lf 1080973869248626760) (lf 140200551833759) (lf 140200551833759)) (node (lf 15504007331) (lf 138002265931850) (lf 15504007331) (lf 15504007331)) (lf 3440993)) (node (node (lf 15944730714125) (lf 1116987273641361452) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768159698950) (lf 9372063014101892137072) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175186096) (lf 909801896888844296) (lf 16175186096) (lf 16175186096)) (lf 94560953106439))) (node (node (node (lf 4630814725) (lf 17046683659) (lf 4630814725) (lf 4630814725)) (node (lf 56628540203047) (lf 1144039658134208564) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040714439) (lf 1130494776270176282) (lf 16040714439) (lf 16040714439)) (node (lf 3252619) (lf 12349292570) (lf 3252619) (lf 3252619))) (node (node (lf 647215) (lf 100066027552796) (lf 647215) (lf 647215)) (node (lf 11879686289) (lf 126458065109076) (lf 11879686289) (lf 11879686289)) (node (lf 5973385289) (lf 1130514568553513002) (lf 5973385289) (lf 5973385289)) (node (lf 3244351) (lf 13154844740) (lf 3244351) (lf 3244351))) (node (node (lf 84023517546408279781031942) (lf 12214255656) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13356277955) (lf 8412679180088710447180) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012121219110) (lf 1130534362850115672) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3506539)) (node (node (lf 1302559) (lf 918828889097732140) (lf 1302559) (lf 1302559)) (node (lf 40136939708425) (lf 1130512367248523272) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023635) (lf 7969741114352389636108) (lf 2023635) (lf 2023635)) (lf 131950724382760))) (node (node (node (lf 1122439) (lf 1144030862645379156) (lf 1122439) (lf 1122439)) (node (lf 1333091880732508196) (lf 900819987072614454) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5704933395) (lf 1130500274231050272) (lf 5704933395) (lf 5704933395)) (node (lf 3244301) (lf 108862389141536) (lf 3244301) (lf 3244301))) (node (node (lf 5435957261) (lf 126454307012636) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503578662) (lf 16643981402) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224275530) (lf 138000521216048) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3490121) (lf 7969885260326791331908) (lf 3490121) (lf 3490121))) (node (node (lf 14564139159) (lf 954875276826345512) (lf 14564139159) (lf 14564139159)) (node (lf 55531042086981) (lf 1035944469642133588) (lf 55531042086981) (lf 55531042086981)) (node (lf 1957999) (lf 7305604282303086018568) (lf 1957999) (lf 1957999)) (lf 3473785)) (node (node (lf 12819095703) (lf 918834384642424884) (lf 12819095703) (lf 12819095703)) (node (lf 110514207752328) (lf 1130496974353940492) (lf 110514207752328) (lf 110514207752328)) (node (lf 8121147447) (lf 6125012668180596998164) (lf 8121147447) (lf 8121147447)) (lf 112159514787892)))) (node (node (node (node (lf 286739) (lf 13422362631) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 954873077803057204) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921869) (lf 1130500273425743892) (lf 44535388921869) (lf 44535388921869)) (node (lf 25233924214) (lf 118757188632596) (lf 25233924214) (lf 25233924214))) (node (node (lf 1155211) (lf 85765396955164) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 8486529194683838267446) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510330671253) (lf 1130511269615927332) (lf 121510330671253) (lf 121510330671253)) (node (lf 3277083) (lf 93469628776486) (lf 3277083) (lf 3277083))) (node (node (lf 12013707411) (lf 1080949679992815644) (lf 12013707411) (lf 12013707411)) (node (lf 2039993) (lf 9150503904843137646664) (lf 2039993) (lf 2039993)) (node (lf 193520355442720) (lf 16845881406) (lf 193520355442720) (lf 193520355442720)) (node (lf 3359063) (lf 14496235600) (lf 3359063) (lf 3359063))) (node (node (lf 85232590831888008332066826) (lf 136347495776296) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8412634141899923931268) (lf 1080990361923141722) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139654084813030) (lf 891813890416492552) (lf 139654084813030) (lf 139654084813030)) (lf 85771235524636))) (node (node (node (lf 1597603) (lf 15435874311) (lf 1597603) (lf 1597603)) (node (lf 88255274414894044026257412) (lf 1080980466318344244) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5436465227) (lf 1130507970141470742) (lf 5436465227) (lf 5436465227)) (node (lf 1720444884563640382) (lf 107762206408726) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 112711552835717) (lf 9371720694350722990108) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243495) (lf 139651399532616) (lf 4228243495) (lf 4228243495)) (node (lf 1108004270019068102) (lf 134701315129382) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3309867) (lf 130853024677926) (lf 3309867) (lf 3309867))) (node (node (lf 117108525670547) (lf 1116987273641295912) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819243169) (lf 9371981927318366765128) (lf 12819243169) (lf 12819243169)) (node (lf 1603336999258325028) (lf 16845979722) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391845)) (node (node (lf 88521223397525) (lf 9371765739143089799212) (lf 88521223397525) (lf 88521223397525)) (node (lf 118211393167559) (lf 1130488177992351752) (lf 118211393167559) (lf 118211393167559)) (node (lf 974899) (lf 972852292611670024) (lf 974899) (lf 974899)) (lf 3489988619))) (node (node (node (lf 13221568645) (lf 1026930675263766600) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952419553286) (lf 109963377180726) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7583965263) (lf 1130507970409906202) (lf 7583965263) (lf 7583965263)) (node (lf 3350935) (lf 118757591285786) (lf 3350935) (lf 3350935))) (node (node (lf 1302673) (lf 7896026204447548293148) (lf 1302673) (lf 1302673)) (node (lf 131953275011216) (lf 139652204838996) (lf 131953275011216) (lf 131953275011216)) (node (lf 119311441764553) (lf 16443064362) (lf 119311441764553) (lf 119311441764553)) (node (lf 3547567) (lf 111063023091786) (lf 3547567) (lf 3547567))) (node (node (lf 14429708439) (lf 14227767336) (lf 14429708439) (lf 14429708439)) (node (lf 13624729795) (lf 112157300310092) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 16443621486) (lf 131407143297191) (lf 131407143297191)) (lf 3408241)) (node (node (lf 6375612447) (lf 8412679162496524402732) (lf 6375612447) (lf 6375612447)) (node (lf 48933703852101) (lf 1130522262853320712) (lf 48933703852101) (lf 48933703852101)) (node (lf 2056371) (lf 909828289194442764) (lf 2056371) (lf 2056371)) (lf 94567328546860))) (node (node (node (lf 1122313) (lf 1035945568885194763) (lf 1122313) (lf 1122313)) (node (lf 10994466657705893576714) (lf 918834385582129206) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14295916739) (lf 1130514567882424352) (lf 14295916739) (lf 14295916739)) (node (lf 3211535) (lf 10738188320) (lf 3211535) (lf 3211535))) (node (node (lf 3288604689) (lf 139648446742556) (lf 3288604689) (lf 3288604689)) (node (lf 101717107957927) (lf 136354743648356) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832804045) (lf 138001461477438) (lf 14832804045) (lf 14832804045)) (node (lf 3260747) (lf 118760409858116) (lf 3260747) (lf 3260747))) (node (node (lf 12416360585) (lf 1117004865827602472) (lf 12416360585) (lf 12416360585)) (node (lf 117111478853827) (lf 1144030862041235540) (lf 117111478853827) (lf 117111478853827)) (node (lf 62129856929839) (lf 828750301493461000) (lf 62129856929839) (lf 62129856929839)) (lf 3219847)) (node (node (lf 2214830097) (lf 1026920777309929524) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 1130507969470382092) (lf 1663051) (lf 1663051)) (node (lf 7986798679) (lf 84672327663636) (lf 7986798679) (lf 7986798679)) (lf 125353386082356)))) (node (node (node (node (lf 1106053) (lf 13691347020) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 1080973869248479284) (lf 15235080355) (lf 15235080355)) (node (lf 1495239061920104460) (lf 137998642053140) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 136905708437720) (lf 84672461881366) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1155085) (lf 85769020833820) (lf 1155085) (lf 1155085)) (node (lf 792728653582860428) (lf 1080963973644107830) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002017000365523092) (lf 1103500666968145956) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244321) (lf 891813892429758502) (lf 3244321) (lf 3244321))) (node (node (lf 14161207443) (lf 9371972895929856196636) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 8855392028460266979400) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 16443277380) (lf 7181475939) (lf 7181475939)) (node (lf 3391835) (lf 1071975465952723032) (lf 3391835) (lf 3391835))) (node (node (lf 711654513434574986) (lf 819749693805723692) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1630279) (lf 139646433312858) (lf 1630279) (lf 1630279)) (node (lf 1974385) (lf 7305793433487435923464) (lf 1974385) (lf 1974385)) (lf 10469212171))) (node (node (node (lf 1409359877) (lf 1106026) (lf 1409359877) (lf 1409359877)) (node (lf 125355869642914) (lf 1026938369496236084) (lf 125355869642914) (lf 125355869642914)) (node (lf 5302214727) (lf 1103500666028621846) (lf 5302214727) (lf 5302214727)) (node (lf 1148555360443678910) (lf 10066984982) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 7527046280383705464964) (lf 918820090991247388) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695688745) (lf 125358016593996) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108004270018969750) (lf 16443031590) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3260721) (lf 972878686393663536) (lf 3260721) (lf 3260721))) (node (node (lf 117108525670533) (lf 109955995041832) (lf 117108525670533) (lf 117108525670533)) (node (lf 12752191648) (lf 9372026963314640552008) (lf 12752191648) (lf 12752191648)) (node (lf 134155788370084) (lf 16845094992) (lf 134155788370084) (lf 134155788370084)) (lf 3359079)) (node (node (lf 88521223348365) (lf 117659287601196) (lf 88521223348365) (lf 88521223348365)) (node (lf 7896134315035445444742) (lf 1130494775062216712) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1666396739890462770) (lf 130851011411976) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 109960223064104))) (node (node (node (lf 11074183301) (lf 112159514902604) (lf 11074183301) (lf 11074183301)) (node (lf 126455045701766) (lf 12214550582) (lf 126455045701766) (lf 126455045701766)) (node (lf 7583965257) (lf 137999044706330) (lf 7583965257) (lf 7583965257)) (node (lf 3178761) (lf 6494001599448057430048) (lf 3178761) (lf 3178761))) (node (node (lf 1302663) (lf 819740901202378780) (lf 1302663) (lf 1302663)) (node (lf 12282388627) (lf 14362165334) (lf 12282388627) (lf 12282388627)) (node (lf 14564384969) (lf 1130507971886301232) (lf 14564384969) (lf 14564384969)) (node (lf 3342661) (lf 118759604600920) (lf 3342661) (lf 3342661))) (node (node (lf 10134659209) (lf 15435874344) (lf 10134659209) (lf 10134659209)) (node (lf 15235375299) (lf 1117004865827848268) (lf 15235375299) (lf 15235375299)) (node (lf 1071983720075411622) (lf 828743704423596040) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359091)) (node (node (lf 4228112407) (lf 9371972904725949218860) (lf 4228112407) (lf 4228112407)) (node (lf 12101460473106039095364) (lf 1130534357481406472) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 9224480056518695862450) (lf 108861046964236) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1116987274916986924))) (node (node (node (lf 9740205138888510980100) (lf 136348502523994) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11544125578) (lf 9371864823832450269238) (lf 11544125578) (lf 11544125578)) (node (lf 963886882651390098) (lf 1130522264463933472) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3326223) (lf 7969741127546529169444) (lf 3326223) (lf 3326223))) (node (node (lf 10805715085) (lf 8486421093999130017820) (lf 10805715085) (lf 10805715085)) (node (lf 105015642841255) (lf 136354877866086) (lf 105015642841255) (lf 105015642841255)) (node (lf 6376087639) (lf 16845832272) (lf 6376087639) (lf 6376087639)) (node (lf 3391821) (lf 972886377069412422) (lf 3391821) (lf 3391821))) (node (node (lf 14563942537) (lf 117653784674344) (lf 14563942537) (lf 14563942537)) (node (lf 125908377182403) (lf 117654858448982) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826572574767) (lf 828752500516749320) (lf 69826572574767) (lf 69826572574767)) (lf 3408255)) (node (node (lf 1319071) (lf 13422362676) (lf 1319071) (lf 1319071)) (node (lf 58829979607107) (lf 137998105182220) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712130791) (lf 747678908312502292) (lf 16712130791) (lf 16712130791)) (lf 12214919222))))) (node (node (node (node (node (lf 286725) (lf 963870384875814966) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 15301640244) (lf 2617548835) (lf 2617548835)) (node (lf 927853687049044106) (lf 1130485979774369812) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17114783927) (lf 891794095449096212) (lf 17114783927) (lf 17114783927))) (node (node (lf 13490069641) (lf 1117019160485757030) (lf 13490069641) (lf 13490069641)) (node (lf 3288703019) (lf 9150548930943806783542) (lf 3288703019) (lf 3288703019)) (node (lf 1531270608053633044) (lf 1130534359092019232) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211543) (lf 101166076379172) (lf 3211543) (lf 3211543))) (node (node (lf 792721505079361672) (lf 8855392004271011168284) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 9076653869361651925142) (lf 136355548954736) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364451415) (lf 138004682702958) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244369) (lf 130855172161606) (lf 3244369) (lf 3244369))) (node (node (lf 972878685320429716) (lf 136347495645224) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 125907571875973) (lf 9150621006130030886998) (lf 125907571875973) (lf 125907571875973)) (node (lf 69826438291535) (lf 747672310303211528) (lf 69826438291535) (lf 69826438291535)) (lf 136348502523915))) (node (node (node (lf 1204359) (lf 14362402902) (lf 1204359) (lf 1204359)) (node (lf 29139809902627) (lf 112156226453556) (lf 29139809902627) (lf 29139809902627)) (node (lf 121509793800333) (lf 1130488178931875862) (lf 121509793800333) (lf 121509793800333)) (node (lf 2089211) (lf 747680007824130070) (lf 2089211) (lf 2089211))) (node (node (lf 81000834017453136398098442) (lf 7379472334386467536924) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288719403) (lf 117661166649416) (lf 3288719403) (lf 3288719403)) (node (lf 48934106488855) (lf 1130496976098770982) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211559) (lf 891803991993270310) (lf 3211559) (lf 3211559))) (node (node (lf 46732801122323) (lf 900814488306286632) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819292319) (lf 9371909869724328706120) (lf 12819292319) (lf 12819292319)) (node (lf 15369789635) (lf 16443293766) (lf 15369789635) (lf 15369789635)) (lf 3342687)) (node (node (lf 18143888236565) (lf 94564040212524) (lf 18143888236565) (lf 18143888236565)) (node (lf 98530627489893313900199942) (lf 9372063008604333998182) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1974510) (lf 7969885227341442498568) (lf 1974510) (lf 1974510)) (lf 85769020735499))) (node (node (node (lf 4630618117) (lf 16643981323) (lf 4630618117) (lf 4630618117)) (node (lf 30239724216359) (lf 131948912263220) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449862223) (lf 1130534358420930582) (lf 7449862223) (lf 7449862223)) (node (lf 3195139) (lf 7969714100451206758426) (lf 3195139) (lf 3195139))) (node (node (lf 253959) (lf 85769020932124) (lf 253959) (lf 253959)) (node (lf 11216124826914795126800) (lf 139651667968076) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426882133) (lf 1130507971483648042) (lf 66526426882133) (lf 66526426882133)) (node (lf 3522869) (lf 12752191550) (lf 3522869) (lf 3522869))) (node (node (lf 10256777031044682629126) (lf 131948911951912) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 5033730115) (lf 8855392030659290234956) (lf 5033730115) (lf 5033730115)) (node (lf 56631493189671) (lf 138003205570648) (lf 56631493189671) (lf 56631493189671)) (lf 3391851)) (node (node (lf 990879889489084556) (lf 131952938975276) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1646665) (lf 1130507969201946632) (lf 1646665) (lf 1646665)) (node (lf 2007219) (lf 7969687071156861091852) (lf 2007219) (lf 2007219)) (lf 126450682626059))) (node (node (node (lf 188423) (lf 1026937272333533268) (lf 188423) (lf 188423)) (node (lf 22542605918217) (lf 136351656640566) (lf 22542605918217) (lf 22542605918217)) (node (lf 5839167571) (lf 1130493677161185312) (lf 5839167571) (lf 5839167571)) (node (lf 3326217) (lf 972878685319921696) (lf 3326217) (lf 3326217))) (node (node (lf 1140957193) (lf 117658213859356) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 15435874394) (lf 1499191) (lf 1499191)) (node (lf 16711885001) (lf 138000521101360) (lf 16711885001) (lf 16711885001)) (node (lf 3293511) (lf 972881979425620030) (lf 3293511) (lf 3293511))) (node (node (lf 14563942551) (lf 918844280247222312) (lf 14563942551) (lf 14563942551)) (node (lf 46734412161093) (lf 8855401042256591503444) (lf 46734412161093) (lf 46734412161093)) (node (lf 1630363545429098570) (lf 7305586267904576503816) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3408249)) (node (node (lf 12819112095) (lf 9372062976718496792620) (lf 12819112095) (lf 12819112095)) (node (lf 119310502109321) (lf 1130493675819008012) (lf 119310502109321) (lf 119310502109321)) (node (lf 8523817079) (lf 675621314274443284) (lf 8523817079) (lf 8523817079)) (lf 109960223064116)))) (node (node (node (node (lf 155659) (lf 1116992772206690358) (lf 155659) (lf 155659)) (node (lf 6644097059) (lf 16643981364) (lf 6644097059) (lf 6644097059)) (node (lf 113263322349706) (lf 1130493676355878932) (lf 113263322349706) (lf 113263322349706)) (node (lf 9372063017957162926262) (lf 972858889278717972) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 221195) (lf 139646433312775) (lf 221195) (lf 221195)) (node (lf 3288703013) (lf 100062672404534) (lf 3288703013) (lf 3288703013)) (node (lf 121510599237829) (lf 138001058660388) (lf 121510599237829) (lf 121510599237829)) (node (lf 3326231) (lf 972867685774458916) (lf 3326231) (lf 3326231))) (node (node (lf 1812127763) (lf 9371909845535072895004) (lf 1812127763) (lf 1812127763)) (node (lf 1515703) (lf 918844281186779208) (lf 1515703) (lf 1515703)) (node (lf 6376005665) (lf 138001460625470) (lf 6376005665) (lf 6376005665)) (node (lf 3424597) (lf 13556760650) (lf 3424597) (lf 3424597))) (node (node (lf 1269787) (lf 126450951569448) (lf 1269787) (lf 1269787)) (node (lf 125908377182341) (lf 1035953265466703962) (lf 125908377182341) (lf 125908377182341)) (node (lf 132507192058063) (lf 828759097586614280) (lf 132507192058063) (lf 132507192058063)) (lf 774704907143184412))) (node (node (node (lf 1335435) (lf 1106010) (lf 1335435) (lf 1335435)) (node (lf 55528894308389) (lf 1144026463994478644) (lf 55528894308389) (lf 55528894308389)) (node (lf 990904631520952460) (lf 1130496975025029142) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2089087) (lf 101165136855062) (lf 2089087) (lf 2089087))) (node (node (lf 112711552868493) (lf 774704903854850076) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154468903) (lf 13422641224) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151174) (lf 1103489671985922086) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3457321) (lf 118758396592166) (lf 3457321) (lf 3457321))) (node (node (lf 10182981046450943836164) (lf 1035922479140667432) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 139650796011678) (lf 1144024264971337800) (lf 139650796011678) (lf 139650796011678)) (node (lf 1876069) (lf 1130522267282505802) (lf 1876069) (lf 1876069)) (lf 3490145)) (node (node (lf 18143888187405) (lf 1144008871808237612) (lf 18143888187405) (lf 18143888187405)) (node (lf 113812943986883) (lf 1130480481410842632) (lf 113812943986883) (lf 113812943986883)) (node (lf 1974448) (lf 972852292208951304) (lf 1974448) (lf 1974448)) (lf 94560953106443))) (node (node (node (lf 9463472261) (lf 17046790270) (lf 9463472261) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 1080990361923141684) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130855776895174) (lf 1130496975293464602) (lf 130855776895174) (lf 130855776895174)) (node (lf 3260675) (lf 855768597904474138) (lf 3260675) (lf 3260675))) (node (node (lf 81605370723245044590002182) (lf 7379517370382741323804) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16174686381) (lf 14227947604) (lf 16174686381) (lf 16174686381)) (node (lf 8120901717) (lf 138000118448170) (lf 8120901717) (lf 8120901717)) (node (lf 3277119) (lf 108863999836230) (lf 3277119) (lf 3277119))) (node (node (lf 12282159251) (lf 100061598367784) (lf 12282159251) (lf 12282159251)) (node (lf 13624713411) (lf 9150548943038434689100) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526567) (lf 2007134) (lf 131407143526567) (lf 131407143526567)) (lf 3285391)) (node (node (lf 2214846491) (lf 9371864818334892130348) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852103) (lf 1130514566271811592) (lf 48933703852103) (lf 48933703852103)) (node (lf 2023603) (lf 91268860657676) (lf 2023603) (lf 2023603)) (lf 136348502523944))) (node (node (node (lf 1237127) (lf 117656804606038) (lf 1237127) (lf 1237127)) (node (lf 1333088032240467976) (lf 8486403093894271664182) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 6107619411) (lf 138001058627616) (lf 6107619411) (lf 6107619411)) (node (lf 3260685) (lf 10738073632) (lf 3260685) (lf 3260685))) (node (node (lf 2214731785) (lf 10469851164) (lf 2214731785) (lf 2214731785)) (node (lf 11437512784544503578646) (lf 17046683738) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224275482) (lf 16443113520) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162443) (lf 108864805060676) (lf 3162443) (lf 3162443))) (node (node (lf 10805747849) (lf 1026932871938015272) (lf 10805747849) (lf 10805747849)) (node (lf 97926090784102505085681668) (lf 8855473099850629562452) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129856929895) (lf 6051252706886319079432) (lf 62129856929895) (lf 62129856929895)) (lf 3506553)) (node (node (lf 855771900802187414) (lf 954863182198259764) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 972888033719779464) (lf 1103478675124649996) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8523800679) (lf 6493947549655459119124) (lf 8523800679) (lf 8523800679)) (lf 116557292929076)))) (node (node (node (node (lf 548883) (lf 13422878792) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 963880277192015924) (lf 15235063971) (lf 15235063971)) (node (lf 42336231399437) (lf 1130507970007253012) (lf 42336231399437) (lf 42336231399437)) (node (lf 206716307161176) (lf 130851816718356) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1269899) (lf 10469310492) (lf 1269899) (lf 1269899)) (node (lf 97318390292621) (lf 1035927976967716918) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002018649834406084) (lf 1130512369127571492) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293467) (lf 828759099599880230) (lf 3293467) (lf 3293467))) (node (node (lf 14161191059) (lf 1116978477548650524) (lf 14161191059) (lf 14161191059)) (node (lf 434221) (lf 7896161336625625464904) (lf 434221) (lf 434221)) (node (lf 193519952724000) (lf 1130534361105285182) (lf 193519952724000) (lf 193519952724000)) (node (lf 3408215) (lf 770128) (lf 3408215) (lf 3408215))) (node (node (lf 10404368998033204142090) (lf 139646433312808) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 8412670170696942895236) (lf 1117019159478976602) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131957436235982) (lf 101164197216264) (lf 131957436235982) (lf 131957436235982)) (lf 819740903416971292))) (node (node (node (lf 7158066364012550996100) (lf 15436144742) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 1117009263874179124) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465223) (lf 1130512368188047382) (lf 5436465223) (lf 5436465223)) (node (lf 1720444884563509310) (lf 891795195900248086) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 112711552966797) (lf 819740897712701468) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468967) (lf 116561923440716) (lf 7449468967) (lf 7449468967)) (node (lf 972895731106496662) (lf 137999850012710) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3178801) (lf 12349423658) (lf 3178801) (lf 3178801))) (node (node (lf 10537312389) (lf 1144008871808172072) (lf 10537312389) (lf 10537312389)) (node (lf 12416589985) (lf 1080973869248757832) (lf 12416589985) (lf 12416589985)) (node (lf 195719848296484) (lf 1130534361910591562) (lf 195719848296484) (lf 195719848296484)) (lf 3424613)) (node (node (lf 88521223397517) (lf 109962706092076) (lf 88521223397517) (lf 88521223397517)) (node (lf 127007486189767) (lf 1130491476527284232) (lf 127007486189767) (lf 127007486189767)) (node (lf 811091) (lf 118756383326216) (lf 811091) (lf 811091)) (lf 327687))) (node (node (node (lf 10000375941) (lf 1035937874518523976) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 112162400469046) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436448841) (lf 1130511268944838682) (lf 5436448841) (lf 5436448841)) (node (lf 3482023) (lf 6125057710773940551712) (lf 3482023) (lf 3482023))) (node (node (lf 1695889) (lf 819740900128636956) (lf 1695889) (lf 1695889)) (node (lf 1466419) (lf 14362034262) (lf 1466419) (lf 1466419)) (node (lf 136903762043093) (lf 16845717546) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195205) (lf 13557497930) (lf 3195205) (lf 3195205))) (node (node (lf 14429905047) (lf 14362001448) (lf 14429905047) (lf 14429905047)) (node (lf 14161600707) (lf 1080976068271882316) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 16846274670) (lf 135805189808295) (lf 135805189808295)) (lf 3441009)) (node (node (lf 2080595991) (lf 94565114265644) (lf 2080595991) (lf 2080595991)) (node (lf 44535120437257) (lf 137997836861448) (lf 44535120437257) (lf 44535120437257)) (node (lf 1859795) (lf 101164465651724) (lf 1859795) (lf 1859795)) (lf 11543863340))) (node (node (node (lf 40134925950981) (lf 1117010364392734806) (lf 40134925950981) (lf 40134925950981)) (node (lf 90068884478223274941366282) (lf 8486421108292781178934) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916691) (lf 134700912476192) (lf 14295916691) (lf 14295916691)) (node (lf 3244303) (lf 130852622024736) (lf 3244303) (lf 3244303))) (node (node (lf 5436088337) (lf 7527172387765978988572) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091751) (lf 139653278580836) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832803997) (lf 138001864130628) (lf 14832803997) (lf 14832803997)) (node (lf 3293515) (lf 13154107460) (lf 3293515) (lf 3293515))) (node (node (lf 14563844233) (lf 963886874261880872) (lf 14563844233) (lf 14563844233)) (node (lf 125907571876035) (lf 9372026969911710318676) (lf 125907571876035) (lf 125907571876035)) (node (lf 69826572574823) (lf 7305631303900850290696) (lf 69826572574823) (lf 69826572574823)) (lf 3416479)) (node (node (lf 1297054836638056464) (lf 1035927976698888244) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 58829040083011) (lf 1130511268005314572) (lf 58829040083011) (lf 58829040083011)) (node (lf 7986798647) (lf 828750302298767380) (lf 7986798647) (lf 7986798647)) (lf 136348502523956)))) (node (node (node (node (lf 1138821) (lf 14228185172) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 1117002666804314164) (lf 12013887651) (lf 12013887651)) (node (lf 1495237412451287052) (lf 137998642167828) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 136905708437688) (lf 87970996813846) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 42334217805837) (lf 1144000075715117084) (lf 42334217805837) (lf 42334217805837)) (node (lf 96768634470564) (lf 1144014369366818870) (lf 96768634470564) (lf 96768634470564)) (node (lf 9003002018649834291348) (lf 137999715909668) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3277089) (lf 972878685722574886) (lf 3277089) (lf 3277089))) (node (node (lf 12013756563) (lf 1080949679992946716) (lf 12013756563) (lf 12013756563)) (node (lf 1432179319744348190) (lf 9150539933640156676168) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 7181492323) (lf 1130534361507938372) (lf 7181492323) (lf 7181492323)) (node (lf 3440987) (lf 130856380121176) (lf 3440987) (lf 3440987))) (node (node (lf 86871888846986) (lf 11543150636) (lf 86871888846986) (lf 86871888846986)) (node (lf 47833655337027) (lf 1144046255204073562) (lf 47833655337027) (lf 47833655337027)) (node (lf 62129856716849) (lf 882780299124572168) (lf 62129856716849) (lf 62129856716849)) (lf 10470121500))) (node (node (node (lf 2483101701) (lf 1138794) (lf 2483101701) (lf 2483101701)) (node (lf 125355399856260) (lf 1035945568885194804) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989323) (lf 1130522263792844822) (lf 6375989323) (lf 6375989323)) (node (lf 140204511772862) (lf 972859989193064470) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 7527046286980976582794) (lf 954848888547082268) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62125695672361) (lf 126457528238156) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108003719927611542) (lf 16845684774) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3309873) (lf 12349472816) (lf 3309873) (lf 3309873))) (node (node (lf 954848892909928580) (lf 112155286732840) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12752126112) (lf 9372062992111659581512) (lf 12752126112) (lf 12752126112)) (node (lf 1099004218327990436) (lf 2007120) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3408231)) (node (node (lf 121506840682637) (lf 11543461932) (lf 121506840682637) (lf 121506840682637)) (node (lf 8486430125394151096454) (lf 1130496974085505032) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2023669) (lf 828743704692031500) (lf 2023669) (lf 2023669)) (lf 112155286634503))) (node (node (node (lf 13221666949) (lf 1117004867103031372) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981061849222) (lf 125356540198966) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436416017) (lf 1130522264061280282) (lf 5436416017) (lf 5436416017)) (node (lf 3211529) (lf 7305658338692754096160) (lf 3211529) (lf 3211529))) (node (node (lf 1695879) (lf 9371765730346996776988) (lf 1695879) (lf 1695879)) (node (lf 100067571941522) (lf 131955757547606) (lf 100067571941522) (lf 100067571941522)) (node (lf 16711885015) (lf 1103489672657010736) (lf 16711885015) (lf 16711885015)) (node (lf 3162439) (lf 14497022040) (lf 3162439) (lf 3162439))) (node (node (lf 12416376981) (lf 868392) (lf 12416376981) (lf 12416376981)) (node (lf 8338874188302428700867) (lf 1144026463994724428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108012517094375590) (lf 7305577260705321746440) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3391859)) (node (node (lf 6375596055) (lf 1035922479409578028) (lf 6375596055) (lf 6375596055)) (node (lf 12101460473106039078920) (lf 1130484879725854732) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2040053) (lf 9395896332) (lf 2040053) (lf 2040053)) (lf 100064618266676))) (node (node (node (lf 79791760605864921497911300) (lf 139647037456474) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 94569476931722) (lf 9371900852629469298742) (lf 94569476931722) (lf 94569476931722)) (node (lf 1744981) (lf 134700912590880) (lf 1744981) (lf 1744981)) (node (lf 3178773) (lf 91270471270436) (lf 3178773) (lf 3178773))) (node (node (lf 11879456909) (lf 918820093004709916) (lf 11879456909) (lf 11879456909)) (node (lf 100617327796375) (lf 139653412798566) (lf 100617327796375) (lf 100617327796375)) (node (lf 8523604059) (lf 138003206307928) (lf 8523604059) (lf 8523604059)) (node (lf 3457357) (lf 13288210502) (lf 3457357) (lf 3457357))) (node (node (lf 14564139169) (lf 1117010363385823272) (lf 14564139169) (lf 14564139169)) (node (lf 117111747322053) (lf 1080981565830021206) (lf 117111747322053) (lf 117111747322053)) (node (lf 69826438324327) (lf 7969732104954111623176) (lf 69826438324327) (lf 69826438324327)) (lf 3441023)) (node (node (lf 10805813393) (lf 13690830900) (lf 10805813393) (lf 10805813393)) (node (lf 99739700883462732043010058) (lf 137998105296908) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712130775) (lf 891813891221798932) (lf 16712130775) (lf 16712130775)) (lf 12214255627))))))
set_option maxRecDepth 524288 in
private def p31192 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19da812c6510cf1408e33d82c72043194c35f501f83ae076c620501d80120ea280ac55904b940460478091189d1f6607c80f117a1003604a900700e2355c313800d065e0bdc18089930682038c7fc87d9202233146198cdb18a60acc0eb808f0866019c7dc80f919f9404666d9011191d404e04a81bd1f5d40461428cc4a01f1dcc34247d98c4e0cbc17b9015009e404a006c00d012a401c14f80711aae18a42e885c901aa07340f681eb03ce1f6404882b3203a403c12d825d05ee404402780890172071409880370766156280ecc8d1856312c6338c9f01ea111c7eb8095034a069c05c8057181d403e6ab8095200e00343ec82b30122079c0f581ed039a035414f900f18da31446188ced088e40745e1804f017206947eb80f719cd3f5e0338fd6a03b019c01f80ef203701ec0678fb59f6a1972807cd57012a401c00687d903ce07b40e68071050a263c807901981ea03e463c5017895a0532807c2b30122403c35b86450ce630cc6808067088e033a807c2b3058a167c67e4fe780e2263e17b825a8fb301c412d82f71989003604a9007053e355c3148023006200d47e987d9202a035407081cd03ce02f405c840f038a10440d2800d03da263a006c0311fa60814803829f01220acc8078067001a405c6288ced19c6043c22384eb0aca100c7f38194a02f09ac14289d719f605d45e749d785660244220856513ae09dc35986490cea033c07a8c4909d63202006cc8d1896319c64f8c99021e03d40065015812a401c14f8627065e0bdc4c98341040202e2809cc8f2023336c1358bc4a01f401c14f862720120cbc17b8301186540260188fd3006a03840f6840f186230ac6138c3918820a142b284eb13ad263e8048c2e8fb3355c3ec8259201a263a4c9c0fd0681263e313898f132e15dc2d58992992b32545dd83cd192d403631389650afe2572805c627126224dc2bf892e8fb300c47e9803500460254803829f0c4e3e8c19780bd017203840e681ed03ce10440d2840f201630c46178c29188230ac6138c39055a024407a844709d60a143ec8fb8a017019c804900b056602446718c9918ea34c414280f5088e3ee2805c56512bd40266358cc3189e334c66680f5055a023c087800d888e13ac006500784320a02802c5430759400e7f48698a0030b9c7fa4fb39f66321a7ffc6ab0ca3194434581449ffb0aa40348fb89f973f2c3524ffb83ae05127fcc1b71fb93fde7d68d529feb0b0c7a7824e9fe71dcc3524ff18eea1a4a7f7c2a1054a3fb604c821305013fae7a984231a56347c6a1834507921bd46a94fe98ee61b7a37ac43700d6076c06786770c9a1b8c27e83a68d2b1dd433a400d832a1a4c34a86490ca219d437a80cf001a0ffa7f3c6950e9e1bd27f2c0f51fbd3f8e3148095012e071c3cf4fe181c610cc7efc1f7019e3ed434c4fdd812e067a7d8cfb1035202546024fdb8baa1724037807106123ea27ecc6450cba01ea7ebc10f019e19d433b86490c9a1a4c344819509fa051a7eac059012a18a407d823b017200c40ba81c51fa707ac7c84fbf84d203d47df806903ee1a6434e869f0c8a193432886730cc21af406780810592114c6a14fd18d161d3c3554fcf828a01ec7e6c6851f971dcc32e46818eea1a027e4c77b0eb93f1e04c827c9f8b194c3564fc382f62f727e0c77d0e8f1ddc3a342418d5a033c329867a847b08f401182409f7f07340e781d118ca311c7ddc0971f75031e06480c71f7b082c1274fbb8232068a7dcc2c31f6f033c35b8fb58ee619ca7d9c0f71a853ec60d281a7035230946028faf80ae02e27d6c443087e3eae6958f531a6d3ea631380dd065d3e9e7ce8ca49f4b189c49b84ff12553e8e3138fa181aa0cba7cfc0711f3b084412d47598f02168c32bc6570eb13e6e08183409f33179c32d86349f2f01cc1a68f8e9f2b009401a823a9f2718a42e985c10706125a7c8c09703453cb62f38f2c9f1f174c2e484b907813e36306830f02ae0b6c1834f8b89a611747ae421d8bc60dfc27a84968437086c10e85dc9ecb13e47b24f89890a196638986170cb21dba32dc65b0ef13e1e0ab83089f0b17a43094f838bce18da7c0c7670d831ddc360465b8cb61d9430b4f7f8bea0e8c2574f7d8bce185a7bdc217006d3de62f986368d931dec3644f778a261c343bb872a9eeb04e40e24f738bc611cc26c84f7027212627b8c46909093dbe2ff84df1ed53db616c824905d91d863b085bc8e1f1dac3874f6b8bbe187238ac77b0e293da619f8f6785a6038a7b2c203015a071a7b1c5d10b863cda7b0c4f5071210a27afc6330b421de43bd87529ebb184c289872d8ed21dac3964f5b8bc214ea7acc4c51eaf119c2414f55804200cc1c9440786aa101a7a9c09b08920d542074f51858a3d3e35287730d6d3d36313862c9e970f3c6d54f49828e3d1e3728f458e9e1a2a7a1c0db01be00da10bc215042e17727a0c07308920ef2709c5cb0bae12e26f3ce131bce129c70546238bfa188a312c5df0c493cfe3138b049e7b01b40818088880f026c2248406897b172425c8adc896f12f42e684b69e772f3c2758bd69e73174c2e28f3789f218b279ac6150a663cce3b387358eee1cd2798c5db0b9a07a40f583069e5f0fe42794f2d8c2a18d43b28f2b8ef61de2794c4d30c313c9e2f686169e4b11d423b80369e4713f4790c46f09d9) (ReplayFast.packedGroup 6 0x8ea869c1e30402067a868c29b0395433e3bb871ca19b145439686168ed31dac3b450cb8cf6033a864cc551f7630d2863c3351fdd431661990c39f76314a860c7770e1942fe2078d0ca17b0a0466350bb8b3e2c0285cc33118a542de2ad855f089a166285ac59d0b2942ce2f885010c6d42c683c8d0ca15f025c13e50ad83d60cba855c20504fd42a60f181130345429e0f18ff8a14b13fc6304fbb83d23eea850c0972141428e04b803b007a2fd460b90a1822606e40d0501381fa404a3bcc77b0ef23e0a849cc4f0aca316a2c3c5871a09423e0808f9a9e773cec5da50758c4e41ce2d78598a05f0a9c1548ca6a02f019c6698ccb205e077c80b50718a0e3102805c26b19113e960898fd28b0f161c1998629062a19240f5900b038a04e40bc9071125224d47d284cf1a8d41c60ba907104d62f6a838ccbf0c92037417b825b0422328a80cc2110475402e45280e101aa03648058faf1806318c0d48c849f5f035406c8faea01718a47a88fd5817202fc012805b081e10a27a8cf511faa2f7c0d38be29fab06bc0d48c089ea3302c62481ad17c9161e2c383151ea1192631386489ea315b418e89c90c4e3cb44e547ad8c4e16542cd859d08664022324c30f065d161e324817b0576161c32487ad039a3eec4e28d5704863f1c2e885c90d62159483885710afe3d447a985630b5627827a8cc7503a230e23d6c17b02d22792324c649126209a45ed46498b0e07346ab82a9048601a47e385d10b92189c19986b10aca1eb44f28f910062008411d90910c9127968398c27039e30a23d6cd571f8e161c19986b10aca07347dd87ad0f5f076c0e78c808f5b090c2e885c9176a316c1348f530ac6402a358c1cd18d6073c0e88c4f1f7630ba324d00b126e150c2b185711ea63d422c3cd57055201a47e382f920e21ac43d682690c9205ec0b88bb3177e2ec4048820b02160514345874f0fb2161a324c7ad04d2355c1218fc720321ebc5df89e50c911ebe3d6826520321ac48388d5705f20aa40348fc702ea1ebc6458c2b181e0244105810b0ca319442c347af9f8e1ebc048808d1faa2fb23d7d0190d62355c17c82a900d23f1c3d78c2f205e0514345874f0cf2033c22084450c991ebe029862902ea406435890711aae0be4154806904163f5411d81cb005e00c40d085870e9e1a2c6228145021e042c604458780d219e435580cf0b0e095a3d6d0711aae0aa412180690ba2172480589310f5e158c2b885831ea63edc849907501ea05ec84746b1a0e2355c15482430ba2172419986b1201624c43d787ad0ac641d407a8f53211f159463a46b186663f1c1328245211e335c154806901221ac42b8857b04ee427e06786950d651ac604882a900d2402416385830d6e09dc3b986b0a11f03ac83b80f517ca3f5463350718c4e272a806d08f20e22fb24f1c445088210ec4cbd0791a5919260348d57055a024406786750c921acc10586270ba2172413b8565179e42247a985490ac6278c2b890088c9b33347a98cca8c8b01a415680cf0cee193435486730c8a1adc313903f0a8640344cb857705913ff604c827d05063ff284ec20b0a92095a84dd0271f7942663b186a8a12f0514617509581e203ac5d7509381e241d42b28bcea12309941348bbaa11f0a441448c8a85f3189c0f682f9065d423634e908b8ec61982844cbcf1ea62f32837c06904d241ba843c00d197d40c63269030a10b10ec65b508380ce033c814814ca10305ec5de507f895a32ea83ec0f9019d41ee070832ea0f33d4c691507781ea03c45db50759f8e03d40788c6b02f62efa839c1d103ae3122162c6b319b60b12838c28517cd2a763138a9f153a15dc54b506f807a01ea836c6270baa17240f3833306120cba835ccb30a923482834c7750cd53ede7db82c4a0cf0b9c7de4fc9989a316c2a48f5318b11cce2de8fc90e65419602c80b8a04f409c35450638ae22e627a8ccb3179e40fc0788f50a0c3073c0d480cf0146417e33987730cd1417602d80bca0b7025402780b8a0b3189c57f90578ae22be282ac15d0389414e314804f00a20722828c57113c1407622084451a41195637480cf0caa19f2329c6a50d5a1914329865d0dce4072827c64d209b19dc067504b999e167c57d5049819e19cc33b86450c9a1974371901da03a01fa823c7630dc5411635687250dcd410e034806b196141061028280a07f082c128503d869212b41d6503b80620a0281cc069049e3ef41028281198540de7fc8c6ca06b1104222903399c63d4c67049d78aca0d242758404931f3d4c692400d801a3fbc7e38d57131e275c66250318d120512817c109021e3f4c62749d9821e40924ebc9d71aae00344c78fef13b22fca811c07b000a0512804d023019d1eb63138931126e1eb42c18fb893cb10ec5e849d98512189c2d58cfd0b3e34044f284ff13b1336e3ba86b893af355c0068cdb131f3fbc7e380710c52189c17b8333065e096c06c80e1039a07ac01a82050422071c207898f13ae31b46288bf1191a330c6768ce3035213ac14688ae93af019c8089009205e275c142828917cd40be1568c7517f6316c69880f50352111c7eb50098c52071c5f68c8b189e31ac6668cd3052206a427588ae931f07b406c8fc7201230ba006c071001a08444c78d04a05b40a40675025a04a033a815c7630d1140a634490278ec6)) (q (ReplayFast.packedGroup 6 0x1a3281ac5430b35401666c910319493fde0e680e10c4e323410582af019e095c81a85430b3633ca2c0c4eb19750fde1fb81e301c2189c8828ff7226240142c05131812244c22c0cff703c61604882913198d644ae2878ccea23f0ac41538cdc8b033fdc0f181eb039a019488f8581019e0ac4636cc710a1e343a2c0cc6d0b02073403286270cee19e43b1874f0d12052c895912d8a022bba88fc1e3223d3fde8828c6d0b02078c0f581cd00ca34446408cd301de0244158912d019e19cc33b87730ec61a643448ff6a25b448c6988f531a4a44a621b8d3ca2470384313843d088234946a991218aaa166a636cc6d1aa141062b28d3098db31b41fbc3f7197d408e01d803d17d642846084c6d81c2189c6369005888e10e42218fad0b3615546914c6d83d634548828c6d19ad3ffe15c8cd898db31b437187630cee078c0e6806501220ac488f80ce992b038406c806500ea32647a9840f192e0d0c1a784ad192a0e9a636cc6d1ffd098e07080dd01b234347a9840f1a1600d41a184ad200a098a7ffc2e701c2037406c825b006a103c69a4c6da20a063c8698c6d0aca335a7e7c0dd1f3931b61738c6d0b013e9e17380dd1f4d31b606e806504c2150c81e8d570aaa34a2605c54304b916067dd8c4487ef078c0f58fbb039a038403285d50b92189c121830d07ee16046148c35188203bc15a91211816448c06786770ec61aa463682671856440c617820b04ae150c2cd8c470c6229a2636c0d91f7a093c8208c2e981707ac4a7c1e3067d16060f18075129e1604077907718d916064a783f71f7607ac2ea85c904860c340c790d3039a03840328c0b04d2099c6768c8d0b021d3c8958a5c98170fdc0e6912d056a1a36032868d0e4a1ab41278015000e3f3a4a7c3f7039a03640329129225a0ad4605894f0d1a1c943568fbd049e4104669468d80ca19943469022981744a489682b507ee078c0e6806501de039c5f290a12222302c635810b1ffe3ef24a7d129225a0ad41fb81cd01c20194313894f0e9e19e4355824f04aa00442a180cf0b3644be2238fac929f0fdc895894ea04f409c12a494fa2520fdc7dd81eb0baa1724121830d129d44b61fb8fbb03d617542e48243061a078c0e680650c4e428c6388d1101de01ec32e86630ee61d3c342912b02961404549512983c6099c88f83f71f7607ac2ea85c904860c340c790d3039a038403291290b021d3c52e8d5122571a2c0e6806509fa052a894cca3224f440c66b51258e9e1b3a88fc0ef19093fde0e680d900ca05140fb8109223d0fde0f583f705d234521fbc1e303d60cfc7dd8ff717c200ec620912103d630d415a81e3185203bc0e680652246033c33a87750c8e19cc3b986990cba19a40c790d301b201ec12283f7034206940fb43f79f76078c61480e101b200cc0848113081e006c6038c3907ee06bc0514ff79f76310489081eb186a0ad40f18c2901de07340329123019e19cc3b986990cba4284603803d00f6099c6158ff720c9448e048808d185e44445f05121887e110c61c8f53186d447e0d281a0a16310fc21c84432161447666e82e918613fde0d281e31f7607340fb8c288b030abc10580910c4e19e435580cf04ae150c2c0859b1fed446e31390ac8d2b006c06786950c8d446639286b4991b32347f68cc2a207084c8815117881e338a887c1d9011e443a36cc7630db1445610982a0a2271b4c3745111812a0a5c13e510f863e064c36887250d2d443682f80cea217016414c82130475442633a80cea20f07347ee89e4a20b0264803510381320a5413f5101a11a07da7f3c2111fcd42de2e885c90c4e42da607c06501ce44025efc03b007a303c5ef906518294406050807d21ff422c33650fd821e051287dc46f09fa13ba87cc469090543de04882748d5f1abc86b50f5866e0a82876c58f0b4d1abe3b6875b0d5e09b2869cc63033e01d486990eca1e73e4408981caa1a7318c04b90d2a1e3025c314802100ba01640d081a303c6072a877c07521db0c3c875cfbb0baa17240c18fa5060d43a603280ef03a207dc0a2902b0d39439e3698670a0cb025407f829b20c9439619a8c50a1c708040e250db988218c462350a98eb61aba852c5c90ba612fc0b384b49f6b0f4441ec0cf1f6a01f238ec16f02ea0cf2386c15f02b60cf20cfd0a51f76067c5748f3f09fe310225ec3171389067e5318f3f0be620fc57490db063a0504174870d21520c545058b03033e12f441e8acf08d2133c30b87670eee1c7486cc4ff09dd20f679f8ae90c5217042e984991ee6130456e861708de141c3b390cf09dd12f641e883f15d23cfc2e988ef034200c412d8c11197604a42838acf15ba136425e419fa1b60c74386883f14c642a40cf833f14160ba441e895f0c5217042e98c4d181207147ce88ef04b6312c7a88129004608bc07f8acf15e202ec1c4849c833f0c54581883f0c5217042e981fd040205fc0cf849921b2317a854cc5321a60cf2386d0db107e0c743868b03062a314c854833c8e1b298c79f85f30e1a133c8718ace8e1b049457486170ece1ddc38690e31ee22b3a871c13921c3282c86fc31911dd43763968514a1b7436c5748f3f09fe344286dc627215a429657490a51e7d43662678acea1af179c30a50d583ce0cd47e98ff9006200847f7823aa1a3025c0d1819f0c5200c4010811321a2) (ReplayFast.packedGroup 6 0x174c2e4839d097e189c8ac8c051f4e2f828afd1051ffe41947ce9159180a0b9c3188324a2bb174c2e4839d097e189c04e81ad22b230947d38c0697ef03740e6800307ee4414808914921723ffc03280cf22b6322c0f2916b22ba19dc3b186e30cea1dd4359831d01c20364314916522da45848b49163192a0a0c7d78bf722be10b264ac3f700064414808827504f208246528c9f0aca32528b6c00321720fdc8829011229207340328fff019e456c645803b22da0f4c1e881731a7145b61fb8003220a40448a481cd00ca42e47ff883ca2d7174c2e4839d097e189c66c8c2f1f4e334a8b2c5d50b923e740b88306a2b7452485c800307ee038406e80d922a6103c8a6834f18ad322e64583f7000644148089149039a019485c8fff019e19d43ba86930326005c087915b07a60f4469c8c3b02c2043460e513f999e31ac2878cd2a02b31ac0d38c12991706941fb8003220a40448a481cd00ca42e47ff80cf0cea1dd43598263057640548b2916b000e00fc5ef8c8b17ce44fc13a516b87ee000c88290112292073403290b91ffe033c33987730cba06ac63c83d100f945a66178be118563ebc342c2090d09459e0328146a2cb06a46358c6704120a3413a516381c2035406c840b01762fec2758bfea2c3000c88290b91ffe45241fb9011039a037402f805722ba2fda8afc34f081d4056001839d01ba17442e482112029456e1fb8003220a40448a481cd00ca42e47ff80cf0cf21d3c36786770ec61b8c06e915aa2bb019406786790e9e1b3c33b87630dc60f341a2915b8752150c13082e7063d45666208c1f17fe043c0d68192a2af174c2e4839d097e189c5778ae309d645562568c38a2a7000c88283f722a3434c8498c64a29f15942024fff85623ffa8a6c6770ec61b8c1a1803500ca0f3460583a8a2970b9c12d5149a172111421b8d42a17342e4894c443225142e607086270b3216742cd854300060fdc8829011039a036403290b919ae350415883d1019e1c1c33b84630ec61044371840b07520d2469a47098562334a383c7070e121d8c36986e30cfa0ea4067834306920ac42078ccca287143c62e50b984c60fdc8a190b918a9450e07086270b36150c0e68d151a8207b41e88c45228635428a3cd1103ce32028a2c3311a01450e087913d80ca12b40a38f47075544862b2827b04f2005418d8192a093189c8904fcf8562005c00c819907fa09ea131c26319e13eb601a825a9f4f12b43188ae284c70384313907304c5278e032904884c744f41fb8003220a40440e68065001a445c7d38c7118aa345c68881e513c630d4067810f0cea098c3ba84eb0d2606627d3c003220a003488b8fa713c6000c0069105222e3e9c1fb9011039a019406786730cf21dcc3a786b70d9e3eb43188cd3063e0b9c7e79143193d3eb61fb8003220a40440069117039a019406786790e9e1b3c1904fa787ee000c8829011039a019466c8d531f5a033c33986790ee61d3c35b86cf063e3e9c8a1c26b050a0b0a858cf531a61098e0e690b1019e19dc3b186e31a1a098c7a982e71a1645062569082a17f000c8828cc707ee404407080d900ca00fc104801b04ee0d0c2b290bea27b16bc00180e10c4e166400681f1067d44ee3188cd2a03b4074695843d1a6d44d633980cea22f447c1558cc68007000c6a84fd9a022313c10582409f7f3f643394bf3887e34b2001c00303ca32142878d40931f263c15b82b91959263e66082b51a2d1d7e4c78d308d7f197435f424184820942001c003188909162b28ae88007091400181411a2a41b464246bf877e0f1c03f46bd8eee1d7c2de45799a2241b46404245848a05042ea85c9063a0c342bc8d508d57082c342c28304e915e61748a5d0c4e13fc5344451866e32aa122c00303fa31a2001d135000632ec2878cb6800703bc1fb81cd01c203640328bf32276450c228869d0d3e1d8c3a7864b0cc21a2435486790d7a000c03d8269048e09146288ced011e043c067801b087e0d0c88b400381de07340328003000a051c2bc8269048e33b406784ad087210fc83c8ce28af3128407780e101ba019404083c70af2323467682af207e12b42a183c319c115e601d8007000600e407781cd01c2019431382a9227a0b240678251034a16742bc85991f7d114689d80ef039a01940fb81a508a21a1434587730e9e197435b86790d561afc03d80390006001c01d913d19da143c673513d839a038406a80d90c4e0aa416182c9019e0944141859d0af202e42cc8c048d7f09a46784451839a03bc0fb81f122760d041fb845104d2314467681a70a1a30540bc8cea88a3073407781f703e244ec1a083f700ca4514047810f2282051c35d86bf227a1d8c3928ced0cc219ec1548081019e114469e514598c2143489e8c5f028e042c0bc8c08a28744ec07783f7039a03640328267226e197433087730ec61a1434e86bb03ee450462882a905860a0c142827d189d45060d281cd021e069c0d48147227a33b45ff8c1f05520b0c89fc2831f5d44f631384fd0a02262289dc331227334042878cfc97e70fdc0e6913317e63fde85c8c5097e7073489980ef00ca023c08790fd21d21a1434581a503521dcc3a7865d0cf21aac89b8ff706622fca89bc06504ce00fc03d4bf397e6419464750bd81b2081410590bca26b07c40a083f703dd44ce07782690552))) (q (q (ReplayFast.packedGroup 6 0x18a4313842d17f6027c27f8ac68deb13ac0ed808f2256452437a864ca25734b466684390132401c1409041040a084c895515f8b3a0b228aec02b01c5456e1428586a27b19346678c2f08860f4489e515381fe16ba8a6cd0d05f233ea8a4c099050200d4225840ea25701943138d211a5a32cc64c844d01e610e415a82670b36150c12046f58dea110c275808f000618a4820809b0896102c207834f0862448e07e80e2a08301946668d2d0132401c0799040a163157c2cd46f5888613ac04780030c5242c404d844b0816103c01a8343069e10c489186f50502333a37ac08f01e60f4437a51238556038c14080ff198542c60328c75199a34b40778099200e410614083d11966084c15a8c991f63033c133803f1f4f19dc845807e9a5344146674d17a092348a4ebcd53095a311a201c5d30b920e7425f8627198e30bc6698cd9095a18c45c043f78c4e3e9a131c4ad15ad000e001819181e63502001c00307ee03844eb819118b23d4c82491528323275c1fb8003220a40440e680e100ca064413181e503ce345c85880cf0cea1dd434986b30de23eb48248fad1ea63ec480a8d29080540566948c469f6334a46174fad986e34a608781988e1b002403e4403986a30e47e7914e84c7000c88284031a5203844eb8d171aae0acc13183311989100e694800304c6275c858819107ee441480881cd00ca033c201833103da355c1fb8003220a40440e68065019e19d43ba86f103221c347d68f531f62005c087914f18713ec67d6870d1ea60fdc00191052022073403280cf0cee1d8c34486750eea1bc433987730cba0644619916709423ec48a78cfa9f63038406e8065068600241de83c700f93eb64eb8cf88e1b000c8828cc4880719d43ba86f10d661a4c80881cd03de100c0cb4685a256334a201c1cd01aa03640d2870d1f5a1a146858c711ea6069c0d48d0d182e2fd42b280570806104405d46858c4e1a145778ae91ea618c48204fad990e3ec41418199002a09d2386c70d202909e633e80ce8323275c1fb8003220a40440e680e101ba0364032819103ca079c6458d1717ee42c406786750cf21dd43a786930d661b3c6948fad1ea63ebc7eb8279021e064a13cc279217234c213cc565063609e27ebcc4109d630e27d7cd5309d63eaa7d6cd2b1a4a13ac3188d21064a103c1738fac9a2f3ebc15882b31a16412468b4fafa20a331c66590491ffd325e21a8d42992b1d8c3254c1f9ffe4572342c1a518e6069c0d48c1917f241947d78685192d06464eb83f70006441480881cd00ca2fdc85891232292355c15980cf0ce61dcc34c8191183e07dc6404c1f8322000c88289d717ee0fdc89191491aae0acc8589011039a13ac60f8f531fae30e260fc9d707ee000c8829011039a3f5c61b419187ee000c882901113ae42c40e6806517ee448c8a48d570566033c33a87750d6606940c88c1f1a4906460d283f700064414808826313ae42c40e6806517ee448c8a48d570566033c33b87630d121b8c33a87750d6613ac0c88f5318ea30e40d381a918362fec8328faf050632520c8c191039a30dc27e9166a293098c00183f703de0cc44eb80e1209233e2891c00313ae42c48828bf707ee40440e6806503da322c15880cf229a19d43ba86930d6634a40c9801504f6448c6928d531ea64102891c3f70006441480881cd00ca033c33c874f0d9e275c8a450b181c245648978d25224642c28acd0491a4a10e4691514d834a000c88289d717ee07b464582b107ee40440e68065019e19d433c87750e9e1acc3678d29229a34946a98c1f99023d4c0d381a91a62307c5ff85651f5e0a0c13c514d99160ac48a4c4eb1f5642e631883209a53275c00180e1199341246944c8b9a1634447a984eb1a192fde32684eb19a5275e1fb8003220a40440e68065217245244eb8c65189e456c15980ce93af275c574862715de42e41ce85d10b92355c2bf855915cd275e4eb914921720fdc0019105202207340328d5717ee033c1598cc9021e30ba5fbcc8b17ee4562645cbf713ae452485c81911992322a5fbc9d717ee42e41ce8003220a17242e981f103ce451c6638d17229a30d425f84ad1a1a15942758b7ca2bb331c1598d169993000c88281cd01c203640328d57056630bc66984ad09d6459c666868b081e1d3c1a1834f0dca0e9c1e68cc8a2b319cc3b9869913ae098c1fb81cd03de0cc40fb8c6e93af2fdc8a490b907ee000c8829011039a01940f68d11198e345c15980cf0cea1dd4378914d13ae34328a6c3f7000644148089149039a01945fb90b91a2e331c15980cf01c2037406c90bf881e45341a78d089917322c0f6826300060cc48a483f7220a40440e68065019e19dc3b186891866459c2568d00991706945fb91492172098c1fb8003220a40440e68065198e345c63882b3034e06a40678c1717ea19d48328faf0eea324c14186470d6642fa5fbd14921720fdc00191052022073406e8065063a3ffc06786750eea1a4c359915b1916079486d8bf7032645ac00a810d021e09d4603828322ca404c615828d17c1436e808862715de066408790da97ef06941fb8003220a40448a481cd00ca42e47ff80cf22b6322c0f286790e9e1b3c33b87630dc619d43ba86b30d26098c06e916b17ee45748af91591faa0a0c13a8c95041230aa7eac0e101aa03643148fd4a2b3) (ReplayFast.packedGroup 6 0x2bea8c2c2ad056e32a2825ccc3194e152482551838c52027420a842d0c4e2b04563857f157d460603880e2a2ff2ff48888ccea2fb33648888c04a16317442e486272161448634986b3224145ee313843b20e63eaa35fc1d9011e1afa8bcc31b04e91c36032870ca2430ac40ec808f224145de032854904ce09028bac6730ee6197466c8099200e330489b90048d1b09a4174868ca2e345c46909173886a348a8b8c43d086e34b28b7c2ab056a32a24f1c0651962332c6708099050209a410282508d7f043c2c2c2e921050c9638683a8813f32ec6a985d10b9234942b1854915f101e66a8809f0d7e1614192807922de03bc0798d0f13c600328b7c585013e1afc19280791aae0acc89781db011e019406786730cee19ec3b987630e4a1c0c371875122de003466e8c8b1a1e162627f859f1e9e16228b7c09f225e023c0ed85850d7e0c9403c8d570566019406786770ec61b8c33987730e0645c47a9862709fe2c148b78f4f813601941e891610ade3d3a8b8cd0f22bb0cc467e4f4f88c613f420883a70686103203cc1db011e3d4c7a780f31a8618c48ae80f301ce026c0388bfd01de31e47a980750c4e150c12e8965006a01e42068ab508460fac0bf8cfca2bb17442e486270ab22bfa7a7d12f0562019406786790e9e1b3c27f83208c8b033c33b87630dc6458a192c3250c8a03bc07880f31a1e339c4f1c33518f119162c2809f064a172435f8f530ba2158c89781db011e278c32284ff1aae189c7a79087195919166ab8cb10c8a33824f1c09f225e023c0ed8585064a355c1598065019e19dc3b186a90b921afc7a985d10ac6189c4f184ff15fe45748b7cd0b066a45ae2878c72a2bb15242878cad066a31a2652c33119f1278e69182b3000601943138cb71a1e082c2a4832f05ce095a192c09f0b921afc7a985d10ac616140ed808f0c4e0ac4652863115fe0c94079916e864b18c48978065019e19e43a786cf13c60c92827c34f01fe10c24f1c6310c4e17247a985d10ac62bfc4f18549209e32da4f1c62713c632c2827c6270a92143c27e8c69214a2b8a652cca501e6350a652ccc1056217247a985d10ac644bc03280cf0cf21d3c36784ff19493fae8ae840e994b189c57f832513c709244b245858d7e3d4c04f912f03b6023c00185c90c4e174c6528d5713c644145fb8cc7065e3fac1738301185e12fc08784ad21062b742c28ae293c7413c04f8d570d7e3fac4f1898f055a0adc65483311955278e04d8281006a1034208821304fa0a0c2e48f530ba2158c89781db011e019406786730ee619a45f389e3222213fc8b5516f996e1524691504f994a1afc7a9809f225e076c047806519b2329c66382b71fd6413c34480030c4e0cbc1739017185e0be4662516b8c4e16ac5828aff0ade2c228a9c065198234ac6798d1f04d201041e6807e994b027c7f58ca5220a44bc04781db00ca3ffc06786790e9e1b3c66c8631225744147ff83209fd703c407380f3199e339c8888bfc994b027c18e898f0b921afc7a985d10ac6026c89781db011e019431380cf0ce61dcc3348ca50c623fac13e8281050600d4109840d08222c1457f856f161216ac88889e317cf00ec05249e397fa2fac5fc8be707a2152413389e29fd718c404f85c90d7e3d4c2e885630c4e2fdc6538f4f8a922bfa652c09b011e336413e8281050600d4109840d194a10447f5803f014a301264ccd370ba217243138c988c8b09a43224c998ac641ac57f46bf89d634b4079809f1a6e44bc0ed808f000601943138f4f0d7e333415980cf0cee19e43b1874f0d121aa43678c9900e244ac686832f05ce454a895cd2d1a6e189c318884f01c642e408285ab19c6167c58450b9a25634b264cc2b30006189c65990b91a1a0cbc173916c8d7f019404c9007050232cc0148035040a084c15b8c99019e099c01f867304821dcc2a186bf20d53d3e2758d2d01e6027c69b912f03b6023c00180650c4e113c1ce8f4f199a0acc06786770cf21d8c3a786a90d9e45ac645832f05ce45b465982f719f545b60328fbd04d233ec1988ce2a2d713ac69b90b98566076c85c4fbf82ca33ea7a7c0db013e13ac69b912f03b6023c0329007050232cc10982b71932033c133803f1f7d0b2613482c91e9e3ef204fc09f1aa1459621a8065069245928b4c06522cb0f441d446a59f7a1a94329915f8ee6150c35b9157a2be16528a9c30121fa3f5a82ec28320b93ec60329007050232ec10982b51f62327a5f8c0f101ce2fc28a6c28704e93e9e7d380ce98171c0c23146f584d2090204fc0030c52189c6058599013e026c20586f5081d027e3138c0b0b32027c2758d0d1a5a16bc19a912b8a1e31d2605c09f09d611342258d21229a13fc8ab409f800618a4313809f0136112c205840f0b321bd6015834f22a6038a04fc6f50562459427581db011e01943138fd71a5a043c0798439019e19d433b87750ec61a4c35986e30d52064c04f859b0a86458c690904919660ba41058256813f34b421c80db01be035c2268d2107a2302c04f82748deb13ac0ed808f22561bd404d844b0056103a8b2c06f000618a431391650136112c205840f01c616641a79153a2a610c28b2c4eb1a69458e21c916180ca0f4427e83aaa293001403e4c0b80ca081400c820b0752302c659409f834a18a4141809f017202fc02d8428813f)) (q (ReplayFast.packedGroup 6 0x1c403c8003235a01e4608c627182230aa42ec41510b9469e00c87090c4e166c2a1910500e201e400191a7235b041441980e2a34f0f441ce8079011e019403a850f22d2033c89388331552102c207837307d91c2600c91050006189c384831d066a0cbc198918f05ce0c048d38cf92356355a8a4c065229146ae0478065198a0acc06786770ec61a2487e8c3299f3113467c514f8692453a8d4c3a7002e0d240a68c38a34f1c241988d010ba61c2400c80030c4e0cbc18085c9073a12fc03c9194a34314045be51958c4e2bbc2808ad6a1cf12b40a34709a2ea465400c91050e1201e48739199998e342c6ab8f53048a3432873c019220a1c2460f808f00ca033c8ca80790c4e439c5748aef0ae2169c57551978c4e30428cad175003244143848fb1983e023c03280cf0cea1dd434986730ee619741e880791f611c2600c910500f2023c032844d22ea1c246858ccb22f30ac406786750eea1a4c3598197033200548bc517583b2076c6884709811e01948ba80cf0e1246541588cf4a32b00648828709198945d63848d0107a233d4896c0790c4e44b48d2470988960064882808f00ca1c240678cd7056234528b4cc71056231aa384c70900320f4403891270a86098417d833718e2320461484ad23491c2600c9105011e01948b480cf0a1e1c246885169803201c403286770ec61a24893854304c20b9c17d850f229343f462051278cee1d8c37186750eea1a4c8b29169232e343280ad12f1a791aae21b86aa99fb0cc419a8c6e80330064198901519f9409e81380cea02b00641988d0100320cd4642c50f19092fce7a98bf31a7934668bc8196803300646a04c038dc21dd43784b598132038a0adc09b081500660ad86ab00323452355c439086a1d7a00cc6ab02b601e400c898f1a323d4c04781d900ca033c33a87750de201e4313912707b645245ac8aef1806076404780790cea1dd43498c2b202a059c6a64b598cea1dd43788079011e2d648ba5149811e076403280cf0cea1dd434980792329449e33a87750d2619cc3b9865d03b2410603c808f00ca3ec68a481989807453c8cf40198c4e42c42cd80731ea6150c00c8cbf03b201e4047800300ca0ad406786750eea1bc469a83ff082a300c41980ff01c5328e03280cf0ce61dcc32e807f000e090200cc019197d0b4604c827d05a2038a00cc01903b2023c03282b5019e090433a82670eea34d465186930d663f3c89346ab82b601e4047806508661aac6888d0b03b63d4c2268d0d131e355c06786750eea1a4c3789195229e0ffc663841522222fd2355c43302b601e404780650c4e0764355898f019e19d43ba86f120823d4c7d890e723322d648a78aef233f18c46984b598c52189c8cf863108ae0ffc5ac864d222210b28cfcd3119a60ffc888841517fd46660ad806500f21aac219808f03b2263c06786750eea1a4c8ca50e78cea1dd4359869303b2023c7d591751f9e46627d8cf530cea1dd437880790c4e439c8cc8fb10c622e7459783b7173215bc2d38b9e9f63076421980db00f2023c7d851998cea1dd4378869303b210cc06b80db00f2023c7d583ff0822104c20a81971a3e30140d2805b01753ec67d88d31229e334a873c6730ee61974386504180f234663138d251a5630463188aee8d57076421980db011e112c2268d2119620ad406786730cea1dcc3ba86690d261acc37886ab07fe00247e78ccb222209f45fc828301491aae15a80d701b6023c2088413082a34645fc911100b6332c35580bc82b701e404780650ba21724313839d086e0f440ad90b1131e158c8208d11195a355c0ed8549019e2e6433b87630dc614046085041873a056c858898f07a210dc047800300ca076406786770ec61b8c6089041020a439c7f5c09b1fd5439e33b87630dc619d43ba86f10b920e742e88563086e01e404790e722d2355c835854907fe453c20a9191994e44445f550e78c4e0d241d28d311a6e436e3188b98a0830e7485886770ec61b8c33987730cba30ac1e884370e1a45a42a491a29857354c2878c8698230e741d383ab06860d248c4906b1a6d056e0ad8d1497bf1b8437187750ec61bc433b83ff019e105415786e997ea4444663415b87a210dc15d808f00ca0764374898f019e19cc33a86770ee61dd43b1865d0d261b8c82084a118562f7c0ad807d001200f48b48c250a9230425efc0df00f2063c00180650c5217542e4919902b20c140af807d038a00fc5ef4c2b811e076403280cf0cea1dd434980db00f2063c86d89d71f62440c14084ad185608148bb8c2ca08319dc3b186e30ce61dcc32e83d1086e01948c846e98dd246841e8839d00f201d48ce8167233d1ba622581d901b60f4421b808f00ca469406782b1056a41046538349222209f41d38beb05061ba420a90e717cd469603286750cee1dd43b186930dc6465c1d351a183b210dc04780652342033c15a91a39976143c63451a187a210dc1ce80790006019403a86750cee1dd43b186930dc6465c1d384a1233a466c8cfc3f1155146766a884ad1889466e06f85d50b9246640ac816d060946660ec808f021206628cbc1d900f2023c8cac0170331329631390490b32342c65285aea327033c8148146a32301f400483a6a31f063c31381cf13ca31c48c6c301065d462e19a8d0ea313026c20751878b3a189c582857720b2) (ReplayFast.packedGroup 6 0x410467cd105183e34240ec8cf89a13355c6858cc70b3e3d4c6844cf9811e019406786750eea1bc435986930ce61dcc32e9105003219842d582cb00f209148cb8fab19b23f3c67c8fa6a08345d403c82cb0cc200642d5858b0e1a3d4c4c780db011e01948208d57195a34342cf826917363edc2b2828304fa331a820c0790cc200642d580db1f6209f414190391982278c65d5039811e019480bc2691f713ec60478065019e19d43ba86f10d661a4c33987730cba006433085ab059601e412289e31f5633647e7904119f32bac22c83fe93c7189c2cf8631173d1c362e885c91a56158c80f458b803219842d582cb00f2189c66e8ce119e63d4c6718ced0c62278c0ec808f00ca0ae4067867b0e4a1d4433a87750de219cc3b9865d00f218c42c5845d08b61c341ff49e3973a15bc5cf466185960064001862713c60cbc330907505ee33e2330c0190cc241d40018627065e0b9c0478065089a32c469282690552076c7fe80cf2136332a4f1c2cb003201e404780651f62278c8829075222e11348ba8ccb019e19d43ba86930d66066400a914c93c700642d7862705963ec42cc8019011e0194313844d22ea32c468582b504d2033c33986770ee61d8c35b86a913c6150c8ab49e39962019481f89e29f630064330cce1089a41d2165c01900f217442e48627073a0b2c2d58661001a355c2b1901f0f5a32a42a49063172519868ba82cb0cc244147d8466180320b2c2d5839d00f2023c03285d10b92263c2b18661019e07646ab901f19b919861ce85c90ba2158c2d583d10ce61dcc32e90170cc2407e2cf87ac8cc301943308cc0a02f0e742e485d10ac6189c66e8ca919e633b4352c6310a922e62165c019059641d2330c26901010b2e00c82cb0cc200348ba86a49a1334342b28b9a8d4b01e400c82cb220a198400685ab1a12307c1e8808f00ca033c33986750ee61dd432e86930d661a947d3c079011e01940cc8aeb000a005403f82bf04e934263138cf315d22bbc646c57115d51a962d58627198e330c66c859f22762e7a330c2cb0006189c3309175231a407a330c44b059644141e8839d003201e400180650b92189c2e986a5065e0b9c17b8301097e323433082a719d62b5a330c3d1011e019406786770ec61b8c34491a91a0219848aa4ceb99da12b46184c8d873a334c6668c2f0692405c256868f22260e9a352c44b0032023c03286270d4a447c68446a588960b2c8828019011e01943138cc719860aac68442cb873a006403c85d10b920b2c2d585630d4a076c6ab87ad0b3e33b23d6c627173e2e6c2bf8b948d4b00641658709011e000c0328627019e1a9433b87630d521eb41978d5705ce427484347ad80320b2c38483d100f21eb46758c8d197533ae1ce85c90ba2158c6548cf30a922b9a3d6c0190e1201e43d68c8d195a465c6604c8d811e09a465185491aad1eb666e919719e51c268c28d568d4b006406d82cb0e1209f41408213054a00d41ce808f00ca033c33987730cba1c0c352844f07a20e7420684110846118c2cf91528e130e742e485d10ac616ac8258cd88d4b32a46468cf3040e45da165c3d10032000c0328627059603240ed9175197633b4197826905ce1aec3528cd28d77036c140827d040a0a0c7fa42cb8032023c00180650c4e1c2419782e7059632ec67682690552033c84d87ac8597006416582730d761b7e81782af19511aee16580030c4e1c2419782e70896023c03280cf0cee1d8c354866122da32ca330c08f00ca033c33b87630dc60f4403c8349074e12848ca42cb8c4e1c2422580db07a2006404780651f4e0a0413e820504260a0c3d68ceb055232cc644803f04d601fc32e86610ee61d8c36f86bb22ca0b2c80ac543216933ae00c808f00ca32a46718c8d069200fc133807f0cba1dcc36f8643074e006c25684a3021a30c4675816118291eb606d83d11f4e09f4141844b00ca033c33b87630dc61aa480a87ad1f72150c1349165196540560018627065e0b9c06d8ca9191a099c81c4fa780ca189c6618ca7055209a40678ca322be19ca384c01900f21c2465d8ced19a309a44ac47098896036c1e88019011e019466887090502084c80a8cad19ba324c1548269007e3e9a80ac019011e0194313916f1a13033c89385430b5e1652668c44b01ae036c1e88019011e0194313911f019e19cc89387730a861c0c2ca859d08c644b42088cad1a1a337420a841304d23edc5fa905d1a111c2600c8079011e000c0328cc3198e0aac0678675234a1dd425084ad09461a4c617919b19a1006600c870908661aac8948d17202930ae2218d3c8e1300640018709185607648c5918e9993350c652c44d1a4530ae384915d0e120064882807900ca023c6879179199d1c2600c80030e1207648c7833522e91c263848019220a000c3138c2b063a0cbc1738301199242fc6528d57011e01946699149056640b285fccc9185600640018627065e0c041738331066a1c2488291ab1aae41248b54cc998564514615839d0032000c313832f060201e42e485d3097e4652615c709003242fc6158cc9220a01e4122cd2519a6354c7a982451a6133268248d249857006485f910500f23324615919899931c246648018a17f35443848019220a01c403c808f00ca469c60f80cf0cea1dd43788c2b198e355c8a78d0d013642fa615c7090032)))) (q (q (q (ReplayFast.packedGroup 6 0x3eec2ea85c9061a0e7406d8003034600c4140810901e610cc00285d30592113c25f86450b0a4652328cc871ff23012322c00505920e742e485d10ac63ffc03286271aa6334c65d8c410122152410582e90ca22a6a2c2cfff01e6001486980650c8a33c404880cf0ce619dc3b987630e061b8c7a784fd188e16146604cf199b215246534645873a17242e885631ffe03cc0328c8d01221912646c62719b2329c617863105d22a6a615c0f3086600140328c65057230ac88290110592318406786310cf21d3c367912a98570014632839d0ba217243138563189a152463090db0d5700146328c4d0a920e742e485d10ac60ae4079843300ca189c1648c610c62222c32243fd800a000c314819107fa315468780971fba068c01381130d5600148648c5521460194219844b089a34346888d0b069233c21fec005000618a46158c8d18560ff40028d1f1a52189c67c85989a53189c6158599000642c40398f669a3f18a404b809501362f8c216885d18b533e603880031ecd32966309143189130ae1fe80050b92174c2268c2b194a317469e8fbb04c630ea615c0050592113421980df01b6064400180651856316404882b11f76068c0678c37021219dc3b18689028a34a41748cb0994b0014226844b07fa17242e98ca518b634c47dd8c3904c712fc1314ca5994a441400282c90866037c06d8191000601942c58fbb034600c4084825d0a86459403c86e505621d3c6698c2f0d16439a652c0050592112c21980db0322000c67c8cb3130a316c69882b50122329267cc005059210cc06d80030b163eec0d18031050233e41588d09856a329a67cc34901260f440c88065019e19dc3b186e3233a0e9a2c5c00518c50ff60c88005000618a41fe8c551a1e025c7ee81a3004e044c35580052192315485190d300ca10cc225844d1a1a344467c8d0a87fb064400280030c520ff42c58c8d98ba321604b8fdd0346009c08986ab9a12038a2c5c19107fa001400186290b161aac8248c59012e3f740d1918102263422355c0050d56025c63146ab83220ff485880730006038c0828c851aa1162e313819107fa16642ce859b0a861aac1588091000a019421b83d10592033c2c586730cee1dcc3b187030dc6458c2318c611a62104404b840a87fb0014164844d089610cc06f80db0d560ac4048800300ca033c33b87630d120ff46948d1f18ba34f47dd81a3191a30ea694c0050006019462c8fbb034630dc01881092296051268fc005000601942c58c5b1a623eec0d18c39191b042487343fd8d5602441588005059210cc03280cf0cea1dd4323844d0896036c1fe8cfd191a34b21fec091000a434c001806518b232c469081a304160ff40848113003600f460c4cfd800a0b24225843301b6000c2c58c5b1a6232cc652cfbb034630e40848bf385d24502355c005000618a46528bf3220a333c62786ab012e3f740d1811319fa4604684c0ff020a072a67ec005189e3eec61780970006068c0898c13007a434c032844b089a26146698c2b19f30ff4678c3d1095a01f41d38cd19fd21972386c0050006315466380970e192fce001862717e642c42cc807305a2335a5f9cca5000a036c225844d17e630ac4c282c9056a3232652c0e701e645fa646c4330b163502615c005000631643868cca97e700140018c4d0e1a329a4c2c0050006316c666870da076068a2c5c00521a60fe40cb42c983ba07846208fbb18c1065e04983d100ca189c03c80cf0a8619cc2ca87730b3a302a03cc065012619548b24005800a03c40798ce700f200140778cfc818332b46ab85d10b92158c6858549172501e603c800501e603046878d43232e34f2060c00501e6039c072807900062ff404a882f01c6113469e800501e603bc63c8079214a4652004c06505910016004800501822fcc69140c1801200146154019886641d2004c01900f200240cb858b0182256235dcf530ac5198603282690d75162e0cb8009000a00640018627065e162c153866105ce023c65b830120ea30ec6528d3d021e075c8a046618012162c15380030c4e065c19782e7000a023c03282691f7a1ab4392867b019e076c69e458b832e002400280030c4e0cbc1738065199e02648038fc7050232dc141820504d20aa47fa4197832e001400c80790c4e2bbc57485ab191a350a0cbc0050cc2023c03280090032162c8829117019e19d43ba86b30d2634a4002801900f2023c4198199032e005408681a504ea0a0c1448285183a2ff464d907500ba035c05c46f18ba217242ad46b78132033c33987730d6e0904102827f05060b0a35fc27f05063eda330c1d91a1d162e004800500f2334465b40058d560012165c2e914b9001600c80790cc216ac0028d570012167c4c280c184d2421a004c01919e1001600c86610b560b2c03c858b19f245d4330898f0b1600642d582cb00f2023c03280051aae32b4684859f203e09a404c85431f6e090414190aa800b19842c580190b5601e4002859f15d500167d880990cc2263c0478065019e19cc3b9865d00f20b2c00c85ab0b161c340398fa71f563304134800500fe0f1c1ed83d71a9a347c1a683bd094212cc35f8c46800b023c03280cf0cea1dd4378869300f200e4004800500760ffc0ca9039180a10440d2828301813ec6330898f1f62162a7d3c58b003219842d582cb00f2) (ReplayFast.packedGroup 6 0xc940cb8343131e19341fe8fbb0c8a20f48194645832e263c19283430c9a1a2c32286bf8882325a322d0af0506024c04b8003034604247ee81a507fa3eec03280cf0ce619dc3b987630cd2197434486450d7e408c0508beb00f60a6480546bf8126019414190168c8b0194618864519511a2e3458d568c9b0014632899718a2316c62c8c4d01261104164826901e2026400290d300ca033c33986770ee61d8c32e86a90c9a309c1749027049e15bc10286be8c9b09a407880050c9a04448378c088c9b01cc04c800500ca44dc03d8c4b007201041098037069a315a1a1c197064a00148698343220a265c7dd83fd19f23ffc4cb80970006068c0848fbb073a407400290d300ca193404980cf0cee1d8c34486510dea15944eb81468deb01948738cd28ca33014623464d80ca333461c8d31012212b48c9440b99c6330c2b28cf2868700141648197131e0c944c880971f760ff400181a302120e7480e80650dea033c33b87630d12102c0cb8325131e26447dd86f5012e000c0d181090baa172418683fd073a40741a1864d215e0a0c32846f58ba617241ce84bf0ba2158c0498d37187234c483584ad10e91946134839d0b9217442b1806519923edc2a490588c9b338c88e8c3119d6024c841434393223eec1fe839d203a01941a1864d0ca2338c048820b20d61bd24c8c39d0b9217442b1800518ca31342a4800518a209a43138c610c622642120c099000a0194140820505920902346c68d186d065e0cb832520e920f6659868d18710ff600180ef01e240dc5f84343869210f4049916f012e000c0d181091f76019406786730cea19dc3b987750ec6197432386890d520d0c1fe840b985a41fc0a343fd812e000c0d1811302123eec032820b003600f460a8c0704d20ba47de4343812e000c0d181131986304c8378ca6832f0c94002800300ca036c06f8433089a064416483431f76068c018810902260a04201819719c2348461b8c190126033c33986770ee61d8c32e868920de05148a58cb0832f0c9406d80030686068c01882810806044c00282c901be065c12e854307f9100e88f911719850ff62018d40832f036c00183250686068c0188281022604247dd800505920644219806522de347c04880cf0ce61dcc32e83fd032e338c659906f18350ff60c88cb7183a41bc673419788660c948b780050592064406d80030686068c01882811f76042468f80910b92174c22684bf19fa065c20a833f1ff246545ff4343800a0b240c8844d086601946288c5b18ba318462c82ab01260f441a480cf0cee1d8c37183a70a1612b462f8c2702da314a192c00521a6000c03283fd064a31548648d57012e068c85180330686024415985651a1a3d4c2078d0b086606446878d1107a2077c41e43438e1a0c961fe80030c520c941a191051856265c04d840b081e413c8c04343864a001400183431336026c7a9840f18b200cc0d1499b86860ff44c78325000630ac4cd468b812e000c0d181091f7600148698065012611042b28ca7185e0ba40a2868b0e9e19e406780ef01ce31ac7fc8bec8ca3001416480970006068c0848fbb00ca33646a98d29012244bc345874f0cf21944067499b800a434c00180650c4e31646328c4d18b6265c03980930882440c88882d118962f8c1648c61040e099c0738631048215bc4cd488b8aca333a1a1c5c907fa17441ce8563131e0c94002800300ca189c1648c8507ea026c207803306860d3c7c88c5718ca31847e483cd088a18c41d4888b0dc61d8c33b8191019d32161928003190a30ac6464cc9812e000c0d181091f7600141648c4713ae330417490830ca303bc0738650990b0ff400282c9131e0c940018c2b01e60e7480e800518ca313462d854900f130ae3148c84932f00148a84325800a434c1928c2b220a3d3c6648ccf0aca265a7a7c0df07fa323406d8003034600c412e85d10b920e742ac4d4d985e43a46354c8d800a3172615c005064a0b2406d83fd0006263c6158c5d1f76068c0188109050241e40c88d4c985717241fe85d1073a158c19280050c4e174c6a18c5d196e34f42a48fbb0c6230ec25f84ad171119362e485d1073a158c6698cf119190c9621980df01b60ff4002800300ca03cc19282c91e9e44147ff8c2b1f76068c01881091f4e0fd47a9864d186e02440678fb184b619dc17390309f4f441400290d319ae355c2b28d349e9f001419282c907fa263c079843301b6000c0328c2b1f76068c0188109050235341fa8f530c9a32c461b809105d240926a6c433000a434c0328d1f0122033c33b87630d1234a42b28cb30c8a30e2694c065188e19146604d1f8866036c0328985194e30bc04982e9019e40a484b4c2b81e610cc06d800521a6019462c8c651ea6424c62d9103222209f40498c4b17c60a0c067803f082a417c052440387a203cc21980db00ca01e44c28c1b012200f441e432587fa30ac7dd858501be036c00181a30062097412d82e70a860a047ff83d101e610cc00280650592347c2018091019e19cc33b87730ec6197437183249a3f001416480db000630ac0d1803105023ffc0848fbb01e610cc0328d1f0122033c33b87630dc61a248b081451881347e06d80031856068c01882811ffe03cc2198005059201e47dd8109227a334a67cc1dd188e30e4602c565185d191617481448b0b)) (q (ReplayFast.packedGroup 6 0x240b18bd6801311348218433000a030c008901100121dd433a86e1019e058c275844d208610cc001862717a22f341a48aef0a02032a004c6b30d2613ac004400598c6001485882030483000c5eb81691a01080e10184eb2171080e03780031066465407184b302062f542858bd0833303dc69e41979a5a03dc63a419182d612d2065c45f074d032668780f718e100260048d18818f000c5db80f717a1030e0018bbf02c644fa008c01105620abc65640119a12331a006c4eb1a01002600a820b033216046594005889a0cf4001800502d22f5a002c0030b92174c0b68169096a3cec8ca4003802200140018627065e0bdc882858b00120d047fc8fef001a161c86a900c801b001400880090006189c1978301001a30c40ef8cec8013162c00880030c4e0cbc17383350321001600880030c4e00147dd8202800b031c04d8197001a030c0648011000a000c3138c4d18a20024627832f05020b9c01a8661081d00260cb800518a2313413480c71ea631641fa800d0196030c06480650012355c7e4903f0ca60f4462e4009801a030c06480110006189c225832f0b320b9c2ce8008818f031c00880031f76189c101c32f20da43ba0c8c0970006068c0848fdd034a3eec006819121d2077c64041919852075462040c7832e003406180c90022001400180650c4e31346288269018e02647e3828105060cbc1029000818f09a40028c5b001a030c06480110006189c4cb8c4f065e0b9c00480c70b3a1ab42cc85950e4a11342a186e718ba459462c400d8022080c0c883250566090400642b38022080c0c883250006189c197830105ce441404d833506863f740d1858318560694084844b1a9a0acc6ab4343800600440c883fd064b080c04d8003032e0c940d18033081e10cc225870907ed0c9610181971ea6001403285d10b92313462c8c5104d20aa41a18d570ac611142a48fd90f8e3ff2101c19100220c940018627065e0bdc882820308063f742c4864584020d022c4c40300060044313832f00ea0cd487544038022001462782a71fed080e00883250006189c19782f700e2019420180971fba068c08485830682080c07184330b12033c04880931309162600880030c4e0cbc17380650cee1d8c34481450022000c313832f05ee00148624583812e000c0d1810900623f740d280110c4e0cbc18082e7220a01c403283351856353406b843301223f84067868b1851100e008832500060ff6313832f05ee00146294325802217542e4832508063eec1fe840ba2360cc4184440381e203bc008800521ca3122192c011000617542e48627064a0cbc1738403012e3eec7ee81a320da0c240d2803102120cc414086df1a99100e0088005189a0aa47fb432580060c9404b81a300620a042018197000a434c31385891aae102c842858304d225922c4c4030866065c83a4403864a0fde04b8003034604240188fdd034a3eec00880650c4e0cbc836828105ce353404880cf0ce619dc3b987630d321a240fb814518510c960cb800518a2316c6268325086a3172192c269000a316c04980110006019431380cf1ffa19dc62787630d52419c19741978022001400185d50b92189c197833121860c22008c00500060194192801118aa337486480971f76068c1fe8031006604240cb8d0d1ea6103c2068d0b0866112c208870d0502307c6ab8d110122077c32680ce832f001400890c918aa025c00181a30212009c018832507fa434c0498197195a441466384030aca355c1fb858903be34422c4c0650d16033a1fbc433087a412468541978126001400890c918aa025c00181a30226305c7ee81a5064a0ff48518cdd20de197c3ba866b032e07446388d0f1ff22fd420a80a2832f0c940088cdd000a315404b80030346044c60b83fd20de19743b986730552024c03280cf087e3442008c325000a065c0089105080609041648f5307ea00142e486270ba60fdc7d5903318b23eec69185ab0ebe12fc2cf89e30c62161627e8b8a87ef3d4c04d800300ca17242e985890b0a068c1fe80330212044c207840d0866104425f83f70c8a19340678091011a334c5f68ff92261193603286730cee1dcc3b187030d12193461d90e71a7919361e8859f08c519160328cd9184a350c048803d1f690fde6768c3107ee33ca2c2c00500ca16122c4c00500ca3eec2c2cc51202231940788445019e19cc33b867b0ee61d8c39287030dc61d440028c65088a31440788c5d0b5631842c489e28483112c83a4011800a0b24192916f032e3d4c1fa8005002240cc62c8cb101e23eec3464011864a065c1a18f530136000c2ea85c90c4e174c0088fbb03460c34019840f0b0a30ec65b8d431a7a12fc1748631095a2a22008d16f06860fd4002806518ca31446268fc9088a03c41348fd9048246241a78c57079a328c329801104a109060028c65088a0fd47e48c4d1ea617242e8856304823174355887a86870014001844b231200cc7c88c62832f001486981970c8a44144cb8fbb19f2065c3229105132e025c00181a3021200c419283fd1f763ffc1a180650c9a30e466680910dea033c219917b1a591bd6038868b80ca3ec2326c1970c8a44144cb80970006068c0848031064a0ff47dd8fff00ca024c32686bf019d193600290d3220a01c403286770ec61a246ab85652296425a322c0050592) (ReplayFast.packedGroup 6 0x3048ba9105202217042e880cf0cea1dd4359853d032e34f46678c9b09d608245728959045a09d20cbc5d10b8214f406786750eea1acc88281551aa213ac4ac84eb19ae082413a822d15c9055664f850f18cd0306038830f1f3900160cb800518a6000c0bd8bb4800b001406081548597000c0bd8bc682ab001417b40c980da014c044401980062efc5e88565217500160cb800500060cec00c817b179d0066002833b032e0064001815521020b2c1688069019205ec0018f3b17ae18c4313898922164242064c44105a245bc0ec808f02f60322191c56f173103260018bd7212a18c406786790e9e1b3c19182e702ca0322168c00302f62f0a165c0031f8509f634c81f68033006400286270685006600282d1013209f41408213054a065c07e802922de0764047801901c6113482182cb03ca0264140821304fa0a0c0018627177a1f6484886b7202a3eda1a1c0e120e50c968d18cb685a300140018155179e0cfc0bd8cfa8597000c0f28bc2848b19e40674155800a05540f28196848310d483e41e582f60cea0cbc005067d05568b781d9011e000c5de8bd1177e2f0c03480f9086a082c06786750eea1a4c359827505060a241428baf1776025402c8199202603f45d880b9021a06940c94005800a318a060c003013f2f1c0bd8cf4800b345469a85d50b92027c186815501820e7400281ef032e09cc88881e48193000c3138bbd17662f7479d8bd705d203220f2c39d0ba217242ad8342832f065c12281e4832f33646538c2f05d2065a0f2ca6314ba15947d7409f800a079404f8198819713ac8cb80ca82ab34d42ea85c902aa0c3400281ef04820384313859903f60b3c7ea42418c520c94216819105d211420aac005048213ac0aa91948333000c5eb8bd10a1e2eda0c8ca6314ba0fe452b40c1811e00140e680e1208642c480e898f032234346568d571a1642f41a48549018230d408781990aca331c37491031926011400d86470eea19d437080cf207a03a48a3419981c242c40cc40c1995a03848588d571a1615242e485d10ac618a40f28d1118e213ac0608565198e1ba488881a9038e24420c8c191000a07f40f74191800a038485881e507ee027e0b4833c800b318c68a808f05a2001404c82810052008c13e82832222440c13985d50b9207640c8839d013e040c16580e3061a103c69a83438b4e18a421683250686100c1748cbe8807189c2018a9d0afe15bc550434399820ba41a1440f82060edc04443439a8645f47d7841514e9027e001809f179d0b2e0028099050200a40c88031004617542e4810302d2038c1828159076a022204fc00317ba11045de8069013d0646168898f000a17542e885c90ac6064418682cb196630e469b906b05d22982165c629222210b404c910304fa0a0c140808f03b20b2c2e485d10ac64074821820504e60d0c207845f232232dc644841501da0114655906102f631a222fc2e91876460c5f0440fa22209cc313840308be46442078cb68807100c546445f8c4e15246918bf9081f105453c857f14f9100e54b83f914ed0d0e0478c471a8645f48028d2b021e0d0a165d01d20860b2a0c8c2d1000a0264140819107ef17242e885630006189c5de8bdd179a3cec3528bd685a30014168844d07ed0b4604c82810052189c168859887ef0fdc00243fd895a03b484143f78b92026413e85d10c4e0b3c2af859486870d24022841501da029400d8c950cd90c96314842d1fae30ec5f0841515750b2e001809f179d064601880290baa17242e98169060a06440ac409f80062ef45e88bbb175e0ad4022841501da002688680a4800b00148ba82c918a9001600180050012318c04f82cb178e33d40bd82f6859717542e4830d0c4e0b2c6598c391a6e0ba48cf8a68859717542e4830d05960c9457486510aca0ba46604325864a0b2a122c325048a465c19b8d06864b13ac7eb82e919750b2e52e8a6309d615946a94199818213ac688409f8012318c2ea85c9000a0c346638ca7185e3364174809f073a065e3138cd317ee03263188a92813f17442e48ccb0ac633c4530400998c6001404f8073073a11342ea85c9061a18a4004810301c6025421680c91a1a322c687885d17e903264008833107e20747eb83f905d232ca04fc5d50b920c3400890110ba6410c8588433097e002404f8d0d195a342c6888c351a1e0d2425684eb150233d44be8249075a2f7c19b80c8813f174c2e484bf2162027c0618fd7032e32cc6908d3105d212b452d41978ba6172425f8fd709d632ec69282e914b6129c0be8d46813f174c2e484bf0866410c0618fd7013e043c6598d211a62065c5f940c394ba465465d82e91881027e21984eb1fae32ec6408d3d021e0ba407b9024801317542e4830d00062ef45d98bc71e760b2a002c0c3000a00240b180c3000a318c04f801103320bde6368d1083330e74631901105ee066485c875e833311042b2883b15d213ac8908c810eea19d40cc80ce85ef0e747d780cb85ee354a04fc5c90ba2158c04f8d0d195a342c6ab85490aca2be204fc09f1a6e467c64c409f8c4e032c2b28b050c62027a065cd5309d6032a17bcc111a850ace8c38b00840742e469840cba32e355a004c003179e2f742b28f3b15d100160378005020a0024071816300063cec4194009800a000c00481631769002600280031f7e))) (q (q (ReplayFast.packedGroup 6 0xb2c0aa804f1f523e8c04482630323013c0028627065e038406c8fa30c5242c42cc83e3059e09d20aac0050662314c0088629000a0cd40e380c10662189c19781ed05960c7447485c90ba63d44067919502ee12e2067c57903522ffa060c00506620032008c005066a0c7431485c10baa1724008830902aa03048888fc7038e0b3c0ae8f5102d6188447780cf001a314a067c6271232245448b80c38ae23cb2060c155000a17242ea801106120cd406780c30c52071c0ae80c0819f040c00285c90baa0c247ed83350c52033c82a905a819f00140f68103012a038c02783350c5217542e885d3053605740448223038a053c01b80bb075e0dcc1af40c3800a0cd46528629000a0cd40e381550b9217540088309019e030c0c88c80818718a40e380c3032313ac3d2815d1ea1030e0618bfe819f001419a87af02aa040c2e485d500220c240f68fdb0126038c219819118d232046358be500d20abc27585651aae11340cb8c7918e6033c20a83490cfa0ffc36986f8832300140aa85c90baa004418481ed1fb606440cf41a38f5a15c4191419f800a17242ea8011061205543148335038e05747a888e88323040c19a87af012613ac65d8cd317fe01a415781a901d23f820aac0110595030e0d48fe281833d44477409f80062edc6318629038e2ebc0d48912803319a43b9869080230cc4002c011067600440028003003205ec5e78bc70126078c7ee81b5034a3fe47dd800317862ecc84a8baf17620aac03381dd0086027c050866b0eea19d41208bd0813f000c1418289215e2efa00cc011067d005608581448023004403880051f76025c2ea85c9002a078c0d1803104b60cdc183401585ee005489c8c6e802b00140088071061e096c0188f91031e067c065802301aa06040ba81cd01c2025c0d082610a8600d47ce80c1034a44147dd8015183e194403381550d7e024c0618fde802b024c3148fbb0ba6170424c807101120f1c88280970ba2189c16884030b3200541f4853d0b3a019c1cc8411003232046928d3d01ee1c1c23140198032027c2858c7c8033019c68b8c1d003212b40858f4882ab31ac2b28c8681873ecc07b888a813f143c2868d388033019c313859b0a860b440aa8d17207a34f200acc29187e14346204011800a025c00a81e3034600c41408005002a3eec2ea85c9061a000c008809f012e078c0d18109020a3fe40c7819f1f760a14061819103ca18a42168019199a34dc61c8d2d17f602440ee8145087603b48164191812e068c0848027031e3eec31480e3085a10cc22682c90322333461c8d2d17f634c4690809107f9030e0618c328597000c5e2428582f6000c3148bbd179e2ecc174842d0321005600a82f684c733142b28d06802b001406580970c52005488882810062068438e81ca802b00147dd85d50b920c3400a898f04c60cf200cc65100320642131c0cb031e067c0ba8fbb04c509d621480bc84c734d432881dd19ae15946128fb30216079404986510d7e033c33b87630d12051400cc2e9194e15946604015800a3eec2ea85c9061a032c04b8629002a4444140842d006206840e5817519f630cc0618190802b00147dd85d50b920c340088019002a0cf2061c2e9195500560658181002a030663a8d2d0a2234ba00ac0cb0ba217541118103002a02440368fbb03ca063c04b86290186013c04483c704c60b5405e859d082210a41f18373216205547a182c902123114060827505d231a407b8cb684eb07940a286890ec61b3418f42638c4e0b3c85b8594841308bc79a40c38c52032c0c0817502060054048806d1f7607940c7819f012e172431385d3054610b40cb81cb05aa0684883859d0042042425c8089078e030c1fd83f901822b1c8388ab88033001400c80ca83cb019c0348c2c8183033c33986770ee61d8c381868908c605141748cb68033014c79e85c10ba2189c86880e1216216641f182cf0a7608f200acfbb199a329c63586b1185e333c049806905d210d407b80cf0cee1d8c34486a9028a01a43138109002a3e4412b80e120690016631800519ea001416580c0800b0304002827503c900161048275000a4414131801884f7000c79d4263800a098c19d401980062f0c5e78bdd0b560062131d10500062f0c131821117760a7c1428f3b137d098e00182d1179a01c42e485d304b60bec5d98f3b04c62f5a13ac0c104f605ec67d800500e20304882820904f617542e4834307ee0a8c0278163020a05ec183825b040a09840448095040207f405d9181082210cc1db827487ef04141fb82d4868705ec1a143f7866e041403885d50b92058c18381fd04b6098401790ed230109d6060817b0562076400291052022080482d828304ea1ad439286970dee00347d6834907fd0d0e03885d50b923e740b1830684f7000c19b8bc4841300140608003220a2efc0bd8cc48407084411f4197832e31e40768be4832f03dc0748bfc82ab10f48b940cb80062f6a060c2f7040600140cb9175220a404419e80c10412032c64080f7086a0552104c0cb1a7905567ff81550196354c6698565041220ec84f827a832f00140cc9105081e100c1688343067a0fdc0cb440f85621a148b44403886610f48ac43f78b92174c20183f71a79100e2e485d301ee32041fbc4eb232a060425a434380d634948b58d2285a311348244197867a) (ReplayFast.packedGroup 6 0xc5c4dd46358c6a2b8c5848ab508ba0e8c77f46358c6a2b7c4c78ad08eb30c5409285ff0bf6265c18c88e711ea263c3ac88e4932f0c5409285ff0bf628445018991131e28024c8c3150eb3139431246358aee1d6431a498f922e130c2808985063a430419e872b03e214524c4c51b0a65261623384c30909260e3268782922f119c26190b3090a2446387877e911717f4504831911da0c5444585fd0bfe2b6c2fd8aff024a17941008139067a2b3418e8467090a1c2c79589110c6d222e2fe888a922b18042fd8a0906320c5c47689c31227080418a833d06820b3419781eb03da070c0c381830162139c04449118bfe2b6c2fd850115fd222e4458afd099e132c5668adb1ee621ea445c4c10bfe2b6c2618acd111604e443d488b8b9a126427b887b941221d618c88ec90bb044c0ce483d8ae218d23ecc5c90c591f1e2eb8f5a8c3b14c433a87488737187420f4391872200941cd47af80b6108c1a783928f5b172c29d47a589fe14523bdd0c10e6a14c42db84828eef11cc22843518bae14ec7ad806106a20e4a3bac47309311bee1c484968c3b187437d4773a18214043b5c72b0a251d8e306815709b212e23b0c3831eb51d7e294803689e313fc278475d8ede185a382c3710b121c123adc7670c2d1d462f0862c8e9f04f4207474b8a52149c01b4745899e120c1b084308e8704e424c4741859e0cfa39ec2cf0b5d1ce60bc81c48e6f0b3c2d54731842609fa20ec093011a1072397c7690e91107622d841c8e4f43ec392c71f0ed2185a279c46909e51c8e04a91228e3b008411d471b89f23d940718095038d1b760fb86dd01411c6602d80ba8e27017411f470d8e1a1c260eb87088e1b1c3470c81df1c9d1c360ee81d903c2386a384c1db03b238ca383d0690dc11c0e07980e701e23742380ccd100fd1bfe021806701d21bfc00a900f0cd11bfe0d780a08dfb178411f46f9809e02ea37bc0ed008e106405246f5807e01fa378c4f50bc618b21acc4f70c590d5e1ac83570bb91bbe2c8849e8ddb11a427646eb840e44dc7e5824e8dd3181424e46e7a1fe028a371cff10d3607da00dc58b00351b7e26a847304391b76834869a8daf106405146d5842e08fa369cfd104ad1b460a386cf9e8a006a365c34d07251b1e2ef862c8d7f051c807867e8d6f194c60546b5890204ba359c34d013d0b16226834d077d09de15382c504ed1ac61c08f631eb51ab60e7866f8cde162c0fb46ab869a0e5a354c1bf0c590d4e1a983510bb91a96302849e8d471934289469f89ee071a34bc46906170d9c24143038606173c185425584aa41141d44009811a002203cc43d00f11a4e0468c0e8d2301cc7c7401583a20052346c1d122cd1a2e0e891328d1302345f3468580ba08ea341c3db1e9501fe032807e80fb019403e408180ca02020c9c08f0325093e034824e814b02340524277812209da0cac08f03290ea603583a8814302340504401812610021d3c06b074d0eb603583ac875701ac1d5425380d2094a12bc06904ad0946034825084ab01a412a414d80ce05320a3c067028d052603381488297019c0a5414580ce05121ffc09307fd028e04680a2814f02340534405812610120aac5df02a919f63b587608cf71dac3a046798ed61c6233bc76b0d9519d63b587368ce71ddc37e45838ec6160a335c7630d4519863b186828ca71dcc89a45798ee615e2328c7730ddd193e36a86c68c9b1cc4397464b8e621c8a323c7310e35190e39887128c831cc4380463f8e621bb231ec75b0e9518ee3ad87428c471d6c37f46218eb61baa30fc75b0e71161e3bd85868c3b1dec3a245c18ef61cf22dec6d30e4d166636986dc8b171d3c34f45818eea16022c4c7750dad161e3ae85bc8037193c00d45838c96006a2c0c647003515e6321801a80f703bc032807a8a83043c29fc0671ff506460e781908a7b177c31140bd812a02f229dc5e10a79096e038825a8813026c204440d8136103212fc07104bd0976038825c84c301c4130427f813209fa26dc6270c8112ce313863c893f189c31d449d8c4e18fa24cc5e309310efe03983be82b301bc0ac40bb812a02ea05cc095017102fe04a80be893717842a044978bc214fa22fc5e3093d11462f1849a8883178c24b440f8bc61272044c06d0111102e2ef861e8807177c310419d812e06720d0c09703410f0603983c0878701cc1e143bd80e60ef2006c3f500190a0604c828087fb000c84443fb8bfa3daa1fbc3551e810f160298f3c875f000c5ee437380062f5a1a1c00317a90c960018bd08647000c5e742f780062f32168c00317910b260018bc28567000c5df428580062ef213ac0031775098e0018bb68483000c5d941b580062ec20d1c0031769067e0018bc6832f1a740fb407ba20201ea0c8c08f021a069c0c9415589b617fc30e40cf99b61aca060c1d900d20ba487e409f80e60f12008c7250da1003600285d50b9200347dd840a801b00143138011065e03840068fc7059e16646ab86f1056600140088627065e03840068fc7059e16643788d57013e068a006c01102aa003404f800506622a3c165804f1f523e8c19a8089130606443788b9304920c9204fc0c118c500360aa8c63000a189c008832f03da0cc419a831d0c5217242e981c7013e00345ce89131ea2033c0bb84b92341027e0018f3b013d055600280110662)) (q (ReplayFast.packedGroup 6 0x158403682cb18ad311e62e862c8ac32a5c2b0807318d2311c6ff8ecf02e6143c7324c6980da365c6ae81730a1e35d2623c3c70056007454b848f072613e401383d1027e380261dc5eb0c2d2a5e0398c3b188e05c46318a9698cf01cc6294c5f93c6435a623c073188e317c70483db1c0d317e1e983d11c1d311e039806d188e357a61dc0731876317a631c06d18aa318c1e78db298cb0c643d14c5587a6315254bcc5300e601b46bb8a971b4d318e0368db68dd7099c3754c618ef2435a62fc07300da36546cc83cf1b2d3176015801d0bc617841cb4c5ba2b60aca62cc00d0645315e015801d0ea20e5a617cc2f00da05e46cd4c5587a23c52629ceff07b63c0a617c0731c1a30bc1e88e10841b083c106858698a3184c627c5870ec9311e6b183cf1ac115860368c1b0ac2311c6b0400f8dca411c7a2904d001e051a626c2490f9d311e6138c470ac201b46cd8561183601b40bc8dae9897149429d4c498bae172c25d47d38fa6363231fc63f0edd311e26984cd10d604e43fb8c4186321ea22b0cc1b0ac230de0398efe8ac30f4c61b856102f2306c78a4561983638422aec5610b96157261fc4f50ee930ee76f83d31da530e676683cd1da530de60d8eda986b12842744c338bce18ca32ac06d00e636a21d6c655075930c60368d9a985f01b46b24c2d80de01b46b54c2b80da35ea614c5fb0815309e18a8ee08b13010403e83710b12197a612c4671efd307e16783408e0f1c1c0514c1d8c020c442054c1b80e601b478283d11b711cce16c8732983309941338d90861b0c7418647338a3626242fb8732982f01cc0378473097530562fd8f6a982701cc037806d1b6a35a42538da88fb718dc351c6a30f051f4e1328d928f671ecc3e9822b045e1f6a608c26904ce3a02607c5fb18170c5420544eb8a4a157a0cac07100de0ca4181401981da076c0d684eb0dae00640ca4c09868a0f2c1d3490d899624321ffc43508260ffc1b786f38db21bca603c34f0811065608681ad0329301630384b29807086c12d414d83ae043c0a647f586ba177212bc2af04ad1f1607d80888e4318f439047b38f661f1411587f48f6708cc11687b297ff1d9c39a853097fb16345fdc603093d2fe6270821c97ef16e41724bf58a3a14c25f9c607065212725f8c3690a6116d62da861f0a6616c42dc86151f020b922dac6c30eda0b942da86148c9713fc32585b70b662fb62b38fc10c65192e27f864b11052fae2928f5a97cf190439d4be58c1a12d2442c5710c3b147430e8566910713fc276480d8ade147c2b3480b816e0a823e6c377070e00da3e5c2bb0b451f26017825b0fae1dc432787c9101a1f345f188848f931f5c3b8864f10161f2406d87cb0b2e15bc772480b8fae1dc432780db013602644058eb71dae165c44185651dc9202e3eb87710c9e036c2cb802f04b62f8c4058ee48ceb19d43ab480b8ade202a5f1c2491d452f4609282e48faf2f443eb4be18e2a12c25efc5fd08152f7616f85dc97b713e42164bd789ba12e25eacdf71be206a46df4baf9bde09946f54801812a007c04c802f047e0a8a3f2c09501320a823b8c09501320b3c150464f862a21244008bd10fae193c5d7879e8c9f2f0c1128bd5024a1f9416c82e50c9e1dc45e74bd5812a026404b90f503852f4618b87e4979f17b430a4bcd813602542164bc9845a2f1e28e853281b3036404d8627065e00125e2c3f909d9135e26b85ff1ed52f0e04a809905452efe00f8bbd805e08ea5ddc14105dd2ede04a801f013200bc7a686fd05452ed600f802f047d2ece01d807d21fe1a225d8c2010679208e01680d902b22ebc3cf8bb1176a057c4118bb31091208e5d7879f005a03645da812502b23dcc41188010bda20cc23484cf1f112ed65d7879f012a025c10081c2976717fc2014bb1812a025c0b0816703852ebe18c87e492f306b46e5496d843209724b4c05b017908864bc896d06d225a210fc21f044217725cec091054e432a5ccc21104b9101621e8349075a300c2024b8b812610fc3294a9d856a07848264a978a1a14446d847798ef21d92549c51d1e692a3e29b8a8d9e6618524cdc06f133529e62d189e38cae1db24cdc073096d1c06226849e85e710dc1e8870107550bae17585b505e5263e0eb810f03251ad602586b4922b019c8c9491380c200da445c60b0bb91d4e16680af0541033e15382c3019e43da08cc1e902320562325c64b0f061c8431e85710ace16c4319463589f202dc0e543c3878618042fd875306320c5c31a88f51226272a3a9c5fb142218d618a83c30c0217ec31a8319062e1d4c4528201067a0cbc06a81eb03da07140e1818309f2013c05e47538c6a0c6418a85fd0786245430085ff0bf6244c4738501119a225c13082491d4118d618a85fd0786245430085ff0bf6179450185010fb2222c45c831b133e266c19d82cf131e28343a985770c69266e45c831b133e0c7485987810cae263c1a081fd065d263e15d82cf141a15dc2d1488b8a02080419e831d21661df43c190c1219e193444547d98b7e1f62445c4f709f228044ff8a0508ce130c2418f230826144a3acc9850a021c2c31acf2b0c650f0e44581250c0217fc2fd85fd0bca0c543ac820102720cf41a0831d05760cbc070862509ce0f0c31a82cf132e266c4c789d794220c5c4e5499b937a0c5c50149979402) (q (ReplayFast.packedGroup 6 0x18ca628c2d918a134a61b6877a9a4b08b479a45598b7e170c2ac48bf934a0c6c45f4937845e24da691c02304b522de18d88b6981717f46054d218a0218ca2e0c5c10ec9347e28d85e91e6932ce2f489f68ebf126c29d838d0ebd191e32686470c8617c4233850119653466306815717ad1fd62f4861486b70d6c3fa4c69989615743ae8f9e86bb00d4012835c91570c5c45549ab863626aa1aec35d069e31a268bc059017534562b685a69a2332dc20445a98ada16a2687c36d1ead343630485589a1711a42e247e38fc61e7618c879c9a13112c2d34d078c4e18142ee4cfd8ece433c7914cfb93fa0c644704cf98a022dea3a7c4f507161d3a67ac45d0a2d33ce046885a99e3023442c476ba19e1daa3a2c4cf0e8a1862676c201067d33ae16c82e499cf11e401b4ce382ae314a363c4f90d8d33860fc80e28e8b13e43b390c10e89171628f85e90b89335e30185250ac51cee321873a996f0d7466b472f8bd21cbc40647258bce133c3928cb699bb33243b4c7690efd336e1c08bea99b30d845f54cd7869e3d6a669c5bb0909241e18c8906999f1d9c30c4ccd8e8e1d542d04ccb88ba1682664c5ef0aee18ca663c3191239331628e8c5c998726242d18cc184ca15325b6cb730aee2db2599c5710afe2cca65fc5710afe2dba484c319121132ee2b8857f149d2c5e26584d3162d32de23488829967120c25783c90a2532c623d85dc98c313fc6304cad81f21ada655c51d041132a6012823e994f133c24445b5845e16d2652c0290501328e16682a4993f15bc5b847798ef2185a430c861166d326e1c08496993315c47cc4c978472125a64ac38107d91da63b490d699270c3c18147e7811a1f9a646c3191209322e2f38f349913061c1f38182964b133426784c31649321e6418d4f0a1e34fa640ca0111cb0c644724c7f9902142c2888c7e990b179c2f689fa9483133c2618a40990331ec2878d4498d713342678a1e98af17bc62b43ff868e0ffa54ec06915391d662f8875885e703cc179407981e601e2052c10d18d5011602280a48b0301a42c0464b8ae2192a36bc0ed0dad1a4e01d86928d7f010c35f401580ce0052344c0e70d11264e07f8992987306840198fdd01c246240f5800485ef01b403982f718720dca3e2c04f0f8931ce28f856a98df04e42074c6388b6144a62ec22f0a65315626a8440980b0ca46024c5389ba12da627c031004208fa12fc21104bd1cbe3978616988f16944f18618986f176c1844c359f9a01f2618c053203130b6225859684af082c12b4c2b80ba04fa5ffced71dca159475b497998de25e47234bcb8bea17ac2f88ba696630f4461b496790c22cd42b78b3890c315dc2b88b308ebb182c29285588d071d746d986831b6d1d7662a8c528df30db41b589668d2b03ec37c468d8a5a00da125c5e7049519fe10c827e8cb7023c08781d70d2919562f4851b17fe1852324c4cf099621822e2cc4f0c2915e627c81ca811b02346168655011a01bc1e88e3c874313d4207439f8b8a16fc25f4291866216ba125c65b0c6502360468c63186205fc3468c2a811b0a4432a8c3118c61a3462e83a1179605fc08583c700e201b4031802b003a192404680431b5a361c6bc843d069207440d780e9073e10441c9847f09ca04bc61a867f201e15e41258014873f010c046810b03a203a41cf86be8c930f1c0368d5b0eba192462343a18056037c8c4439f8cda41a481583a1028e03341cf8c7298f3074407a891498d308ec24b464981ba192400243a18d0e0e848844b9da1ee44645ce4c358216245432984a10cfe30d21d0c3a1028d31763468c688dbb03a436e4c35986a04ba346c6550d1a0f1c1e683d118ba000c3164c3588fe13a2346c6551862318c1e8817f1cde19541e88c630522042c1e38c81091e1d7463c8c670d1a309c61a4c79805600741c98411007a31e43434c818caa0f4463ec3cd1de531e683486bf1bbd317662e8d1a98eb11f42ee4c6398c61952637c1af034e371a618cc6f186131ce021808d0216074435f80e90cda19a481585830ca6092c0a2475d80560074213875c98df19541e88eda98cf077c25681468cab01cc32a8ed29837123c31646559836319c32a4c1b82fe306a61bceef07ae3bfa60dcc1b00e639b260dcbcb186d1d7624783928d5312bc323875c814341a4050465580da01cc1488d950caa1aa46bb8da51797143c60d46bf835e1afa2c0c0910416160235fc0e901451aa6039806d0d5205fc6d346a9899a01b403986bf1ab22f2c17b80d3003a1aa405d862d00e601b42138da507aa3672354c06d00e601bc35f8d59098204940c2806d00e62f2c17b86a88d7f01b4039806f1ace042c6378d6d03ae1afc6354c6f81ba009c7c84c6b808606b4097401980960062617c5d7081d2a5e27a83890f8e103a32ac06d00e636542648da702fe35dc6d2850f0ca90a4654b8291185d31a6039806d1b56368c1e48db29873037c06e807300de01b401580270ba6172412091891f2212fc256827b10dd1a2e4f185a08ac30ba4345429198d60a446348c6e852315840398c38814b0a440524c718eda1862635c3cd0ac22a5c0398c3902f238122b0c561152e05e47088c6b00da0f446b24c6b98d631be0398e0c98db081c1274c6b8ac231a60bc8a9698af15dc2a5463f8c7e0f722b0ca970ac2124c7014561878e) (ReplayFast.packedGroup 6 0xc947c880d501c203240f4818509d20d442d3859b17d618240308393069a12fa192c0310e390be61348ec085a301847ad427f818e178413f862d0ba2125c100811385ee071c0e580971fea044c7d2805f000a0b1e1a7803684ff080413f42b3899e3f82148c40d0a4e0d3c24b427f818e169c62584f90a76126c2938f550726166c070805f1f6d07960858146836b0b3c15240c78bc209fc27b862d0ba2031c37d835d000a1f140da8333059506d62f084f70c5a174424b805b0df606d460f8993017906d62f084f70c5a1f141918093000a174424b837d04ea312c2ce8331059241dc2c08283053e0d0c4b68ff505f20a140da89e503ca1a4415491712011031e2f0827f09ee18b43e282cb0522031a0dac4f70e71031e2f084f70c5a442c15980910b3a067c00282b107ea0d741fe832508220e240358437036a0b441b981bd0792078406386b684ff0b1c13f84f90936016c7ea4343859e0a0414f427f98961f142f0862d0ba20b2c13a84970f5e00141988333059209fc0e2815f068516067e38c5a868717242e9817906862c7c7cb84ba84ff1ebc0028fd31fea3d5405b827f18b50b1e02c87c5058e160427c8393006a1cf411d45818f5e178431682cb05220012163c7c50bc20b1c0e081b90c5a0b2c2e485d302f23a041a184b9163d0b1e5f587c5036a13e439e8e78836b442c02c859d0bc218b416882cb056606d40258ff704760a0c05b82cf06ba0b240028323054e3f9c1998347050a071483b8fd3058e04242c086b89fef438c7fac03500623e447e980e11d7b46240024e7980b239e405e4ce780de07b408e8ce702b13a7e6cc8ebd04d23a7a7f5c25d1f0d06de0db81b903193f8e11d85291eb539e607f85aa9b07182c7ed85dc9afb14045704c119b0635f46088e789fc3134c5524d8f861204742ee45ab9b1e16aa7efc60d19613f6e16d8fda9b1f035c2cd4d839b06363a7edc2dd006d3f662d984829faf115c28b4fd58726149c29d4d8384d609946c14fd190fe13f443c41f99b363afc1348ea28337066c09881f903853f3e306847b05ba17727e6c4f71e4a00dc09a8498967f072c0e481f91f212c8659f84cf1641054e0a981849f0f18347c34bdb816e2f6a7e4c15706052de62678a58967f2cfc2668b789d2f13445534d8f9d2e30446c74fc385be0d4a7e0c115022e17727dfc4f7093205fc0e54ce183fe33827dec4f9085d3ede7c881c29f6b14044134fb385d21ff25c4c5e9171131ae30a90d718d5151e2a385869f6328ac22b8a1c9f5f11745968b0e8ed31da46194fad81560b341504fab8a3a2fc22b5c27307ea15aa7d4c34d07813e9e28e85669f3b112c7f541418be205025bfc46908ce2dfa7ccc57114f23df27c7c317145d1a3615c810d221d14ae30485dd061b14ac34641418e2a3cac2378507096218dc0a0830c9f0b17b46924f818ed2358a692c51d1a491de62f3877898e331c429942ab855603e47dc4f7f88ce31425f0cbe10ec91c9e26587269ecb0d846af4f59862e28e233ec2d90be619f2638c61f18e13d461458f40925724ac30c4b9d854e2e72628c5ed18a13cce309892b9e662f1a059c0b30af11b8e117892a832306440e780f70dc534f616c85f90cf926be4ee8317149924de49b83171a7924de49b89ae9e9f0c545d84f4b8a361af24f0c31713c13d2627f850116fd3d0628e85689e7b15fc8284f3b8ade294233ac6750b493bbe28f85f70ade3b3e124854c9d03057c0b281c49ccb0dfc6af4e4f88960d6c8c447218e42159a723c03508f938ce1fc841a8e1f1c3c87d4e1b86ae027a70cc0610475383e2738c149c1b117462347278bd61c9a683c4791a0d38262bb8d8693c7278c2d24e0788f21772702c45b1c030afc6234dff8ae235623b9c4cd0ee63d626fbcf7721f11c3e38f870f21f137c627386249bdf016c0e44deb8f9a3d6a39cc17f0e71377e1b38f589ba3355c4f18f849b971db431d854c9a1b14946864dc78ada127a54fc18f153d36fe2c885a69b63149424b4d0d877234326d6c2d905dd188e23483f9099a0d9c22b84830836188c3884d9788b6364e2b885a09b23008c01a839291171784292888a8e4b0fe43924d8d88d24362590c4d31641361e15f8d589af30b642f682ec98d717a45284a1f98d6287c2668a3698d731ac2698a14964b1f140c14b1f964a2c5c58f4d779e2a39cc5b4c50f1e352c7e5b484c9163d2a6e2f385ed0bd22a6a6bac45b08ba284a50bc4cb142d35b628f856f0ad135ae2f685eb13e129266b58a4909fa290a6b5c50109fe28ea345c4590d1535a651384fd1449079e0f381c49acf11cc683476b87f21daa6b2c35f006d358e2b88c328c970fe43254625862a18923b5c4fd0ed63c8a4ecc06713b12cb622d845716592cde22d8457166d35863458f7c9abf13dc09c84e308bd34b609c8d2c9abb063c7974d5994f2435a6abc5770b41354e2af855b089a0ef26a8c3891eb5353610b823a953f07c40e249ab869e1032463c5e70bda2a7a459c8b31356231a67cc4ff19f1351e305852d0bb93516119822f126931be27b8c6e9a8713d4059838b0861350622b8512925708cc4954d3d845a252a69ccf330c2534de30485dc9a6b138c24c4d3180c20174207435d82b61034225873706b934be5468bf499fb33f430948b3862e0c644594d2d8402072a695c57f0bde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12ac31b80dd004e04e40ce8e5303ae043c2a086871fe2064a03cc10b08e212c200dc83720620bbc3d587e1003618442f2807901be13a41e3824d043a185c3b28f2b1fa2185c3b7864d0eca1c543b390cf2182018c43c886d10fe1f444c28467206a3c8c87d85130256314425884af01ee07441a4843d031e216410782470cb5093603c85e5061e195418e877910f219643d440df80de01b4013801d01be0874187902c843b204c402879b100d037e0368db500e23ab44178edd0ef23b9c19882f90fa101e606f80dd0b9a034c039807100de01b4031802b004e00744288079078e138c10e8ead1c7e36d47808743081202ec0ce8f0b1bc2394c0498349087a00ec07381d700fa19747f4900f0ca60ea4126854080f318442f2807100de01b4679808d0c2e092c3bc88530ece1d943b782b9063a11bc39390cf0e2a193432a87091e4612c425785130c1e200c2a182e900f2362a428c87910e6138c046885090e701cc0388ead1e021c2c439860b100e20bc3bc48378fc240c400d84cb0b9a13043248c650e8713dc3a1482f80e201bc75682e91c7d1e6e308860f0a86179430b866388ce1d9c3b2876f21823cac38a864d0c8e26147ab8f83186612bc289851502520d140e9844501ee07dc80183a88b17162c3f0465580e201bc64942ef80361f8481886550f560bba2c5c3190f350bbe2f286030c0e185c3b7864d0eca20bc18e86390a26145407b87fd011a1b2416c82ed05de20dc124887103a20204331858b063207da438c07300da36a42a48dba905f03740138f9100de1c342f286030c0e185c3b7864d0ece430441785130a2a03dc0468827106e1ff43dc881f04922614095885980e201b46c58e4900fa069c88046558c06132c32a8872905f01bc03686170ede193428a81f1067a0234417818509c6205a417c07100de05e47568e3f1f663b9a3d5d0310f55203e27b81391a691956046885100e601b4260864907de023442883610706195443847ab904e13f441747a980de01b44368985024a04a40c182010f551e0e09c8c648e2f15b4125470b8a92092a31bc77905d213865f08c3a828701bc1748e2e803740c400d87f70fe2309c2fd85010ff5006e00d903109c2389431b8607101e180c4438877203e21ac039807100de31347528e2309d2050c1e38e9d00e601b40388d8502f205fc6fd8e5f025204ac2a3c0ef03ee423403e401b9c4a40c443b801b0c6e01c403784ad1c52180c4438607189a203a00dc4e11c4a18dc303880f0c06221c818887710d6119c80f85e500e2006c38b84b1095e151c75682e90a923b9c31c8f1c8a8f40c42708e2510ee407c31b84e9078e181c407886b08ce1794301888700361c5c2588143095e1cac16c85130a2a03dc0f887830e161ea42a385e500e237f40bc8587067a151431c8eb28f5301c40368129025607dc34e87cf2116092403e8d8a8f0703dc233807100da120c4c2812903ee1a743e7908b04920e968098d8a80370b64233878700e601c4037806d00c643044c281290256049c3d482010f9e09247538d8b1c4e39841d281430d7a03bc0fb8523003518de81884e11c4a21dc4358467203e224481c902508ce01cc038806f00da3ab471f8f010c6e1df43c190c10c8e120c42c836107d518de2f286370c660ba42a4880f0c16221a812c4e900e601b47e8877d218240942414fd18bca01cc038806f0c6e18cc18e856d0aba324c3074e25a06238946134fb59f6a3f42712c5fb1be22226046903c89c340c4039807100de023481d8c270bf618042fe9037207a13848208501207e22243e8824920523892820c87909fe21ba81fc07300e2140425684a511121f441248ea4a07b2144280885a988304e4620503b811a2164819c4e3206540e6448850110ed40de4038501102540c6818899aa06b133c866503380e601b41f85031811a137440b502d83160624100813e982f135460b47cb8cae1f2a814c4a31c45330e39a874713121e067a0822504e60a7a2b4c51b0efa1dfc3c087350cf6195c661443f8aee17a4406851f0ad2355c6ac843f0a9a082c813c0f9173940961b083eca0470e0c5f5501f89421924261886aa03b155412e4fbd816e3ef280cc6270ea101160758044a02f019c812400f80ce003a80ac1d103c9404e1eb804100f940460298f7aa01b13741f8500b859a038a804c7350a6d278e4f18614a00f16440715005893a400619580e29fff133c2698b1a9ef313fc7bc4ca38156328a217c095013610ba7fecfdb1fbd053e0a783089ff703ec05e4ff98a4e0df47ad48239046062a7eacfd509353fde19a80048aa7154c2ee4fe18c16157a7cbc4771f213d5620680049d2314a411b853a9cf3078c7c84e0781c2056c0024cb1811a205a62dc6b9179714a429d435f88f20d7a5c4c59b0b4d279614082a09327125c29482808f5f1834703471d97962e2236bce911b6e099c75746b985020a8a348c23b04223e1a342ce891bb60a3475b458189a624f21fec60919610b1e04d82c686bb13a476f41e9a1e6071a089c31d1e59031e06381e902260b3c0da82a1046e0a02089c4f70402044a13fc0470dad044e2f0862d0ba2044c1ae849683d3031c2f0827f03d218b41fe82cf1fdd0ff6100835d838e072c7fa868483d3080439e84f904fe07a409b823b006a14a41c98f5a83d313e413f80c70386) (ReplayFast.packedGroup 6 0x72a42ec4990e8621721e6c3cd1b420f4477843cd87920f346d7463d8c7a2f5244fc9e7099e274a448c4f9085122260d486ac910f1784101414b83a2129c0a5488580c20e623dec0e717650d3e02d85e10bc60d3a252c05f027d0d3e1a787bc8673104c19c407d894a01f23d5cd1d00b61eaa440c915001e005c1d3487f9d123a8c1338d9a90fb244487c48798faa16ba43bc3d10792368a3eac1030f2b0154044478f8f2a0c643c747958faa1e52432c4cf09962192439c45b0a2d21c623384c7090921b61c18db08fab0c6c3ea464f92f2193a34fc095012e1a7a3c7c3170f1d21ae27a8389085d1c862cb849e89db0fe439084ec90d3026c04a83810855219e66c8f5690b71f9411d4859982a0604614485787320fb242ac5711b0d214e01a803305bd1d2623783f91a7a1d242b3485189ea0e2461786fa90970a8c6528b58906f34e45fa442d886210b41b083f5110920be10081390c69204e1c78c96901b0a8c404c0ff01751f862f087e08f872f643e18d3e83cb079451b47d187a20f5c3e848038ee21f5a3e8c7d11a4d1f0e1e88d2683cb0db4516407d9a061f0c19b807c82cb03cc0788ce480fb1f0c0bd880302ca2f646218cef007a03c403e865d201e07941998d1290071f0c681817b17b20f6c69f414982160522129c20704ce094a3fdc91d045e227a0b2c7c302ca340a3f3c42117ce14da3f0c29b04791f4e3e283c505411f4668e80610f551f3e1038251855209423e1c4c118fe31dc28685111a751ef621183988e0f03b406f84150e0d07960ee81e48f5717842f186aa8f5317dc76747a39d4638c41748ec685f315bc17c880c8f370aec12343598bc60d623c3cfc1006d1dee3bd875a8f0b11642d2478389ea0e2422047819ffa00da33ac6750a6d1de63bc87d31b011de63bc826904ce3a123bcce7f04d63a6a0edc1d703b6390a3b4c4ff18651d8e2f584fd1eb90bbe27b82ee8de70d1c20086f306e11ca60278ffa851b105c14689cc8e2f267c11789248e173af41a780048e1311cc3b146cf80be110231fc46f178918f6367863d0c7d1bae27b840e8da711cc62a46cf835e18fa349c2110602096a338c0e700fd198e24e85948cb33a2475f82651d4519567548efb0a923c4a327cdc11be606a46fc463f9b92069c6e2463d835a391231bc98b129208cc49a4633845608b4525460f8c1e27d411589b28c1f08bc116899c8b0f014c6a6457b861e193a2b0c1d10a8d15761a4843d0751152e01d807c8a8b3fc434d44af806a00cc7e144ab8b3219c2238c0531eb608fa10cc21904b50d562248355013d111e223843b0a250bc6033806905e1051e178814700ce1b3a231c57b0a0618ca21fc2bb0b4910e60ab818a874b13f428a4339886a118a181c2590475051e17682f103ba051a17cc4130b410bbe7928440855710e40f082aa858f07f41938338856b18fc309424d8ae2179c28f90d71e5a1da46c387670eda07843a3863b0cae152c035843e848f147430f863d0f0214ca089c57102260cfc15d8d58843b33342b3420f80c20b1a106c735218214dc17184868327078c0ce414383be12940f240ef8886302206fc43d06920e9a06ec30f0329030619a849c80c703c403f40158182037441380150ff6130461d87651e5642cc280824b05721f9c3c2876f0c9a1c543b390c10bd601c4036806309c61fbc23389851eae40d428984b1095e01e40e880f7086e413480b908b0c6e0e9200ac1930036030406e882701be005407784c118760234280824b0ada050a00ac1930182037441380df098205e40bf820d0a021c5c00a420d81be03be1878812802b0234038806f00da140412580ef1c4e39846c580151bf903be039806f0a9221c47358e371c1600560778015007a30d20c9c01b0182037441384c118761d94795808d0bd601cc03782d910961404859824b0ada050c0c982e90a9238da0c9c07300e201bc7538e270a8a12ac2c341438a0217ac260807300e2198c0a187bd10ae158c2928519041221520a1c07300e2138c3e188690ac6149428c820910cd037e2608c3b0eca3cac3b390c1011a050c06f885b09c61ea20a1c4c1109630ec3b28f2b00e601c403785012166092c7688ea1063a15b438583030aba202206fc0710a02037c85940dd81ba309c42240dd818240e4273888881830374039807100de050c06085e7041e3df43b28f2b032614048598f011d5a38fc6f3882f056a12ac385810b03ba051410686d2832703743f8806f00da064a107c0c101ba01bc03684cb0fe2064e0c28171863208043d140c1828603040b88501184e33c43fb84c310d601cc037806d003a00a41f5838311021f3c11f822f1d16129c7104171803605c2060c14301ba006c06081719ed621da060c07300e201bc03680630a0217c46138c131e023ab471f8de70f0e00f4255810b030a07c443e85150e561ca48678f2b041a3c8c87d90b306921b3c060414381ba006c037806d030a07c40a18f6b1121050e43c84cb18761dbc3268fb50a290376425812500e201bc013801d0052037409f81a5104e14046098c27203e3ab471f8edd02e2023473880ef028620bc15a85610dd63b04747823b05060a6c3498de0828714043bc891710d5037606e87830fe1037e0a18ea081bb3ed43f080dd184e310206ec7e1063217c426580711d5a01bc71f80731e02)) (q (ReplayFast.packedGroup 6 0x334349811d000a360a066c25d0a9e150c21b806b078e311471d8e2d1c56033404983a901f20a9c70e904703b6413208bc2111f3e080c12e40c58422014c5cc8f9f047e080c1bb8381018a014c1f380df028a05247cf800f042208fc1c1838106ee22045cc82030a9e180414d83e3110e01b408b8337066a058c7fb8bb31b8638ec6c18445082a219442f41499ce6058c720414587ce14445b441179f3e0c3c64486930679043e71c81691da5037e108825b001e0f9c1f183c700a60844173810f1c223c5477f84a7029208fc34783812226037c7848b430eba0972087c21104ba0f9c1e38543021e10dc08b868f222612b41d584a71e35045e101854f05ce003c1f38053110e08440368541047e045c0a484a71a96033472a4117984603346fa410f87ce0f8c781850b1e0903361bb80970f9a04846c140c588961022045c053042208fc1c089aa801f003c0ba8eda801f003c6b98d771f3e0f9c1f183c701161444781408b8212074417381450d1e444c16e8053042210dc12e85430756129c6a58116801f01b4108820f1aee3e7c1738d7307ce0f8c1e380531ae2025c5cc8543001e3bfc784843d021d003e062808b012e05d46bb8f9f05ce35cc1f383e301ee003c76940c59732150c04a80971aee3e7c1738d7307ce0f8c1e380cd021e3bfc06282831861043e08786e51e8a052c2a08e54821f0eac1d484a71e1903160628ddd1df6394420a81a90d5a029a007c1d1086e003c80b810f1ca9045e08b888b047d35de0ae81751c6135ce0b781751cd135c63e6823e840735c402982029ae31d741f18bea9adf39dc73685491cc5359661584a5092d301e213871896b7016411f499b8982266c3244b438896301a588cb1116860dac5ad4b2789fe13f45934d3d8826159a146ced71bb63adc7668e8917fe0a320efc1d503be387a69dcd3b1a7a39ba6a3c06700d238a269ec50b1aed1e1e03680510f0d34ee2868d769a733c6c73a85111e2d229618c8317114934de09881c29367290c2638a38887710ec4d94d359f76070a5d3cfd303852e8e5d18ba697e3146c5f847838f06175c37d4d23855a111c7dc4d2188b61692679c4cf1ee1040608080c899e3147c3d4413f803a009c036813e99b33a446f54129942223d40948ad4827f04fc0c44009882a10d400440138bb2004a666c4cf156d32b64b68778994b0c6448f48f1941a0c6447845cf8b9e17542ed8c97843e0a02649ca0318ff0c6447346a98bd611bc27e86a8951317b42f38a88974335f45d04c15826604ec01b4647898a191a256c4430959003e07b800e8b8717c4690438589c60e121e0c5c3078118061898600922b040c48a454b81ce152a338c2cf053d128e01d867081df128c07742c7861e0b1a38ec6110e3906f60de8c148ddf18143774c6980da404261bc2dd1b1d196e033865a96b304e47df471d8bce1c72597c2db1a8d2c8e5918501165d247607e871887a701747bd42b78536247212ac2b704a90f3e2e68c36879b163c1db8c6887972d641e683d3079e0f2c6cf4b5996b231fc1ec83d51b4931fe77583db1b392d665ac8eec8783172c2ec85d107810c3609e81350619065e28d84c7032d1dee1b684cf0ef51f6e28087da987713dc7ba4bad893e15b45fb4bab85a616ba5d4c58d18091c5686e8c3a8a63189c1ac44b186520cea233c5fd09d63e7c62541978a623d5a096d0fb03560e9203cc4670bd6133c30b90350ece1d943b790c10e2a19344388f57096201e4289804b03a204b407b8661032d1ace1f986b307e10e1609d838508a1088e12c82228ad315dc2b48cc894f329e430a4ba5887e0d0234bc4d10d2d14c639d853096b32d6477e4ba397462e942bf8ba8974715c42bb8ba2974f2e9c5d6856f1755047e08f8192888b182425d4255888a152412a411b82360b7a5f0c3811eb51a4627a84408cf7149469b401380260c22255c1571f2a2f847ed869086df1d5c33d87a88147011c1b784ab014531de2658f3298cb08f488a823e892704f42498d6498ab119c2f58f8880f7074403d4c518bb20b7416d8dea942b4004374496f8b26127a37cc3810935088637c822112dd25ae509836d1429088611086f906ce25aa37cc6f9044131368c4842a988315c47a04c35861e2ec2619c603093930be02e80590391309e03282690552406a60ac0fd0177015c05d43c186ae0f02596cfaf165a2d5a609cc13182a35cc1338e5c982b09ac1328d70982739646b782691cad2fde22d85a08a671cd43608bf70a65302675a8e9304ce36f2300c4e70c02100a5f3c36d0a612f8602e80530311244e17a82591fce1c2c7ef891297ab0ee42754bc59e922e7a5d9c5cd0bb60c1a5acc3cd07ae369a3bac4d90ee91f1e1c187c708a1292e098863492f317642e58304923b03fc02c80bd1e6e4192211c423135522061088b99047a38645f5425380820f5c48e424f84323e7c151421b84a600fc4bc401384360972007c43703a20f3c253800f00262202007c3cf03a2129c007400784d20e9c003824e8aa7153c2a94a2d8c1609642ad43a784d2018a007c00f074d12b625683aa93eb113404f415983da05624f3c07105fe17741a9811d1e4a11f24e6c30106790ea61a483a89367167c65649799f9601fa4a4c06d0206038a49ac09105624132489c35312252476079807e922b348c04449118156) (ReplayFast.packedGroup 6 0x151a144c60512dd00f627b849908be11dc23a83950512016c01e46e19fa61ba2038c62706b201c2257c4af07290a26144839483cf07ac0f346ad8632233a33ec6ef0cf91a4e18c88f681bf037c18c831b1341037e45d8317114d02fe07f80be802b005406f40cd802a03321e9c01507a51a4600a8c148d1f005466c44ab802a12aa186c0150619124e00a84928d170054628452b802a14aa33fc0151ed119f600a8a148c9300546c1461d802a1d2a300c01520090bbe00a82ee8b1700548054557802a40022a9c015200d154600a8ce08a9f00547e64541802a3f6a285c0150ebd12ee00a87cc895b005439144a7802a1c6a24ac0151ecd038e00a80e2806f005401b4453802a3c92222c73f0f51100e27e871487ff286c18c88f8832f0db40cb43ef87fe1682038cc0f00e10eee1178950875316dc5f342ff862e26da038cab3155601c417f8bf314a90e5e3b687cb067d0bfe55285ed13fa185418b8767136e1cd418c88e1016e1d142db8c5d12a101c65528aa317e601c217bcd290eb5083e1178732832b0eac7f6880a82e326dc18b89fc827f02dc15140dd8cae1e6c2d140d387f20db46e3861c811b15b4352407b8062391a039cd29199d01c65558ab314aa17b43bd406f84122542036c329176100f673c81ca80570de43484029816e13e431a81c90d7200c473c40278d16184a00dc67d0efd005600a8315002a006c046840309ce205a00ec03f00f500563dc8cb107520054187801b003a00a401387f70fde1f7c3f984cf1e4e1d9c3b790c10c9a33cc87c8361005613743f8872709fa0e940d38078805701cc03683ea805301cc03684e3007a12541f74027908a00743158015061e006c17b807300de00ac013802918a6266c23e82df0bba146440f87fd1efe209a00ac01b002a305c03784dd072e080409f4015908a005400d807100da034c06e84e302e203040fc4171802a065410786170ece4304037806d0306049417f881e81bb01c4037806d0316030474f40d380de01b426084cb031605c43f840bd89961d8a01ec06f00da0614199849c803b40cc2c58201108a01cc036900d01ba19242298179039600f425381cb088a034c038806d003a02f41dd83310ef10eee22282f70df218b43d98c90807b072c22281a5078e0bdc03684a70ea218b41dd87b303a630345dc803d0a8d129e17b807300da00ac00e80b70c5a178442b445385ee18b4038806d003a00a437e8bd31972099c64e40dd81ba01bc03683970316060c2608125108a18642538767100a430422944a79e4e1d9c860881f08a7261441340dd81ba0ea2222c2f7003a00a437e862c87ef0afc4f142ff9ee20bfa1ddc07100da396c6bd82671cc50eae05b82a4875301cc0378c5300290e5e037806d09ba062a17fc87110dd0a9e28d8dca853b15bc2d0428d84d63622144c05f1bdd083e2f585ed100d080e22b83690841076e0ed8db318fa3bfa0edcb3110ee36aa0d6c1ad1546116c55841ad88ae1174561419d863623320a5c57308a616820a2c4f708bd047e69e85a08207138c3e340db849235e202ac529042214ea023c4cf1349006620a8688801300242aa85a68013036c02a87c5028a052c08182d501120a0c00f802100a200240b5817d023e0384224833d174e06740238018823f05f4036900b064e0cf2004c28301b601b400483bd2016055c0fe81868013155c2aa805508920eec00489cd030d002660e8163066a08041838bb3023e11443868019163e019c004414b805a052c02a87c507ee10ac2aa80db035a19fc14641ad8f8a00b4152414b805a01542aa80db0f8a0eec0a582a50cfd052e14e8c4d080e0a320a4cddb035e39a2004c0091e290516016805501b6155448a87c504320a747a9842b0519036e0c0817b014334ec69c4055805a01541f1834d0142022406b817503020efc1de80d1187e312c1ca40d198960e5a050c05507c6423c044402d80da014c1088887001e022412d80d101ae2e64305802d0aa202841a683bd1226423a016c14900a60844443800f04b602240688b99005a153c1e280d720ea0284305814504760a0c06d82e702021f140ba81811c8239cc6f186ff1c290526108800f078a014c0448b99005a0284443825b01a2182c2a780d720ea05140a481011cd2014c11d828305ce1f1471886ff1bb505260a481771c05052676f80db80da014c1088887001e096c04480d109822e64305802d0a9e0f1406b9075020202840a280db047e05241a985dd0f0e3c940c38313163d052626082f51fb614f47fc8b1e828b055c4f3402d8422014c12d802d1731045e04789d8808f39347668e691bb6075c02381a90db9036e30684bb1892174c2ed80da821f17ac54440099bc63c7c7748e151e1a03b415c800881bf3c9420740db8f5e1e02007c00f042202845cc40cd982a1142062c5eb18ed0286029823f0a4a11c200cce351c7a370c70e8de91c86006471d408b808606bc383400980860022016c2110eba08fa007c0df001e38f40b48eda801f014c108823f220a0e0c1bb8211022e09742a180c501160f1c1f1800f01be043c21b80cd012e025406d9075005a37a471d8e2d1c5638746e183a901f2010c14481ad01421b82016c053005a3e7c108825d110e055c17f847d0aa503361bb81171f3e084412e854f018a022c1f180df021e014c443806d0f9a))) (q (q (ReplayFast.packedGroup 6 0xfb403844e18bd613823bbc4d90eed12d661384b4915b22bc05e88ac89872b4c2618ae08eab43043aa8bac968b116c5a2491194ba295c5bc891114c532fe65f8acc843b257c4ae895312b2147c10e4cbf959e2b442e08a588e5f257c4ae895312c225544ac895707f2131c3974c9792aa1dec4a94bcf8c4e325a481c3310e19226e44d89031dde234a5c3cac315e601cc568421d8ade0fe422d821c96e3298c52b8a9314c12b5e5b88ace8b832f3c2e08eee832f2b3c5788ac115f2065c56e4a9992c2257c4ae8a9312a5111628e8cc3088924461fc872e8bf313f403c45f78bf2184c3b385f708d20bdc35e851b157d17de56685f7159117e65658ad712222aea2fbc46f1e9517d62fb8a870bea2a622fbc5f70bf22e1a1aac35507d1327e22f897f098625ea15fc2bf14f116b62a985ac968f0fe45a34c759fa6136a5d0cfdd03d612725c8d0f9168d0d4e1a98c748de7117437945ab899e16aa3becd2b0afe330c3be435786ae3d0c70d4b6d972232fc5b64b9196ee327c5ba480d901a0a7a58ac45d16292cce27e8b908e7f101c1f44287850e3a52385cd7d174213f45c6456595361852295c629000a1c2c599424187221cfa0d1c1cf03a2068c7dd824087fb3c342b28eb887b71a0c36583d487b30ff4295803687ab333c1ed83d907aa36ca1edcda307b63bca669cba7067d333e77a8f1507ae36da58acb3b08b62c524b3c9ab000a3fbc7d18d1690c3259c4304cb99db63b3420c8dda983336dc593cb271d5d1cfe0ed873e851b0a3460c8d7f04d23a0a146ce99051a39f2174cb231d8a38bc1748ea082230cd40884cb382220cf2599c43102b515962b28f1e964f09a47614b23964e2c8a4b3c967166532c675d85651e1d325678f8ec30b3e3c521e8cd9b1db60f447694b3d92ea0fe44c34b3396662cf25e2c45716c116167a48585178932460d9842090c3218459c4b1d86820cf43fe832e86df0dbc5fb4a21899e134c58e44a98b8218521d6c07114410d2e035834b09520eb2396c4d31fae1cb4794485190d6214437d8c7d826604ec30e4a5f94b2297c0398a5698ef138c1c18c51892e175c2284c4d8b6e121a622c4cf0a2d0ea61d4820c855b116c5fb887318c6169422382ad03aa3f92488c4c705ed07fe0ff8910827f1474697813f178d30c628f857f0f51309e67384b6982f00ec36e4ad9957a2b6457289fd0c7d305626784cb146130361b0849a97ab06c44394bb986c204940a246b7878e1ada5bfc13d026a1872155c2ab0b412dc657882f715812a4e2b78bf6827f08941b0813e8d530e8c2e74073899e01ca2e7c4cb0d51171e2e385ce8ad317bc2b447d1878e1f42516c52d145921760f58fdc89271814380437b8a4e0dea027d053004230e4314804f00a22cfa246c48d092503c60788c2688770ab421d40078552001a10dc267043515ae7cb885c827f04fc2b58fbc87332a4c505405f80be0e62186d0d70e461db20c5c7431abe0c342e683e30abd05662b885c28223062c088815896d3249445c4941899e2502455c3191155067618c819d114523ae18c88ea96872dfc2414b318bd617b45414a979d222a5612d860882230634088818a951313543bb4a8588f612fa50ac5ed0bd22a524fecae509fa2b624fac15118a5279e2f68cb2922b17a448a49e1862e281a4ecc9c3063623b24e6c4cf16e1224e18c83171125271e2678a329247248c44983171129248e18c831b124502e602c80b893370c6c4e54985957a2b6431f8ae492ef26c418b89e892df133c53f41ed83da12da43bc877140d249618d899e8c1318245ea49158bd617b4542491382a2384a3e5c7cb053d23e680c80c691ef209c50448e181fa0a8240fc81f14191dd62928d508d231a443ba48a7938e207c18d88c891030c6c18b88b88b5b12542d64877862e2702437c33b067a07f424a448b8bc214e4245485793ea127a1bdc37b1eb503fe07f80ba860b181c187830489d7016402e81ca869b1494275834d1aa521165f5877f86fa1dfa413c3171385207e18b89c6902f185c3b390c10d82334c172480793c2293a402c38309351ff606a82d488bf133c22f400f801e125a3bfc525071e1dfa3fbc61d1eb51fce1c18d5e8fe312ec1f647ef82ea0fca2d5c4cb159106267e08188817302e483285aa8fbf27d42d347cd992a01641aa842a8917122c2ee47cb9a2e0a823d7c5d90f5d1f1e1c7861c8f5f172c3d747b9989a3424215450b89360dec28547af8f5e0c223d9cff907122a5c7ad85290d211ebe02a825c865b181c196849c8f370dd42a7478792760c5c49247818dc6251224cc5e30bba18a424c477f8bc6114c324400f801e0fb23b1c3611ead1d7e0bf81670611117e2658976871701640e1437989ea0e2c24c844106f21a421c5c4f508ea114c348838b08bd0c3627b85d7061a12623adc29f16b60a82367c6cf09311d2e2f384ff1eb901b6187806c85bb0ee4671414f85ba053a3a2c2591fc1092e28084cb049514ae23c852a8e7f1c6c55947338ba61bc238dc73315562abc28e85e70e351cce0388ab48e0f02dc27c81c6807b00f405b87068e4715c406e471b80de27f238acd1701fa0cfa201c4cb080501c60388cfa8e1b198c259470789ee126423b8b3e8dff1bfc38384150826374a383cec90832375237fcdd71daa105c76546ef8fae155a2a3c1d10082) (ReplayFast.packedGroup 6 0x18ec34984690b022dda349cb9f173630c45ca45ad97222d5a221c5ed0c261d9c86084430eda18ec2c090f9173630c46258b948b0317b4309876d0c762dcc6188c4b16dd110e5cf90f916ed0fde57590f915a10c6e294861d01621ae2149c603175906ce05f861105f21cf40cdcc4b00ee066c16c8317104e26fc68589ba833712f403bc5ed017e1784505819b0b0213dc7a686150eda195c03b8a2b145e17042b88a291996408c50940778bda066c05f858109ee17840d98f4d0c2a1db432b8a0b034a01dc2e082932046110a03bc5ed0c2a1dbc326876d0c7618843b386730506294c2d685252046125c6848a1d06c2350422b83df0e5a108428280770db906ce2c0819b0bda02fc0d987f31a1235d41fb878c8367066c2c08a0b0366268c5158e010b8235d44368a28836717b40cd85810636282c40f85c103660e0c6d88e05135106ce309876d0cae38145d6860303651606505819b0bda160435486130eda1dbc32b864d0d5a312c3498a0c8d5b28ac2e08c4b14511aa662584cf146a170451946938b822eb46318a450c0a13f451f45818bda066c30a876d0c76195c4ff8a0b189616042d6ca531862293a2c0c5c10887365c528431b94160c6c30a876d103e275c32b8d968637268c5158855145d066e05f861103360be627b880511f1066e39e8611017e2f2c62587c9033a0be450f8bab093612ec6df8969033616b217ccc4b0bda184c3b6863b1416282428f8d150f5106765058c6b0eda275c504863b186105fe2e8853a817f0be40ce80bf11560be40bf819d836a2eac38c849a82ff05fc18d819c82ff0c6c17c8bcb068605fa18dc31b05f22eac24d8719036a2da21a5c6950ef10c6e17c831b0a762eac24d8dbf0b961c640da86ef09390c6e17c84cf0bda184c18c876d0c76312c5d5849b0e3206d418b88b31126209c61888b485f323c418d80bf05f20d2c4f742f988860c6c18c8a0b13da133c30c876d0cae1d9c3a3858105f2312c4fb44438636237446884cf08b618643b68657053a312c46d431b8bda110c18d8319017e18543b6863b120a312c44d431b888617b430a83190eda18ec18d889911fe3bbc62588fc8637110c2f6861506320b643b286c905e21dbc326876d0cae1a4c3c4831a8d27110c2f6861506320b643b286c905e21dbc326876d0cae18ec3548eef18961a4a354c7a706351a4e41c831a8b031dbc32687672182133c5ea8ca68887282c49d85c1189628220d9ca1b145206cc4d4434b8632234a18dc4cf05590b4e18c88cc856b110c1a5428d8b82348451441ab863222720bfc8b7133902fe40280be81e3138c06640db863a2eea05fc0bf01b603c40d58c4b036a0b3c0bf84c1051a0cfc18e85810bda18543b286c91af2092426983fe851b24740de8c5082ff02fc0d58671043206d43e280db059e304462580f105060a3426c817f067e0b4c15a8a6b14ee29d43548a72856b0c6446788d5056a235a169c31d0c321d943648c4b1af20924169831911f90b4e30c87650d920c746bc824918960ffc18d8361132506ae07882d30356160626986ac83570b4c07881ab09a61a4a0d5c5ed05a602fc07880db09a60c6447d845b03550b4e16986190eda188405f849b071e203410c836101e2036c3c585810d251e2e18c89008b0311741ef8c4704d609a473d42d3817e126c1b080f101b60a0c18d831911f6116c169431b8c321dbc326876d0c421d9c339872d08ae35041ef842103aa01dc18c86dc836706cc15d845913c503c606d80bf01e227b44f584d308ae0c6c0da8671059e1f1410c89f3051a02f426c89f086370b4c4fc40f181b602fc2f686150ece1d1c0788ce30636312c3388cd904e6286450583f918e50c6e68482939aea06ae14989e281e3036c05f80f1189606d433882cf0f8a08641468c1109b205e40bf8c130e8221740d58a131452289c3548a24835706ac45d88c311820ad622b80bc835706ac0d88baf1bd903c62f686150ede19343b6865701e2232445e87930f220ab2078c0bf09360e3c406821906c217b430a876f0c9a1db431080db063628ac3f58a131aea3e2c15a851707be07542218077188e03c41358e7a8637126c1b085ed0c2a1dbc32687670ce60c6c50e8d75192221ca18dc49b06c218543b386730e5a115c64842d3988e0a4e15d81b3854a0a7c3e282190ef1036e44b8319017e0a0c2f085810f621ed449e8895127224fc30c85ed08ae1dbc3268fd703e607d406d89470ce225143a580bd1296250c2398605179d036e30c876f0c9a115c6238d23004d02fe67081b3017e036c06f829311460b4c22b878f063222b4457867d0e9622d2149c78b017d06ce18b80bf81b602fc4918293134222844ce89a30e5a312c4d48261049206cc6e74293916e036c49186190eda42a405f82bb01be312c694826108ae0c6c4628249118609b405e8293118213646e640db99c2229c06f80db1147333c45440db914e248c4cf86190eca1b24625872d03e20c6419f88a311620c7406d48a7862e2da23c5c317114e18643b7864d0eda195c3c5478d89a626823c5c3190f161e3415688a8914b22945b448ab915622fa694cccf117934262698a1c99c7134c5094ce189a6037a66cc4d3143528662698a18999f0c6c18c89a2942f134c50b4cc388ae2402613c281101926d62e089b49337266c47a4b7983b6)) (q (ReplayFast.packedGroup 6 0xd7410688eb063223c43ce889711c608bc29b853306c204943cc82ad09961ddc473435d831a0b3c02690d70eca3cac18c83a911d10aae1558357845e0bde5e38ac08557435c3b28f2b0eda195c2f3897312e21f043df883d1bfe3e042b882aa85b71cd416d420d91d6083418c88e2841b435c3b387350632239444b8c5d06da08320f0c5ed14fd01360268a10823f3e8419f404d85ee063414190d70ece1db439a87470cae0d5c20d8a0b17ea2f1c02681e108fe047c5158f810ae213fc66583ef1f4d047e86b87670e6a2fd41b087470a3a1db432b8fab023e357c50e41e1a1ae1d9c39a8bc70eca3cac3b686570e8e179c1ae893f0fd228ac11484631f0231042b8883d1bfe078481385a08837063417b8357071f0b3c676831d0b523cb21abd0d70eca3cac3b686570ece1d1c39a85e70506282c5e3841b06ae24fc3f48a2b04523e046208dff08c60e3a1abc73514162fd428e83568837435c202c2470ed90ea62d48768871f14141608b9c86bb365c1ae4247859e091a1aec07314690d5e3a388f1023f15c408f42478b52091a1a5c2cf00ed0be66cb8af085ef004c50341b5859e19c40da8219069506360c689d684070db47ec82f6831b0d0c10182f906ae0c5c4dc88a5062e435c3b7864d0eda18843b386730e6a0d74193818d124d0d76452831721ae1d9c39a822f0a6e0da40c689b686af0be410190d70ece1cd41a1835706ba0d6c49f435d914a435c3b7864d0eda18843b386730e6a0d74193818d12790d7686b87670e6a0d6e5e48a0a86af435c3b7864d0eda18843b386730e6a268c19389a1114a0636271818c864f2fc41934349934601cc4d243438026270400989e084071e1c10189d686370c5c5084203802621dc2f38203062e349450542039372004c18d887721ae1d9c339820311490c9e2698d4108ae0da47d584ff0a02106c20283dc840713dc7b9813905e2080404e8729038a04640c284e304061c6a18dc01305f226bc18d8f5900e63e3a18dc9cf00e6274a17cc01310ee0be418b89ff062e179c3bd8a0085f3179c4dd877b13710b6e1b683a8841b16dc10642c78c2a0c5c64242b386da14da148c291008f011c2678941062e24a2148c5371312271c4e690d70ece0c5c299848113a1011e116822f008d09566508cbd04ce2f620ddc85306b506ce681862c82ff06ec30a4161892a16ba0a7cb17098e3a5a066cb4b1eae2d4202bc057184d02fe23984d90199004e625801280ef0c3c3224013817e01dc3f980128227175c5bf86ea80ef01dc009806d022605fc18e814f057606cc24d83610b561c7430987670eda1d9486086571e561c740b090f91eae2d0c5c0883d16f906ce1878438829f1aa40a7417f80ee30d4009416196da168c568414f822601dc00980bf029e16ac2c0414f84020c3c26e82f9010e0b541a041138026080403b806d061e02fc1e382e70bc214ec39e8bab09362f2c089825d0b5a0a442e885d90b96149c4b48387064e053c0ab8fb709763d0c1ab816102ba21942cd8f0310fe3c7c7578f0d06920952009cc4b017e05fc03b830f0e12138c7c983830bc231dc24b813b026617642e5852900260d5c0ae83ea82ff13ec0bf40138bae174400941138a762f2c12e8978817f01dc05f806d056502fe05f84c100ee18440d982b302260b3424d879506860e3c1be8c5b012a153c018831a822702fc26082b30c22031c03b818d0c2228847ff8b210402044a159c1b305b60aca0d9c0bf098201dc0d9835d09ee0b1c09c82010ad607120c6c30f02720804178872903190d7635482b399c202fa0d9c2b3017f01dc05f806d06b902fe1ae80bf00ee06cc34982cd09361e541878139040230ec7dd818286370c6c29d413d89ee008409e8b3e85e313dc69641b38c220d7406380bf05761a4c24d83611b221ae404e81b3160a2b545778ac70c462ad20d9cf7d0ece19cc86082f11f3206ca349c61106ba031c05f82bb103e275c7cc84bd897a282a258cfc11ac90d7605f88a505b70b3424d871918b5088e0c6818302ae13a205fcc4b017d066e16d8222817f02fc0cd835c817f1aa405f8077096216bc349417f8bc205fa2c0c06d0e3a184c0ddc76d0cae06ec40f435d817e18442c0835c8d530a7c74882808d2723c44cd89d902e211746e845ad8f5e14ea2c0c077017e10e65e58feb0bb214ea0c3c157030d0d0e2608b1f05f308041878438817f0c3c03bc0bf0bc2184403b834309ee0be47a68a6314ca295c534844398be365a1a1c07706862994625891114c1107e5b88a6486871cf403b89768367107c5604077836601dc2f683430c2a1db432b859d18962a621a1c96117960d0a20fc59d166e1082178ca210b5a107c2108b3707f22cb20ddc1bb062e209c4e28a93137106ee50589ff152628220d9c0770f0d05fe0bf862c80ef02fc03b819b82fe0d6206dc45d0e9501de0d98077099e036a03bc49b036601dc06dcc4b197d01de625807706c202fc14880db034a17b4309876d0c761d9c860848921f2066c5a98eef16a9066e2f682d90c261d9436482f10ede19343b6865705c63a3404982ac81b702fc0cd85e100ee17b430987650d921d9c86081b305b2110c7a683f706c2125c2eb85d90b9614a429286b90f9206ec0e0831b0246036c38644438bda184c3b382d908860d8424b85190a4a1af42f686130eda) (ReplayFast.packedGroup 6 0x13a41e381d306c214dc6418c4318422f64024856083a70f1c20f40b3868213e40d281c5094e1ce47408125003a0514249839e803b0d040ba80b3003906ce02381cd0c4e037410184f90365073606e8203008e067627c815f8fb21272023c0dd0402011a053c48d07a5011e06e8203008e02dc27c81c70c6a3e94053414588be16d460a40a781ba080c02380b7050610440d28091098216ac0a28e691bb63b1c0e980e90cde029a0a2c4f90c6a057c79c87d90971030e40583ab04261c4a048c0b70c6a0a0c0d280911dbe39a47638ddb02ee074c36e803b1b3502460ba81791ce63ba46f18db703a6305a023c0dd04060a4c7b18091097a207c023831d0186275a023c091103e12f43088145008e1d9c86b82c7113d011e39a8047178d051628e861918e20e5c2b889368123024418e85a70ada3cb44eb40b3868205e41c7409181ba080c27c87d9033a3f1c0e680e108220514059852f047a1674148855f04b600d475e91890c5a22446418d131a7e33546998d2701a203dc04882b1086a01ac35b429189f23d4c00288910c5a1aac1f08c831a7e14446a4419d828a1f5c19790ed0cfd05161488a9b0c261d9c39a8145033a1e1a0a2cbc714160c5c0a2419d8a5e183c117819c803b30f45e98c9d003a31ea0d9c33103650a4654d8a8d052102ce09b80b28527080406e420381ba0bb4298804d044a080c666852f14be17b479a8a8f0a3a0db45674203809a08944958ac105da106c30c8767009a089439a89890eda195c860820308720a4c56642ed809a089406e849509820e64176832701ba3cd47b9810e864f16c430a87670a662ee480442ed87321254666804d044a0bb428e83ef064d0bb664582ec873301341128c850731125602682250c321d9c39a8bc70a6e1254560836101ba14bc1b48d5f0e35125602682250a5e18643b38c710b621cd45e38ad6891b00d46544487978e282a21cc52f170d10763b7864d0eda195c3b38673083a0ab220fcc831a3a2f642a38c42864f0c9c5af441b8e7a10162978365847a01321a4cdcf0a92377208ac11505bd0d0e18c87fa8413083450840dda1c203741a183190bda1474104889681bb22948708349068617b430a8a110eda091c47880dd0ada15bc5fd8a0886af0c6446f4349a1c2229486b876d0e4623c486b90e1080a22921a1c2d313d10c16280890a85db3cd463885ed12dd015e02b86b885d70db424342b786d22c62155c6950e320faa146c5e90bda236a0cdc52d033509062f18d66805711d4015418b89c6062a10ec1350919075e1948304822f075c08b41b58be21f6a039c7e1056d013602681b500da0a34039833506623b840cbce690a1e3b6a039c28d009a065c15581b50fca01cc2c982ea80e701cc13082410cb208744b04241851a01340cb8013036a18e415586110fca01cc65186010656113413081a506ae090448a86150eda2e1c32b841f06861cba120c2ed201a0902176c169030212da0cbc04d17f601343138013036a0a34176833506b20cc415d80730d4a065a0e5c1cb038d065e48a8e690c2a1db45c38657174a1cbc287819685db01345fd804d051a004c0da807305560cac130834906ae196477282ed12c10d5e27b833305e204e461d80b11fa615ac7cb803309c60e543754349802601340da807304c2069424f85e50c0a18543b68657083e2e1c3978659068718543b7864d0eda195c009877902d206046a3834305b216ac2fb89fd1e350d0e50585c11072271c1568a2883973e940e542eb9946155a146c04d1866013400981b500e633b4146856d0576189c33183590bca0baa176c95f0ade2572146c4db0099065e30a87670eda433c32b841f051a0b642d581970bee2612146ca0b051a2832175ca79170d0aae009804d036a189c1ac82ed10ed01ce02681b500da01340da8073059e1dc46518ced065603162a9873680e701340da82eb0ada16341a18073122a25dc3c38615018a1db45058a090c7633c2039c58d1ee601cc3c389e705550bb61768073862e26e403989ba85db282c1a489771f0a1e1a175c04d17fa01341a182eb018a1e1a175c7870d4a2454155ca0b1a4a267a0dac04d17e606d2118c65715e62fdc55e41b5855606d41698357036a08bc2f6841a836b27a40da8357141614742f686151a5e3cd43b3876d0eca23c41188229219e27fc32b86c917ee34841b285750ae60b041328439063a0bb417585bb0cb63cbc5024439809a22940da86150eda195c4ff88f117ee34842b682bb09660a7c15286030d2a32b220dc6150ece1cd41aecbc721c10d5e00982f991d6281a0dac04d17e606d4155c18d127506d60da88a4831b0c6444b41459a3e277a062c22f1a3e209a026c04d00260514155818d15ee25941178b05018a3dcc571418d828a0be40c6432780e62dd217ccac700e62b52155c145009a083618c88f4831b05140098af6828b01340c682830026435c3b38735041a0d7417c83270556435c3b686570ece1cd41f7845b1b2e257c11785370a660d84092814509821d2c5744327a1ae1d9c39a8961064e0fbc1ab42f995e62af486b876d0cae0be2193cac321ae1dbc326876d0c421d9c3398735064e2584558822f1eca14da1f7d0d70ece179c16d8c9719562b3a1c7cbd319d209ac64e435d841a0e3c0c6420da1ae1dbc326876d0cae1d9c39a804d0026)))) (q (q (q (ReplayFast.packedGroup 6 0x14ea0d4ce4d035239a2180c4b30ea10abe2f0867a845724dc4c689dd0456293214bc4f9085909ce53e845b154107665f9801c82af34bc505414d8bd6107c1fa8f60822f15c46b040ed8bd212a42a6409b97d6312c23380610d9502661f08466810f055c04380990c1a1a2c184409981363b5c04a8ddb10d23b6c20a881c810f021c01884a1078e0844076854307722a5417383c1022e025c04c80950136376c6cd8eb71dae3b4c72680e70aba10f437290471e8a053471883011d8e05560ec8934822f17840768525010e084454a803105963f3c1dc87f081db2e64043c0870062312c0768b89076a4032076c53b0bae34640438c4b17561f2433e40b38c92300a043c6f9002605540ff81550df2004c0188e91093614ec1b085190b96149457e825d18b60274043829f016603b42b686a5174503b643f8c0912061652059c995133225d459e856f0736159a043c09d04e60a5c3bc8995133225d46b6874d0c82116c21040318062126c29d83e3070e0f9c624808702a21872043c03109360f9c29d83e318921be400981550132025415187dd02d21a12018c053010e00c43b88bbc81173a8c76d8ed71bb63adc7268e31086a03b415781168063022c0438031005a1824029861d0d1e3d6c1f183e717560d241e7867d01660cbc25b816306790f3e0b484b686930c3c255408b8b4e021e016860909ba11c41f180870af61f245f28157079d021e2388377070200c4016860902aa054c2af83c709ba021c1f1808b02ff05fc47b408b92d22bf401684a1081a19541a4808b02c612da1a4c15d096d022e2a4808b069210545b0856f16b9157e23883770062021c1c0815312d20f8c26e856103da12dc0ae81630abd158601686090dd216522afcfb7114911c601686090abe00b401784710af617647c387c88abf014c01887f682ff17a40bf408b9ade15247838e17011637922a4ceab1e32152477f403180620f8c4fa44179d6a3be46f28f130492105c53d403189ba054423d84b90062172c23840a382863d1c077401784fe19b433080ed09021ad400b80a28aa7042c633454b8a96039c37341cd982a0732053cbb5014d028e20c80a28a9f43fc37b45478cba152a295cc23184218b2216c0b7085914462ca8ee4816302c415244c5898a3092259c5d11eb60e04259850b8f8a032a259c0cb0faa3fba0d1c1a304c50e5e1cb809b17b50e5e1008396822713dc08988f8894f14d43218c4c892f21f47bc449399b63442229c5010d46170a091c5d70bb2048a153c5e9054e1fd20d4c1a91bb5101620a8dda871b08f46508303860618da19cc4eb04750c0e18186331a8a26b2193c7fd129d0c0e4c5863313b5099601280cb042b189c3e2808901ae3e8429541e78bc20c9a0cdc5250bfa3e7c6a940d18c1614941bd87751eb60e346a9830301a1062e65b840c82a708e411b803682371cf4452410f842a046a07ec24914a9030e07e8d1680b7104c19c83470e0900f6154826518d9005600e860b002900ae030805b0d71005600e802b02721014297803d098218643b387351002043c061801506c2066a00ac4f7081e00542ed8f9704b21d7c0e240c3805604e427b80e103ce056c0028358807b030c400803d021e024451682590b1e062c071855102a5066e29b8035844a0132015cf6308a61d3c27b852f179a007401a802b0de2032c0c08d04806b00d412c819b23123d4c2c7856288a713dc2f1852f0ba6176c6a18bcd003a114c12c8493092b393c35d44939a8613dc5e6845303372f6c7e3823d0335117e5cb8a910492261a1e9c3d319f22e1221cc7df07d9107e2658cfc88373dcc61f871880f701ec10b43ef89ce2c921e9ccf916650f06032806b1b290e862ca886116463b8a1cfc09917fe22321ccc63106e5044e1c181131eb50e5e1bd8a4b072d0c1627f8304872f3a4401b82390a1502d60118239016a1ae21c7c529046e125a1b5c5d71026114a1aac8e10f950ca627f8f771ee10c9e3138f3685df178466d83810df22f841bd83250bae17442e5861d18d21f32081c76118fa040a176c60b17d6312c1a6806106050b1e4288012856f140414942b187823ea47ad42938a26260c66442918f8e044a12dcf311f2d08ce505822f046508b63c086e3045a269a119ca0b046624c210fc36b1445080e507831911e507fe50783171391074e22b8772839b290451b41b38a5e2c441b682b6834f2c545e28b3a82f3087c406415f834e43ea0a2c157180a0ca47c68fc9176640745f2413d9976282a098c3550851043e058813c818713dc09c81fe816703842cd40918f360bba015c02b0a9d01267b88a3a808f13e42bc81c702623f4a00ec0dd0406007441780dd0402011c00e8f7301b9011e023801d040603743788f39000a04e417884230741011e02380dd040613e400e8139038a079c0878f970ad6103c2608361106e12f2023c0dd0a62007606e8203008e007427c87d9176e3d3405b8195059a03040e380910092155c0af409189f23d342978635024a05140488d030662030a00ec0dd04020072056c44d09b5007602380dd040613e4313862d036614bc11e81cd065602cc00e80490dde02b42bc81311f2101262498fbb073d007606e8203008e0734195852f047a06cc308834109f2189c31680b3034a16ac08c86190ece1cd4024834102f20072024cd490302) (ReplayFast.packedGroup 6 0x34142f0853d07e60e1c1cf80b3097604740c44007800e34340a44007800e14940618fe11da6003c020c02d1b363b6c0208ed70896124a020c0f3086e021c03583c70a86157437290471e8a010434585c705fa025c75b8ec702aa3932020c3831a0a14942f0860b11160d4c1738109023a0484718853f1c99001e04381490ada336c1db83b30aaa3a8c76d8139078e14bc1738edf07c20f947668d9b081201040798ed700b60d1c209861906e21db436d85990cae3f1433380070b450526292875d02723b7c1f08f5a828b35d47d8414386da08bc12d85b90b7614d439d82ea82770e3c140413396c62d3c48b8b48825f0fb40be83e881df25ac1b4821e802f005c575873d014503265458b8f17c6260200bcaef0146005c06481d915c903265028319014b20b431388e906b20e5c5658abb099e107430c401795de005c57640a3940a008e18b89be803f1db432b8bac802f383c5544009a11e1f146ed80890f2a01447668e031dc2002476980ef0d3a005c76f816b02fa077c734814901d207da00bc0a30a1a38c40b18e6880133b84044805100421e543e28017003e0694004401f9d9a380c76f84811bb6007c0b18e3102861a1c34080a50326393200fc0231dbd005e770817d032d00260478ee10112014470187951d9a03247448039004a007c3e28ddb002e0efc1de800909423a8c034820702663b7c0b5817d1c62077c734810b202a1b4434390690d021afc1b1812e82673b842a880238a1a39a200bc1a501121e5401187c502663b4c00b8eda81df411c81580ef1dbe05ac2a98e30802f023c3ca8ecd068a01ac04480511c06032474480390f8a376c20c827f079219b44a880170db23b7c1b8816b1c6208a40858582826710cc7668ddb0892113476b8edb19720d1c13f86690ca210041408bfe820b3ac4731850f1d5503fe303860304c103ee30b876d0cae2a6416990df0b8221d2045c0fb0c0e180c2fd82611d463b8406c801d067a0cec0f88139011603fc0b38ede8117136c30186070f9207f42c5844b17621eb414a829b1fba3b7c0b387a3011503fe3d18a8b08062a0a07dc6070c060cec26d833d020a1f2416a859110dd036657e845f09fa2a1c5f1897e8187326c00940bf83e6141428a408f817e030c04785ed0ffd023e05f808f0c29030e5f980bf011e435c426409382721862047c767219e030c0478093109a13c441840c38fc6433c04780930a6220842798830818309a44a840bf908e20c431284e509ce0c547b780bf0e3e19e44108829103213f42628bdf107102fe047809309e63c8c43140bb81760c5c86b87670e6a0d6c49d40bb8636007418b8c050ada282c28e80bb0c3231c43b387471ea102ee260813901530c3c0a240a79ee6181431380570e1211cc2f186f1179e02a415182a1042e02fc09d8133014e0b7c05d82af0f9102fe1e285e30c0a189c26c877700c212bc29c8241021e03040c240a989b2189c37880a9059a03fc20d87768153189c3788695012a1364302870908e6178c1aa87cb053e02a410b875b0176054409981848177178c01b82df0c3a341a02bc0d909aa1b7c38484730bc63dcc1c283750da62a2409983d9049e1f9407d80bf071e015c63280a71a2e030c1554057854a015c05d81bd0557181408f40fb87620d7c24682a501f60aaa127c37707720ed41d88473070a1b7c7b9880909aa0dd454483d902661c241278625059e165c1f58415082e1bfc3d083190fd9105e026801d02a60be220ac70915fa1a945d1841712c50fae26a83750fde2a221bbc4d506ea0ddc54443d9880e0dde1f5815d18a50dd67b984d50dbe0dd4026862504050dd606c838308e60e142f186d50bfe3dcc3848383065f080c0f6c01d05f1036626a86df0e1211cc31385c90ba2175431480d909321b4c36783751356001483d8fa31ee61a4419780bb101a0a94425821903d90cbe4d580050c4e259c108832f03db31641f181ec847f34c411f41799dee3c5c1eb8db880af015c011817886bf149c1af40fb815603ec27d84d507d507ae1c383770a8217841dc852503d60f621f7c1fb067d06fe0df834087b708445ad43d18a020f42172cbe70b6e0baa12dc22f06da0b9436186c50c3e129a058c47908f6054c0588036842b0a14027c04f042904e62d584cb09a62a9c09c87f307b504e612d801d09822e0c5988a3d0c2a0c5c18c876713aa243486784f70e8604e4100882f08ca2dec0e28d5d16990e6623b847502a60e6212dc4c1061e0fbc1ed84f704b61d0a1f7c13907b7132c64943d189fa2462177c86905dd03ae38180f901d6356a1d2c37b0919057e0af83a487331e0c00943398bfa186c15883d081332fac04c809a836f13e40e285790f8a06dc1f784df02310c1e2f68dac807700ec2a543018bd6107a0e9c36703a507ae296874483c721ac3d9419f922a17d2019d0a7218e39e42ea8fbb0b920c1c0bd819f00663af406b81e3000a3e741cc83ae83d330e43148ff506720a6c0f481eb21e208fc1808e0686fb131c62a4265878e0f6a0cdc2651ea9026e0cd8beb082a0df404d419b98960dec0cd442d98521442143c2870d5d096e100825b0389061e26e818688432ff406344158336312a1e7c4f506010f0e18a83c308150f0612482611d450e6e2bb8d5886931bec009430984323e7c14f402f805e007c42d42d185a2)) (q (ReplayFast.packedGroup 6 0x79c452401f914a01b402f8013064a2efc01685e1003e175c30e802f0076016410081c3174e0c9c7db401f80be004c01685e10c4e0d6403d83250c4e007a03dc20100be004c19286e100f604dc1c5407b80be004c3138359005a178411d8027042201ea041c10b016501ee01d83510c1205fa00fc07b003e2f72016c8a50c0a00b43038603034a25dc47b89970106280c2fc8a048107008c16c831708d217144e2404990e2205c024405f81be017c195819d01be017c0fd832b0dd20fbc07083650e8203e402680ab091a0bc44428c33067a165c04f8c75010502b631381bb0819017e076801d10ee037c100805e8117181419b808a80bf017c06f862710020cfc19e858b015a12742e685bf1e6e03e402680ab091a03145ac8884818b3e44041c1c302ea2de202fc0df040203b400e80df1002020c06b805f016e031408282890d4a28542b680d50c29041659881390c2e1d9c8678ad915e103e614d804c80bf037c076801d039613e427b80f903863fbc198804d091a017c20686ff157903e606f81cb09f23f4c055cc4f0099020e06f858b0aae02ac08380df008e020c632804c81db01b406fcbf303d90356118876c806f007443b40258c4a00dc0b38c1d1ede04644c8873d1be20c5420585cb0a760c947ad85c905a200941c986c7094a16bc039803b0c7a0264770403793221cf46f883150816172c29d83251eb61724168802507261b1c252803b183a3dbc01b82610b5e01743128183066a035206cc2cb0662066a06ac33905d2295204cc3d1060a243a01bc09907f500960128f951ff20dec7ea402b8a4e3a440a980370056126a068c319149102a60498564812b0d5c4fd40858c22067c30a87650d92021405e8adb12ae3db452d408594ba25647b68ae680ab280c27e8a04807b15dc28d82e7012603b466e839b1a3e3cb43b6803d0c76195c84c8c571aae10dc07c80948077303c0548bfd00aa03441b080d501be36fc5d586ef010a00b440180e30f0e00ec569810503fa07bc0b68ea301b23b82082cafd03fa1304317818f020a092400b870f150d00ee3c3803b010a16bc15d84c101aa0bbc5fe80a9033e184c009876d044a42a413688f7049225da042c03b1b7e03545fe80850d6500ee01680d5163e13a406f895101a2021402a802d0c4e36dc36b8edf164e0c947ca806100e60cdc1c98de30822079c0d0803b1856193a06fcc0f17fa03541e382b1010a00b4274868281ab1f5c5d5867c81a3126c5df80d101be035433e40df89362efc6df816081a32ff424d8f951eb6172c42b808503b605c424d8f95010a2ff421c40858b5e169c2c88803129207f4068802d10b2021405040d18c0a00c443c86270bc2126c7ad85d70b0d021627483e7010a3f8c24d40a9865a36fc0b08055177e02a429d405580aa2ff412e40a98bb2075a02ec3c50faa126a017c05d004d00b629888a4804f189c6a6401f9f2a0c9423e4003805a000c0a7802d003e00bc013800301261dbc1cb831705fe265c4de81e70c8e275a013c003005a024c3b7802715462adc55c8bf30c8e2b1a013c0930ece00bc001802d2182184401384210151009e04987672182037c3b7864d0eda195c0688aa51592009c2b68c0518c6140456a40d1834a04746ef80d0823b0694412808e81bf16cc2f58ac906162a9a068c815011d02a65688adf1bbe2ac2017c003005a024c3b390c10ede320467d8c9310e2191c5f98128800700bc4528525069202a411b80030c522112054c0930ece433c435882b107e20cc40e863f0a0e2fcc42740038a4a0d2411b802f044a007c30580930ece1b041b580a90c4e1754001809302721db4854818d04de090c04987650632239c474814111e900be27b8611005a034447c83970a4a0d2411b801f01261d9c36082250eda195c854802f06d602a4001811d0576037c1388960823b142c7f740a98a4a1784305877f0152177206fc0930eda195c15d81ad0b4900be40d881d005e210c22c843e81a300b417640a98bb60b5c5e8840e805b0c3c003401f803e408c0548525003e0d243058beb142e0d340168a4901963c6c77082f5091502a600f80930eda195c6028ba90ada28342d08d7508ba0f3c0f380de803f2fcc308801f19b613a458f8edf003e336c30884e9163e149430580930ede193429d80d1074a352c1cb8d53023a0bec016818503e2292428a401f81522ff450680a90c1627fc00f8092828f05646cb8a248153024c60a8767218202a45f583610a4a0b445058147049615b40c5875d145a1b2c1f0828107f9051e0498767218228c487c8a3a8153290c4d988671471024e0498709015104860f58bea8153186426086150bd2435c30880a916420b744e6411d8bc212c2047c08f0559042604782b481e7023c21d40c3811e051a059c08f18f1025e0479016812b023c54e406b811e09e202dc08f048901060478652801f023c7dc4007989614940038fe1005a3b4c007804107d9001e66d84071dae3b6c1e3852f000e0f841f28ecd1b360d1c20980f30b11001e003800f19b6101c76b8edb1a0a182c29285e10aaa30dc29e805b0d1e0254202885e80b72fac2a183e31b360f1c00785551d460b9c76d80f304363a241c18edf0a7a0ee46828c9f0e6207e475b807304ae376c7f98546801f001c305875d145a0ecc66d840717d60f841f185250ab6) (ReplayFast.packedGroup 6 0x284c586851f09fe11a400d8cc880ab00b431284c1005e150c4308ab10062015459584ff166e0a4a02acab10a3e0dbc4a84049801a2ac40188a71009229ac3258a6c801b00c402c8a6d09fe00b40b8805914da00c402a857f0a860094555851b04c217bc5f6877d07f200343638a6a80b300c402a857f005a05c44a8802515560b3c2224055805a150c4a88025155609845388b2b049208541ac8b1b08d2083c5054049956200c40b88397052e2aaa01dc543078100c655a802f97e600b44a8854304c20c5407e8ea2805b00b40178cfa805b2acc016801d01261d9c39a852f00e20eb459c83bb178d00be017802d1566007404987670e6a2abc5fa83610bce1d1c0b8813f01de31bc2e98358805f00b45598aaf0a3a179c037402d955e33ec559817115560e5c00b873d15622ad486b876d0cae06b46c9401f8a26007c376402b8dda3c845b3401f88aa1bca00bc05f002e00ac018801700be007c3e28e9100ba2792015c01700be007c01583cf002608dc01682810fa500b602f801f079e004c11b802d17e6408c1c187c906d6138c0788527005d00ae00b805f003e00ac112803b0f8a0174152403b80be089437c8012805700ec015801700ea2fcc02f801f0e7a18643b3876d0d8243048548657009233ac18c805900aa02945754059805a017c00f873d19262b7c0f38bad157101562018727032202f2024ca6514b629644a68a5d0bd6100c39380bd08de13f4270804904e2073c07a810d08aa0af404b403b803e1cf40158bf31ad6185c3b7864d0eda195c3b390cf218228340168bad007622e45018a01140a057c024403b80be06940f38a25144635a403c402f8bc2189c1cc83830bba0454228402b8982017c09c802b1896017c00f802b002602d45e1802d17e61cf42f0853b0bae14a45e7829f005e1c32015c01700be007c11b828100621f4a00bc02d17e6017c00f803b00560cc419a8055046e08e400b84c10272208c017c32b00b2162a00bc08500be178401d802b003e1cf402a862700e60cc40168bf30c321d9c860801711e2079c1fb80ad15860d8437f40178c4e00ac01d805500e60cd4198802f002e049469a8182802f017c01781e7005618643b686570ece430404282bb005a18bc5d68c4708ba005c6798ab6805f00ec01580550c4e01cc19a8331005a2e840d4802f005600ec1958bf3003e022c2f6828d0f2e0a242c5408b805600bc15d808d14f100be042805f003e406427d8411007600ac02a802d1742189c039833506620a0c308862f011613a41e38381005e005a045cdd91c96366473380e711121a22042c05f007600ac00f873d00aa189c039833506620aec0168bf320320f3c1ac80a7174204e430c876d0cae23c469088e30c7a1244659405580be00ac24d805f0026079c00f82cd2032301c62d402b80be007c80c802b00260a7c1528427027500ae015801f00be08dc3f2803b005a406439e8281054201542ab80af09f6029c39081392046186424f876d0ada195c478807b999633ea02ac01f00be00ec11b8281054200ac5f9808b068208e418487e5005a406439e80d70e021f2c60380a1079e109402a835f096a054c0b68a8480ab184431781390c321d9c3b790cf0c9a23c402a84e9078e005c6408c9321c204b427e8079112e21d42e082d280ab0fc41e58db71d5e0304761402b97e6017c00f808b068208e411b803b06121f94195831d005a406439e85e10c4e079c1ac828105423eb40e080e30e02028402a816d19ce043c1f885dd04ca00ac4a889130272306202ac1a5030a021425f84c10c32184431784e9078e005c3b686570ece433c54c805508de01ea042c4c10c321db432b8767219e06943f286110c5e119405884e9078e005c02ac13900aa021454c807b08061c9c27e80f7039e13840fb8545131d022e02f801f046e00ec80c8333011606fc4f2408b805a2e8401d8333003e017c11b8bf306121f9419590190c22022c14082a106aa109c2568425079e1c0404f812f09d23a7c1e589508143164c66b409f847208dc1af84b51e86059c0b981231eb5022e01d84c1003e017c11c82370fca0cac0168bf302720a0415084ad00b31c0425a403b893a00b602f85cb005a3d6a017c02f085500b6313805f003e1cf42e586030a7600b4039823717e61f2407f8605203218bc1b0803b078e0e041c184bb002e13ec09c81a5040234dc0c78fbb1a8e18643b3876d0ede430432b864d21f21c9c568808f168100ee02f86052032184404f805f0b9614ec01683c50c0a2fcc01d808b014100ee1988110805b017c00f85cb0c0614ec5f987c901fe181480c82830c2200b4150803b0f8a3d6c15884270272108c02c8639089e027c2ab8eb91d5e3b0c64a83fd1b6e0394105826904ed027e24784e880b333b438a403b8c5e0f1c00b8605007633b419f81f10806324a01dc62f078e005c016805f003e1cf43018bf30f92181431c81390c321db432b803b03ce3eb42ab8a9900b201ee56d8add14b6170456f40598602173c1fa839d089d01565058a0300aa18fc03c8a228077181409c86190ede19343b390cf0c5e0f1c00b803b140604b445c403b97e6017c00f873d005a18e430281390c0623c431783c7002e0a843e485e5203203ec3a984250aae113c1ce85cf18fd00be1fa8301192500b602f85cb1fda14ea00fc05f003e))) (q (q (ReplayFast.packedGroup 6 0x13d421783790882176c2eb85d30b9a096424a8428803700dc0118053078a040400d80888047008c0f1800d09a60112027c0190c59011600c8045009e032c0288c1b1e29014601a800d028a0c6422e8cc2809f003402784d907a9013e00b8045001a05e40688098808b006427b82f10a1618b201bc023002621440118013006e0e5c01a800d181a134c00b86190ece265c3b7864d0eda195c31090c1090616cc4eb881f08ba3e2c62285a10b4a0f746e885050afa03d40844043802e435c0f08614806f008c00988510046003402184d1006a126c1b08017006e18643b390c10ede193424488f1008a011e0d88cf4808b18643b6865700f615c410688ca8087003426980350086241c50640438046003401a801709360d8401b8043121228e2021c45d022d00de5058c8d002e231c30a87650d921db431087672182134418c891f11ba248444e82d91eae120c244845d009e11b4235812b07be089c13380c2806b008c3088017018e046a011c023006d009622b874b0029008e00680350046134c00b801d198e3df43b7864d0eca3cac18c88d9002a1e947bc80db03e20c743a0891a8047007401d8025009a007400b80230402123400684f71ee60bc427583d30f8a0e540bc4023804a0e44006802302f200f627f8014804b00641008635004a032c79b403b802e2bda01ac01d140d00be16783a9002900960ba805102de3e6c04440238f8a0034004816902ea05ec0c084d31bc6390470a8e73008606bc07481d10dba07dc141869b06ca41a4017401b802e047a00ac023002a1894260803d0036003401289911ede3d3c5b2831d08ae06d401d4025806a009400a8f6f12fa008c01e800d03a600ec00a40358046005401a803d001a3dbc54081d30077303c5774025804a005401a8f6f062a2f7c01d8ada804b008c01e800d06ce11fc20880150036377c3888201062a195c1a082bb004a0e44011803d001a115c76540258046005401a803d001a00945ef82611d4609243c28b948047008c55d8015003600d401e8c0f04020c547a781b7008e2c740dc8706804700f400a80250c4a006c01a8201062a307c5ef8261047a03241168023036e1b1c0bb82748047008c513403d9be2005201acc1d002b2bb400b8aef008a007400a803d15d62bb4022801d00b20d2c00d401580be00d45768045003a024c3b38735003601740268225178e2e6c5c98b55002a0b6c5b5405d80ba2bb4022801d01261d9c3a38735002e2bbc2f3801b027e2ba202fc05d006a2bb4022801d00360d2c523405d95da0164022403595da011400b8aef00360164574801d01261d9c39a8bc7052e00d202cc0bb137d013e2f386150eca3cac231876f0c9a1b243b686570ece1b0422e84d319d6332c4f18f8b0a2e15f4318850101060c1a022cae50146006c1cb8abb15da005c57790d70eda195c0228d9715d1011639e8aea807f0aec0ca400f81ea003a01cccdb001900c64d5873e805b1be466d838106f602e43dc401b91d20c6450240198032340c0ba818102d218ac2958d49188601f46a74019803200c42d74019806233bc01f8039003200b400d8bd91a7e00c40b287d10062178411e875b040a150c040865d1fe6094465e403f805a01bc5ec8269197900e601885e1007e08f4109910b05061bf4030803919ca2f045f7804519bd00e601c803f04261bf403085e1047a0a0c885802d17b209a465a8be9195e011620c83d70f7900e601f910b04261bf403080390bc208f4141802d006201140758bd90c5610c42f085e3009e32d468d82a904420f1c03f866520420b0a027cd1d04a6197c83486f7180101160188ce517822fbc66f854f04a500fe0188cef00372f640168cbd003200b412a8ca1007e150c3e786a71fe641a432e83a7078e1f0c69f804504a61eaa00cc02d00622f646778d3f197a0594154826912c2167c6aa801b078e013c6168d330032328437a866520420a3c16140198bc208f488582831802128c87f8018809f00c4677826902ca3354027820b0062033c677402d806217842ef8243005a25b45ec8cef1a7e013c02c8ca1053e09ac1818933125e24b42cf82a680b300c42f0821100b1013e2f08283047a013a016cbd900ba017c03785e1047a150c2ac856d1a7e349c0168ca1002e09ac01f822b04960bca02ec06f0bc215545ec8d3f1aaa01942cf896104d6340c65087d100c60f6c7f3805d1a3a300468980711885017e5ec805f1a4d01c620c81dd01e5017e0378543006234fc3e1800d07da018c1528ca1069e00fc02f8d3319a24592037c03119dd018e030888680bf09ac0314045994200c467785e10bbe0a94600830306ca1044022405d8062178410882fb043201663ad823c80ab25ec1b68974809f33541458ca080932c2c5838571160500c66818337190d00be20886be805b17842ef838c803734fc5ec800d0f860b141eb8d1c801b00b460e802d1816006c555800d14de00bc018800d07fe003459a802d165213fc58c862509820c547a78d01063a1b1c0d9849680632644016401b805e00b4012801b005a0c541d0402f801a006c556802d013601c200dcf6f0059003667d801b001a05c40178201183d00be189802c803700340168543005e2184188842d005900360178543001a1654430801b009e0eba00dc02d0d8e01240068ab100620d6402a8b13161e) (ReplayFast.packedGroup 6 0x195c5188ccb152a003200ec01d0e7a231c30a876f0c9a1db432b8a0b06324384580883b072e015a00ec139152e3ffa009c4bd002e275c0098007005e003c86b88550ae21db432b8d97199600e44dc4013802e275c40f802f000e1494000803517c2312c1e687311a22435c3b28f2b002a13fc6588768800f00040178017001e004c003801f003a2be457f880710aa270a00fc007002600bc1cb887a800f004c00b8001005e003c003873d072e23c400f90e0800f0074054876d0c76001c01689c4800f001c5808e091609001e054876d0c762a6c003804d14c9007601a86b10051004e00b8001005e003c009822504be007439e873101521d9479580270076012c18b8a110afe013e3b480148097298c5828249050d00ee4e280a90eda18ec016c9cb186226c2013caf915fe2b340168abe803b02a43b7864d0eda195c00e8055099e0c6401d8027106a012a01dca651082013a013c76d0cae009c01d8ac0809f02a43b7864d0eda195c31d804b009e2c0402bc08f1581013e013804d98622c22025cafb011e2afa00ec0a90eda195c5068a0b003a009c514403b8eda195c5fb841d0aee223a013c24d0b8209cc14e401f849a170404a4007807609344da4001802e001c104800f002e00bc17380930eda195c3b28f2b009a001c0008319003e024c3b28f2b0eda195c45288f121c212cc0ac824d0ae21e7c6498875024201ea00fc8e311e2365c8704001941a282c64082091102133c2f38463049a358c6c985711932365c6ff8a090a0a118403d82bd0002336c45e4007861e001a00ecbf71b2e3cea003c007027200bc26980870019001e0d28017009a024c3b686570c761d9c860802f001e00540038057132e009c4eb90f90096024c3b390c121f211a43b7864d0eca3cac867801d009e220c27f874b0826358c00f40578b2a00540d280930ede19341cb804f00b60aec02b8ac710e607c41a0405b81261db432b8d210b462b1c2bb8abe800f00bc003800d002e00540498767218200bc02d80db15aa275c34b8397158d016e0d2804d002e013e584804f15a1015e772857720ad01565688ad516da16845fb8b45049a2afa013d0c1132e12142db85b313ae207c47b839b049a15dc2d08a0b004e205a026c04d062e00bc00b811b0e7a184406386b1002a27144dd89cb0e4a26e2026c73d002e275c02680151402013e26780930eca3cac3b390cf21820b9c7b88c610ed21a346c6404d8e7a249201fc017041100ee2b782be80572d1c015403389a604e402b800c805f00bc00e82f8801707d4000d0d70eda42a400e8319063e1b34892866b00b601a40328001001608d4137402f803a21dc00e8af1003a00ec0178af31bfe00fc019403b803a00ea019c01d00b900be00b802f06960074167801500aa0cfc57b831d18c100be00e8876803334c400c400f803a256c49d818d0066013400784cf12a9003e00b800f12c218643b28f2b005e2592007c017127618643b6876f0cae19343db895312ca0c5c5fb8d2110e6318c28185050afa003a026c7f300660694308800d0036134c049876d0ede195c32687bb0f6e254c089808f12c100be017878680670e5c3c3402d8e4a0052014c02d0069007600e80930ece1cd4014804f009a174c1ac8032809b007404987670e6a00cc014804d044a14dc1b0805f0dd6121c092853280bf024c3b387350052013e026822506b900ce00e803301261d9c8608735009e0b941b68be7056616c41718156809f00a4026802901261d9c39a822505ed00ce0198029156d00ce049876d0cae00cc568801715aa365c567403380520134019805f059e01dc6404033844a00a4049876720120db439a82f6805300cc014801d01261db402f824721c100ce00e802900c6024c3b387350066013c66290e0809f00a400b8063003a024c3b3873500be14bc0d58bc7061a0d0a019c02900c6007404987670e6a25841178bc7194900a600e80930ece1cd402f84f9016e018431a81c9005208945e3804f00663cfa030c05f00c600740498767016e049429982250402018402c4063803a024c3b6805f1416091c505805f141a0c3400b8a1080bf017c05d801d01261d9c39a8717178d017e00e830f046614bc11e8e8880ab080406e8a0704020374475403186ce0032002c6270c52005402f80050756080403b833f068241ec856815b038a05d413d40058402066402f820100c202dc2e887c50a7618a400281c502ea0cf418e8df102ee30ec0ae81250b92189c2e980f919fe12e457a8ad30266327c0a181cc800b017c1008061016e17442e990a11f76018c3e28df1101e14ec002830f191e322402a8cf6800b189c856833d000a060401840639f7642842e486270ba6060c1b9830f062a03e406c8bd70e15018631486b91fea071a02fc6290402017c10086290c4e069403b833f20f63e7c0e580b70532056c030826303460b241428373064641dc8178069171609f2030c2010c520cfc3138077068205d485681c480bf0a6c0f481c680ab08940268af503ca08bc02a405d88862af2013c59f1981006600c802680b3006479b405380322cba01bc8f51a5623b2011c0230e662fe2011c6df002a399402980370045014e732820280473994011832e80a313bc54f8514808b00647a64037829a324a011c0230dbe0dfc27184f50261008e00c837f09c6)) (q (ReplayFast.packedGroup 5 0x7401e8025006e1d6201ec02f00860074007803d0002050c00b8297000500f6005800500860e5c01f8057007a00ca02bc041008e0ca400a403d8aee17bc01e8f5e807f116c00b4031805e005c01f8013000600b401880330a3e15bc01f801300da00441b780068063000c00b805700a2003c301803f0026002c02d86030c4e010400a87550061016e00080d30029015e0018017005a00fc009845b0c4e00941ac801500561daa018c031008e43e202ac531005901467b984d70059013e27f8df705260d845f58032809b0004117801e80930124229401b89fe13f400d400d88ba0032025c3a300190126264800c808f133400640438072004a020c121152d00fe60780388077005c0088749004900e639e802e8003000457a40378002012201ac0011af900ce0008afc805f00040ff402d8002080a015c001098500a600081a6804f00045d1402580022b8200fc001141d00760008b0a803700045c6401780022b12009c001160d00460008a66801f0004569400b80022122003c00112c5000e5818001800200bc00580070e12000a005c02f0002002c308800f1006044a007c015000e00bc000800b058e024c3b384f70ede19343b28f2b219e005c0078013185e006c11b83970066004420185cf08de02f418084fd03e20e7402881ad07ea1a7c09a80910522087200dc9d70ed204f418b8f3d0979004e00a80070002024c3b390cf002e003c0c790fb00231c2456d8adf15c6093456e400b807e0054008800701261dbc32687651e560b9c000800f114a0a0c384813918c21da43d28447017e0ae40054011800e024c3b28f2b0002005c3848099006e23ba003c02f0002006c00387c90205001e01780012046006a000c01f001e005c0178001000e004c00e801121ae1d9479580250ae2013a012c00f002e00bc00080070026007c00890d70ece433c860801d0e7a009454b8cdb17d604e41b080150b0a2d0c0154025801e005c0178001000e004c00f80110e7a00941cb88f0804b288400680251585004600e873d16120c640088a9719b62fac09c83610c321d9c33990c1019a116c7198014802318440068b2108ba383479482c1057a1db43b2876f0cae1b24326814b0a26145c0ea81f70d421a6400880410642019c1838810803f003c00b802f0002001c009801d0e7a283400f84cf0c321d9c3b687650ede430432b8f2b0c9a009c3fc89fb0bda00a40068f8b08ba332c706814b0a2e15d416081d500d601042de869903ee011c1be8cf30a1100a654b8beb0ec6290a013c5711996003454b8cdb028d007e01780130e7a283400b8001000e007462582371472010c2b8876d0496) (q (ReplayFast.packedGroup 4 0x540048039000e0144001801f2046000428e80370075002e01b8048801300e400280510012002c000830f003200840078465002a006c00880168043001427b802c80330014028801500363402007c0390012003c187800b000e00140288053002a006c11f80171d0e013422d8960801f003c00a40118006147401b84ec801f0c3c002805100363b62005c00900720014003902300520c3c76d4009800a1bc41878d04800f00140038ff9005e1cf40048005000e002c01385950046005400280510036000c2068f1107f2005a005c033000a0144158800b00523bfc02580248017078c0024009800e00140188d5109ea0e241e785d70b96006424d4007801200740218033000200140288007006a15a2002c005003d0026018804509f200b2002c02d000a189c02c8030800b001401e8125005e010c00e800f0056009401a82010c6a005c01f8c63056e1cac01990c11eae343c1b08beb00010016003803d024a010c017800f040218d400b803f000a0004026836d0cea1f9c15d809d19a60a940108c64800b010c017803d024a003c1008635007e005c0958127003a002c00382e1001200442f984a1000a010c0238041006615dc1248bf706de1d5c29085230cee030a023c043008e013c00a4009861e061c0048222807b001c021859d001e) (ReplayFast.packedGroup 0 0x1e1800500aa000400280510072004c012801d001a002a000c0050046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31192 : (runProg 6 (evenMask 217) (s31192,get4 s31192 0) p31192).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h48 h52 h64 h76 h84 h87 h90 h93 h96 h104 h109 h111 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s31192 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4316 u29 29) u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 (R u76 Z796 76) 96),(R (R (R Z5330 u29 29) u90 90) u93 93),(R u96 (R u76 Z796 76) 96),(R u96 (R u76 Z796 76) 96)⟩,⟨Z1894,(R (R Z6094 u52 52) u116 116),Z1894,Z1894⟩,⟨(R u121 Z3048 121),(R (R Z7132 u28 28) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z166 u12 12),Z4686,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5473 u109 109),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2151,(R Z6340 u111 111),Z2151,Z2151⟩,⟨Z3413,(R Z7512 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z365 71),Z5009,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1384,(R (R (R Z5581 u29 29) u93 93) u117 117),Z1384,Z1384⟩,⟨(R u48 Z2407 48),(R (R Z6560 u28 28) u111 111),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3677,(R Z7827 u111 111),Z3677,Z3677⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5166 u84 84) u109 109),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1750,(R Z5795 u109 109),Z1750,Z1750⟩,⟨Z2837,(R (R Z6804 u52 52) u116 116),Z2837,Z2837⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z4383 u29 29) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R Z5362 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z6162 u52 52) u116 116),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z3120 u128 128),(R Z7212 u111 111),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z268,(R Z4921 u90 90),Z268,Z268⟩,⟨(R (R Z1126 u94 94) u118 118),Z5507,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2189,(R (R Z6394 u52 52) u116 116),Z2189,Z2189⟩,⟨Z3473,(R (R Z7594 u28 28) u111 111),Z3473,Z3473⟩⟩,⟨⟨(R u65 Z431 65),(R Z5053 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1577 u29 29) u32 32),Z5671,(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨(R u57 Z2521 57),Z6632,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3738⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5196 u90 90),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1770,(R Z5837 u109 109),Z1770,Z1770⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6859,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4080⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4409 u29 29) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5388 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R Z6224 u111 111),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3261 u111 111) u128 128),(R (R Z7288 u52 52) u116 116),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨Z298,(R Z4943 u90 90),Z298,Z298⟩,⟨Z1201,(R (R (R Z5538 u29 29) u93 93) u117 117),Z1201,Z1201⟩,⟨Z2242,Z6448,Z2242,Z2242⟩,⟨Z3564,(R Z7727 u111 111),Z3564,Z3564⟩⟩,⟨⟨Z493,(R (R Z5078 u84 84) u90 90),Z493,Z493⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5708,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R (R Z6684 u52 52) u104 104) u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3787⟩,⟨⟨Z696,(R (R Z5229 u29 29) u93 93),Z696,Z696⟩,⟨Z1815,Z5986,Z1815,Z1815⟩,⟨(R u121 Z2950 121),Z6897,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4147 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4554,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5426 u29 29) u93 93),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u48 Z2050 48),(R Z6284 u111 111),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3353,(R Z7420 u111 111),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4967 u29 29) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u30 Z1294 30),(R (R Z5557 u29 29) u93 93),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2282,Z6508,Z2282,Z2282⟩,⟨Z3644,(R (R (R (R Z7766 u28 28) u52 52) u111 111) u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5112 u29 29) u84 84) u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1712,Z5750,Z1712,Z1712⟩,⟨(R Z2664 u116 116),(R Z6743 u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3837⟩,⟨⟨(R u7 Z725 7),Z5304,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1846,Z6036,Z1846,Z1846⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7031 u111 111),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R (R Z4258 u29 29) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4350,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R (R (R Z5335 u29 29) u90 90) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1920 u117 117),Z6108,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z3058 121),Z7154,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z190 u84 84),Z4706,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1079,Z5480,Z1079,Z1079⟩,⟨(R (R Z2162 u46 46) u58 58),Z6352,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3425,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z387,Z5020,Z387,Z387⟩,⟨Z1391,(R (R Z5585 u29 29) u93 93),Z1391,Z1391⟩,⟨Z2427,Z6572,Z2427,Z2427⟩,⟨Z3696,(R (R (R Z7835 u52 52) u104 104) u116 116),Z3696,Z3696⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5171 u84 84) u109 109),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1755,Z5810,Z1755,Z1755⟩,⟨Z2849,Z6814,Z2849,Z2849⟩,(R Z4051 u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4387 u29 29) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,(R Z5368 u90 90),Z868,Z868⟩,⟨(R (R Z1971 u104 104) u118 118),Z6176,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u126 Z3198 126),(R (R Z7225 u52 52) u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z285,Z4926,Z285,Z285⟩,⟨(R u7 Z1135 7),(R (R (R Z5524 u29 29) u93 93) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2200,Z6408,Z2200,Z2200⟩,⟨Z3501,(R (R Z7621 u52 52) u116 116),Z3501,Z3501⟩⟩,⟨⟨Z459,(R Z5063 u84 84),Z459,Z459⟩,⟨(R u96 Z1586 96),(R Z5682 u109 109),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u121 Z2542 121),(R (R Z6648 u52 52) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3758⟩,⟨⟨Z654,(R Z5203 u90 90),Z654,Z654⟩,⟨Z1788,(R Z5869 u117 117),Z1788,Z1788⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z6866 u111 111),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,Z4114⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4416 u29 29) u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z926,(R (R Z5396 u90 90) u109 109),Z926,Z926⟩,⟨(R u71 Z2016 71),Z6236,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3320,(R Z7329 u111 111),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z314 7),(R Z4949 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1207 u32 32),(R (R Z5542 u29 29) u93 93),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u48 Z2247 48),Z6464,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3572,(R Z7742 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z5086 u84 84) u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u1 Z1672 1),Z5715,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,(R (R Z6694 u52 52) u116 116),Z2632,Z2632⟩,Z3805⟩,⟨⟨(R Z703 u94 94),(R (R Z5233 u29 29) u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1819,Z6000,Z1819,Z1819⟩,⟨(R u121 Z2954 121),(R Z6936 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4570,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z976,(R (R Z5430 u29 29) u93 93),Z976,Z976⟩,⟨(R u57 Z2089 57),Z6300,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3372,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4971 u29 29) u93 93) u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1358,(R (R (R (R Z5562 u29 29) u93 93) u109 109) u117 117),Z1358,Z1358⟩,⟨(R Z2289 u112 112),Z6518,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3651,(R (R Z7792 u52 52) u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u76 Z580 76),(R Z5128 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1724,Z5759,Z1724,Z1724⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6761 u111 111),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3860⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5313 u29 29) u90 90) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6050,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u57 Z3020 57),(R (R Z7051 u52 52) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4269 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4365,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R (R (R Z5339 u29 29) u90 90) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,Z6120,Z1924,Z1924⟩,⟨Z3071,(R (R (R Z7165 u52 52) u104 104) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4730,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R Z5486 u109 109),Z1088,Z1088⟩,⟨Z2175,Z6366,Z2175,Z2175⟩,⟨Z3441,(R (R Z7562 u52 52) u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z415 65),(R Z5031 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1427 96),Z5658,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u48 Z2472 48),(R Z6592 u111 111),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3712,(R Z7841 u111 111),Z3712,Z3712⟩⟩,⟨⟨Z606,(R Z5186 u84 84),Z606,Z606⟩,⟨Z1759,(R Z5827 u109 109),Z1759,Z1759⟩,⟨Z2859,Z6835,Z2859,Z2859⟩,(R Z4057 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4391 u29 29) u93 93) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z880,(R Z5373 u90 90),Z880,Z880⟩,⟨(R (R Z1976 u104 104) u118 118),Z6192,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z3231,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3231,Z3231⟩⟩,⟨⟨Z290,Z4932,Z290,Z290⟩,⟨(R u7 Z1143 7),(R (R Z5529 u29 29) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2212,Z6424,Z2212,Z2212⟩,⟨Z3517,(R (R (R Z7630 u52 52) u111 111) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5069 u84 84) u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u96 Z1637 96),(R Z5698 u117 117),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6664 u111 111),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3763⟩,⟨⟨(R u30 Z664 30),(R (R Z5208 u29 29) u93 93),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1793,Z5960,Z1793,Z1793⟩,⟨(R u57 Z2939 57),(R (R Z6875 u104 104) u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4125 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4478,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z940,(R Z5411 u90 90),Z940,Z940⟩,⟨(R u48 Z2035 48),Z6252,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3324,(R (R Z7381 u52 52) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z318 71),Z4955,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1224,(R (R Z5548 u29 29) u93 93),Z1224,Z1224⟩,⟨Z2256,Z6480,Z2256,Z2256⟩,⟨Z3611,(R (R Z7751 u28 28) u111 111),Z3611,Z3611⟩⟩,⟨⟨(R u76 Z523 76),(R (R (R Z5103 u29 29) u84 84) u93 93),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u65 Z1694 65),Z5724,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2655,(R (R (R Z6704 u52 52) u111 111) u116 116),Z2655,Z2655⟩,Z3824⟩,⟨⟨(R u7 Z710 7),Z5272,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1825,(R Z6012 u104 104),Z1825,Z1825⟩,⟨(R u121 Z2958 121),(R Z6987 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4186 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4598,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5450 u117 117),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u57 Z2099 57),Z6316,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3380,(R Z7483 u111 111),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4976 u29 29) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1365 u28 28),(R (R (R Z5573 u29 29) u93 93) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6528 u52 52) u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3663,(R Z7808 u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5144 u84 84) u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1735,Z5782,Z1735,Z1735⟩,⟨Z2827,Z6780,Z2827,Z2827⟩,Z3864⟩,⟨⟨Z758,(R Z5318 u90 90),Z758,Z758⟩,⟨(R (R Z1869 u104 104) u116 116),Z6060,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u57 Z3030 57),(R Z7058 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4278 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4375 u29 29) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R (R Z5355 u90 90) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1937,Z6144,Z1937,Z1937⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7179,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4910 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,Z5501,Z1108,Z1108⟩,⟨Z2185,Z6380,Z2185,Z2185⟩,⟨Z3469,Z7584,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z424 65),(R Z5035 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5667,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2507,Z6604,Z2507,Z2507⟩,⟨Z3719,(R (R (R Z7848 u52 52) u104 104) u116 116),Z3719,Z3719⟩⟩,⟨⟨(R Z625 u29 29),(R Z5190 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1763,(R Z5831 u109 109),Z1763,Z1763⟩,⟨(R (R Z2875 u87 87) u117 117),(R Z6844 u28 28),(R (R Z2875 u87 87) u117 117),(R (R Z2875 u87 87) u117 117)⟩,(R (R Z4065 u29 29) u93 93)⟩⟩,⟨⟨⟨Z35,(R (R Z4403 u29 29) u93 93),Z35,Z35⟩,⟨Z909,(R Z5381 u90 90),Z909,Z909⟩,⟨(R u7 Z1986 7),Z6212,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3255,(R (R Z7276 u52 52) u116 116),Z3255,Z3255⟩⟩,⟨⟨Z294,(R (R (R Z4938 u29 29) u90 90) u93 93),Z294,Z294⟩,⟨(R u7 Z1149 7),(R (R Z5533 u29 29) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2238 u111 111),Z6434,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3546,(R (R Z7683 u52 52) u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5073 u84 84) u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5704 u117 117),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2596,(R Z6676 u104 104),Z2596,Z2596⟩,Z3780⟩,⟨⟨Z683,(R (R Z5224 u29 29) u93 93),Z683,Z683⟩,⟨Z1799,Z5974,Z1799,Z1799⟩,⟨(R u57 Z2946 57),(R (R (R Z6881 u52 52) u111 111) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4134 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4506,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z958,(R (R Z5421 u29 29) u93 93),Z958,Z958⟩,⟨Z2042,Z6268,Z2042,Z2042⟩,⟨Z3337,Z7400,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z324 71),Z4960,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1239 57),(R (R Z5553 u29 29) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2272 76),Z6492,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3635,(R (R (R Z7760 u28 28) u104 104) u111 111),Z3635,Z3635⟩⟩,⟨⟨Z545,(R (R (R (R Z5107 u29 29) u84 84) u93 93) u109 109),Z545,Z545⟩,⟨(R u65 Z1701 65),(R Z5731 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2660 u116 116),Z6724,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3829⟩,⟨⟨(R u7 Z719 7),(R Z5289 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1833,(R (R Z6022 u52 52) u116 116),Z1833,Z1833⟩,⟨(R u121 Z2962 121),(R Z6997 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4221 u109 109)⟩⟩,⟨⟨⟨Z160,Z4618,Z160,Z160⟩,⟨(R Z1047 u29 29),(R Z5460 u117 117),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u121 Z2123 121),(R Z6332 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3386,(R Z7491 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z344 7),Z4997,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1373,(R (R (R Z5577 u29 29) u93 93) u117 117),Z1373,Z1373⟩,⟨(R u126 Z2394 126),(R Z6544 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3670,(R (R Z7817 u52 52) u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u76 Z588 76),(R Z5151 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1743,Z5788,Z1743,Z1743⟩,⟨Z2831,(R Z6788 u104 104),Z2831,Z2831⟩,Z3880⟩,⟨⟨(R u76 Z785 76),(R Z5324 u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1879,Z6076,Z1879,Z1879⟩,⟨(R u57 Z3034 57),Z7078,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4309 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4322,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z798 96),(R (R (R Z5331 u29 29) u90 90) u93 93),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1895,(R (R Z6096 u52 52) u116 116),Z1895,Z1895⟩,⟨(R u121 Z3055 121),(R (R (R Z7135 u28 28) u52 52) u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z178 76),(R Z4696 u117 117),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1076,Z5475,Z1076,Z1076⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z6342 u52 52) u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3415,Z7518,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z366 71),Z5016,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1388,(R (R (R Z5582 u29 29) u93 93) u117 117),Z1388,Z1388⟩,⟨(R u48 Z2409 48),(R (R (R Z6562 u28 28) u52 52) u116 116),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3689,(R (R Z7828 u52 52) u116 116),Z3689,Z3689⟩⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1752,(R Z5803 u117 117),Z1752,Z1752⟩,⟨Z2839,(R Z6808 u28 28),Z2839,Z2839⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4384 u29 29) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,(R Z5363 u90 90),Z859,Z859⟩,⟨Z1957,(R (R Z6164 u52 52) u116 116),Z1957,Z1957⟩,⟨(R Z3121 u116 116),Z7220,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z269,Z4922,Z269,Z269⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5521 u29 29) u93 93),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2194,(R (R Z6396 u52 52) u116 116),Z2194,Z2194⟩,⟨Z3491,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3491,Z3491⟩⟩,⟨⟨Z436,(R (R Z5057 u84 84) u90 90),Z436,Z436⟩,⟨(R Z1578 u32 32),(R Z5672 u109 109),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u57 Z2522 57),(R Z6636 u104 104),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3739⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5197 u90 90),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1773,(R Z5864 u117 117),Z1773,Z1773⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z6861 u52 52) u116 116),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4086⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4412 u29 29) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,(R Z5389 u90 90),Z917,Z917⟩,⟨(R u7 Z1995 7),(R (R Z6226 u52 52) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3317,(R (R (R Z7290 u52 52) u111 111) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4944 u90 90) u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1203 u32 32),(R (R Z5539 u29 29) u93 93),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u48 Z2243 48),Z6452,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3568,(R (R Z7728 u52 52) u116 116),Z3568,Z3568⟩⟩,⟨⟨Z512,(R (R Z5079 u84 84) u90 90),Z512,Z512⟩,⟨Z1659,Z5712,Z1659,Z1659⟩,⟨Z2613,(R Z6688 u104 104),Z2613,Z2613⟩,Z3789⟩,⟨⟨(R Z699 u94 94),(R (R Z5230 u29 29) u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1816,Z5988,Z1816,Z1816⟩,⟨(R u121 Z2951 121),(R (R Z6915 u52 52) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨Z88,Z4555,Z88,Z88⟩,⟨(R Z969 u87 87),(R (R (R Z5427 u29 29) u93 93) u117 117),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2053,(R (R Z6288 u52 52) u116 116),Z2053,Z2053⟩,⟨Z3355,(R (R Z7421 u52 52) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4968 u29 29) u93 93),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u30 Z1305 30),(R (R Z5558 u29 29) u93 93),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u76 Z2283 76),Z6512,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3645,(R (R Z7767 u28 28) u111 111),Z3645,Z3645⟩⟩,⟨⟨(R u76 Z577 76),(R (R (R Z5113 u29 29) u84 84) u93 93),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1717,Z5752,Z1717,Z1717⟩,⟨Z2665,Z6744,Z2665,Z2665⟩,Z3854⟩,⟨⟨(R u71 Z733 71),Z5306,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1848,Z6040,Z1848,Z1848⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7032 u52 52) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R (R Z4259 u29 29) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4356 u117 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z823 1),(R (R (R (R Z5336 u29 29) u90 90) u93 93) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6112,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z3059 121),(R Z7155 u111 111),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z194,Z4707,Z194,Z194⟩,⟨(R u30 Z1081 30),(R Z5482 u109 109),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2164,Z6356,Z2164,Z2164⟩,⟨Z3427,(R Z7549 u111 111),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z389 1),(R Z5021 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1392,(R (R Z5586 u29 29) u93 93),Z1392,Z1392⟩,⟨(R u48 Z2459 48),Z6576,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3707,(R Z7837 u111 111),Z3707,Z3707⟩⟩,⟨⟨(R u76 Z597 76),(R Z5181 u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1756,Z5815,Z1756,Z1756⟩,⟨Z2850,(R Z6815 u111 111),Z2850,Z2850⟩,Z4053⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4388 u29 29) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z875,(R Z5370 u90 90),Z875,Z875⟩,⟨(R (R Z1973 u104 104) u118 118),Z6180,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u126 Z3205 126),(R (R Z7236 u52 52) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z287,Z4927,Z287,Z287⟩,⟨(R u7 Z1137 7),(R (R Z5526 u29 29) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2204,(R Z6412 u28 28),Z2204,Z2204⟩,⟨Z3503,(R (R (R Z7625 u52 52) u104 104) u116 116),Z3503,Z3503⟩⟩,⟨⟨Z460,(R (R Z5065 u84 84) u109 109),Z460,Z460⟩,⟨(R u96 Z1589 96),(R (R Z5683 u109 109) u117 117),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u121 Z2547 121),Z6652,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3759⟩,⟨⟨(R u30 Z655 30),(R (R Z5204 u90 90) u117 117),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1790,(R Z5871 u117 117),Z1790,Z1790⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R Z6867 u52 52) u116 116),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,Z4118⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4418 u29 29) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z928,(R Z5406 u90 90),Z928,Z928⟩,⟨(R u71 Z2019 71),Z6240,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3321,(R Z7358 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z315 7),(R Z4951 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1208 u32 32),(R (R (R Z5543 u29 29) u93 93) u109 109),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u48 Z2248 48),Z6468,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3575,(R (R Z7743 u28 28) u104 104),Z3575,Z3575⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z5087 u84 84) u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u1 Z1674 1),Z5716,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2634 u52 52),(R (R Z6696 u52 52) u116 116),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3806⟩,⟨⟨(R Z704 u94 94),(R (R Z5234 u29 29) u93 93),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1820,Z6002,Z1820,Z1820⟩,⟨(R u121 Z2955 121),Z6942,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4582,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,Z5443,Z982,Z982⟩,⟨(R u57 Z2091 57),Z6304,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3373,(R Z7471 u111 111),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4973 u29 29) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1362 u28 28),(R (R (R Z5563 u29 29) u93 93) u109 109),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2310,Z6520,Z2310,Z2310⟩,⟨Z3656,(R Z7798 u104 104),Z3656,Z3656⟩⟩,⟨⟨(R u76 Z581 76),(R Z5132 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1726,(R (R Z5764 u109 109) u117 117),Z1726,Z1726⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6762 u52 52) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3861⟩,⟨⟨(R u71 Z745 71),(R Z5315 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1866 u104 104),Z6052,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z3021 57),Z7054,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4271 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4366,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R Z5352 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1925,Z6124,Z1925,Z1925⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7167 u111 111),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4904 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u30 Z1093 30),(R Z5487 u109 109),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2177,Z6368,Z2177,Z2177⟩,⟨Z3443,(R (R Z7566 u52 52) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5032 u109 109) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u76 Z1430 76),(R Z5659 u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R Z6594 u52 52) u116 116),(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3713,(R (R Z7842 u52 52) u116 116),Z3713,Z3713⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z5187 u84 84) u117 117),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1760,(R (R Z5828 u109 109) u117 117),Z1760,Z1760⟩,⟨Z2868,(R (R Z6837 u52 52) u116 116),Z2868,Z2868⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4392 u29 29) u93 93) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,(R Z5377 u90 90),Z882,Z882⟩,⟨Z1977,(R Z6196 u28 28),Z1977,Z1977⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7262 u111 111),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z291,(R Z4933 u117 117),Z291,Z291⟩,⟨(R u7 Z1145 7),(R (R Z5530 u29 29) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2224,Z6428,Z2224,Z2224⟩,⟨Z3519,(R Z7631 u111 111),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z470 76),(R Z5070 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u96 Z1638 96),Z5699,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6666 u52 52) u116 116),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3775⟩,⟨⟨(R u30 Z666 30),Z5216,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1794,Z5964,Z1794,Z1794⟩,⟨(R u57 Z2940 57),(R (R (R Z6876 u52 52) u104 104) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4482 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z941,(R Z5416 u90 90),Z941,Z941⟩,⟨Z2036,(R Z6256 u28 28),Z2036,Z2036⟩,⟨Z3326,(R Z7392 u111 111),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z319 71),Z4956,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u96 Z1228 96),(R (R Z5549 u29 29) u93 93),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u48 Z2259 48),(R Z6484 u111 111),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3613,(R (R (R Z7752 u28 28) u52 52) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5104 u29 29) u84 84) u93 93),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u65 Z1695 65),(R Z5727 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2657,(R Z6708 u111 111),Z2657,Z2657⟩,Z3826⟩,⟨⟨(R u7 Z713 7),Z5276,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1827,Z6014,Z1827,Z1827⟩,⟨(R u121 Z2959 121),(R Z6993 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4190 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4602,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,Z5455,Z1023,Z1023⟩,⟨(R u121 Z2112 121),Z6324,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3382,(R (R Z7484 u52 52) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4977 u29 29) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1366 u28 28),(R (R Z5574 u29 29) u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6532,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3665,(R (R (R Z7810 u52 52) u104 104) u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u76 Z585 76),(R Z5145 u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1739,(R Z5783 u117 117),Z1739,Z1739⟩,⟨Z2828,Z6782,Z2828,Z2828⟩,Z3866⟩,⟨⟨(R u48 Z762 48),(R (R Z5319 u90 90) u109 109),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6064 u28 28),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u57 Z3031 57),Z7064,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4282 u90 90) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4376 u29 29) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R Z5358 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6148,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3107,(R Z7185 u111 111),Z3107,Z3107⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4911 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,Z5502,Z1114,Z1114⟩,⟨Z2186,(R Z6384 u104 104),Z2186,Z2186⟩,⟨Z3470,(R (R Z7586 u52 52) u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z427 65),Z5044,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5668 u117 117),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u57 Z2509 57),(R Z6610 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3722,(R (R (R Z7849 u52 52) u111 111) u116 116),Z3722,Z3722⟩⟩,⟨⟨Z626,(R Z5191 u84 84),Z626,Z626⟩,⟨Z1764,(R (R Z5832 u109 109) u117 117),Z1764,Z1764⟩,⟨(R (R Z2877 u87 87) u117 117),(R (R (R Z6846 u28 28) u52 52) u116 116),(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,(R (R Z4066 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4405 u29 29) u93 93) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5382 u90 90) u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),(R Z6216 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R Z7281 u52 52) u116 116),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z295,(R Z4940 u90 90),Z295,Z295⟩,⟨Z1182,(R (R (R Z5534 u29 29) u93 93) u109 109),Z1182,Z1182⟩,⟨Z2239,(R Z6440 u111 111),Z2239,Z2239⟩,⟨Z3547,(R (R (R Z7685 u52 52) u111 111) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u76 Z481 76),(R (R (R (R Z5074 u29 29) u84 84) u90 90) u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5705,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z6678 u104 104) u111 111),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3782⟩,⟨⟨Z687,(R (R Z5225 u29 29) u93 93),Z687,Z687⟩,⟨Z1808,Z5976,Z1808,Z1808⟩,⟨(R u57 Z2947 57),(R Z6882 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4136 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4510,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z5422 u29 29) u93 93),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u48 Z2044 48),Z6272,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3341,(R (R Z7409 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z326 71),Z4961,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),(R (R Z5554 u29 29) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2276,(R Z6496 u28 28),Z2276,Z2276⟩,⟨Z3639,(R (R (R (R Z7761 u28 28) u52 52) u104 104) u116 116),Z3639,Z3639⟩⟩,⟨⟨(R u76 Z573 76),(R (R (R Z5109 u29 29) u84 84) u93 93),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u65 Z1703 65),Z5738,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2661 u116 116),(R Z6726 u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3830⟩,⟨⟨(R u7 Z720 7),Z5301,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1836,(R (R Z6024 u52 52) u116 116),Z1836,Z1836⟩,⟨(R u121 Z2963 121),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4230⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4631 u109 109),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1049 u29 29),Z5462,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 Z2125 121),Z6334,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3388,(R Z7496 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z361 71),Z4999,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1375,(R (R Z5578 u29 29) u93 93),Z1375,Z1375⟩,⟨(R (R Z2396 u109 109) u112 112),(R Z6548 u28 28),(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,⟨Z3671,(R (R Z7821 u52 52) u116 116),Z3671,Z3671⟩⟩,⟨⟨(R u76 Z589 76),(R Z5155 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1744,(R Z5790 u109 109),Z1744,Z1744⟩,⟨Z2833,(R (R Z6791 u52 52) u116 116),Z2833,Z2833⟩,Z3881⟩,⟨⟨(R u96 Z787 96),(R Z5326 u90 90),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1885,Z6080,Z1885,Z1885⟩,⟨(R u121 Z3045 121),Z7100,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4310 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4330,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,(R (R (R (R Z5332 u29 29) u90 90) u93 93) u109 109),Z811,Z811⟩,⟨Z1897,Z6100,Z1897,Z1897⟩,⟨(R u121 Z3056 121),(R (R Z7150 u52 52) u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u76 Z182 76),Z4700,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1077,Z5476,Z1077,Z1077⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z6344 u52 52) u116 116),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3422,(R (R Z7520 u52 52) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z368 71),(R Z5017 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1389,(R (R (R Z5583 u29 29) u93 93) u117 117),Z1389,Z1389⟩,⟨(R u48 Z2411 48),(R (R (R Z6564 u28 28) u52 52) u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3690,(R (R (R Z7830 u52 52) u111 111) u116 116),Z3690,Z3690⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5169 u84 84) u109 109),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1753,Z5806,Z1753,Z1753⟩,⟨Z2840,Z6811,Z2840,Z2840⟩,(R Z3911 u90 90)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4385 u29 29) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,(R Z5364 u90 90),Z864,Z864⟩,⟨Z1959,Z6168,Z1959,Z1959⟩,⟨(R (R Z3123 u116 116) u128 128),Z7223,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z270,(R (R Z4923 u29 29) u93 93),Z270,Z270⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5522 u29 29) u93 93),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2196,Z6400,Z2196,Z2196⟩,⟨Z3498,Z7614,Z3498,Z3498⟩⟩,⟨⟨Z440,(R (R (R Z5059 u29 29) u84 84) u93 93),Z440,Z440⟩,⟨(R Z1579 u29 29),Z5678,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u121 Z2535 121),(R Z6644 u111 111),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3756⟩,⟨⟨Z652,(R Z5198 u90 90),Z652,Z652⟩,⟨Z1779,Z5866,Z1779,Z1779⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6864 u104 104),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4092 u109 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4414 u29 29) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z919,(R (R Z5392 u90 90) u109 109),Z919,Z919⟩,⟨(R u7 Z1996 7),(R (R Z6228 u52 52) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3318,(R Z7297 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z305 7),(R Z4947 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1205,(R (R Z5540 u29 29) u93 93),Z1205,Z1205⟩,⟨Z2244,(R Z6456 u28 28),Z2244,Z2244⟩,⟨Z3569,(R (R Z7738 u28 28) u111 111),Z3569,Z3569⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5080 u84 84) u90 90) u109 109),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u1 Z1663 1),(R Z5713 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2625,(R Z6690 u111 111),Z2625,Z2625⟩,Z3801⟩,⟨⟨(R Z701 u94 94),(R (R (R Z5231 u29 29) u93 93) u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1817,(R Z5992 u28 28),Z1817,Z1817⟩,⟨(R u121 Z2952 121),(R Z6922 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4556,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z971,(R (R Z5428 u29 29) u93 93),Z971,Z971⟩,⟨Z2083,Z6292,Z2083,Z2083⟩,⟨Z3357,(R Z7446 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z334,(R (R Z4969 u29 29) u93 93),Z334,Z334⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5560 u29 29) u93 93) u109 109),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u76 Z2284 76),(R Z6514 u104 104),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3647,(R (R (R Z7768 u28 28) u52 52) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u76 Z578 76),(R (R (R Z5114 u29 29) u84 84) u93 93),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1718,(R Z5753 u109 109),Z1718,Z1718⟩,⟨Z2735,(R (R Z6746 u52 52) u116 116),Z2735,Z2735⟩,Z3858⟩,⟨⟨(R u71 Z736 71),Z5311,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1853,Z6044,Z1853,Z1853⟩,⟨Z3018,(R (R Z7036 u52 52) u116 116),Z3018,Z3018⟩,(R (R (R Z4260 u29 29) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4360,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z825 1),(R (R (R Z5337 u29 29) u90 90) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6114,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z3060 121),(R (R Z7156 u52 52) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4716 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R Z5483 u109 109),Z1082,Z1082⟩,⟨Z2166,Z6360,Z2166,Z2166⟩,⟨Z3428,(R (R Z7555 u52 52) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z392 1),Z5023,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1393,Z5653,Z1393,Z1393⟩,⟨(R u48 Z2461 48),Z6580,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3708,(R (R Z7838 u52 52) u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u76 Z598 76),(R Z5182 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1757,Z5816,Z1757,Z1757⟩,⟨Z2856,(R (R Z6816 u52 52) u116 116),Z2856,Z2856⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4389 u29 29) u93 93) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z877,(R Z5371 u90 90),Z877,Z877⟩,⟨(R (R Z1974 u104 104) u118 118),Z6184,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R Z7246 u52 52) u116 116),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨Z288,Z4928,Z288,Z288⟩,⟨(R u7 Z1139 7),(R (R Z5527 u29 29) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2207,Z6416,Z2207,Z2207⟩,⟨Z3505,(R Z7627 u111 111),Z3505,Z3505⟩⟩,⟨⟨(R Z461 u12 12),(R Z5067 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1598,(R Z5684 u109 109),Z1598,Z1598⟩,⟨(R u121 Z2548 121),(R Z6656 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3760⟩,⟨⟨Z657,(R Z5206 u90 90),Z657,Z657⟩,⟨Z1791,Z5872,Z1791,Z1791⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6869 u104 104),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R Z4121 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4419 u29 29) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z935,(R Z5407 u90 90),Z935,Z935⟩,⟨(R u71 Z2022 71),Z6244,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3322,(R (R (R Z7360 u28 28) u52 52) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4952 u29 29) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u96 Z1222 96),(R (R Z5546 u29 29) u93 93),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u48 Z2253 48),Z6472,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3609,(R (R (R Z7746 u28 28) u52 52) u116 116),Z3609,Z3609⟩⟩,⟨⟨Z519,(R (R (R Z5088 u29 29) u84 84) u93 93),Z519,Z519⟩,⟨(R u65 Z1689 65),Z5719,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2635 u52 52),Z6700,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3808⟩,⟨⟨Z705,(R Z5264 u117 117),Z705,Z705⟩,⟨Z1822,Z6004,Z1822,Z1822⟩,⟨(R u121 Z2956 121),Z6967,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4180 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4586,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5446 u109 109),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u57 Z2093 57),Z6308,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3375,(R (R Z7472 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4974 u29 29) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1363 u28 28),(R (R (R Z5564 u29 29) u93 93) u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6524 u111 111),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3658,Z7799,Z3658,Z3658⟩⟩,⟨⟨(R u76 Z582 76),(R Z5138 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1729,(R Z5779 u117 117),Z1729,Z1729⟩,⟨Z2825,Z6772,Z2825,Z2825⟩,Z3862⟩,⟨⟨(R u71 Z748 71),(R Z5316 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6056,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u57 Z3022 57),Z7055,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4272 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4373 u29 29) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R Z5353 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1928,Z6128,Z1928,Z1928⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7168 u52 52) u116 116),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4905 u84 84) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,Z5494,Z1103,Z1103⟩,⟨Z2180,Z6372,Z2180,Z2180⟩,⟨Z3446,(R (R Z7576 u52 52) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z421 65),(R Z5033 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z5661,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R Z6596 u52 52) u116 116),(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3716,(R (R (R Z7844 u52 52) u104 104) u116 116),Z3716,Z3716⟩⟩,⟨⟨Z621,(R (R Z5188 u84 84) u117 117),Z621,Z621⟩,⟨Z1761,(R Z5829 u109 109),Z1761,Z1761⟩,⟨(R (R Z2873 u87 87) u117 117),(R Z6841 u28 28),(R (R Z2873 u87 87) u117 117),(R (R Z2873 u87 87) u117 117)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4401 u29 29) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z889,(R Z5379 u90 90),Z889,Z889⟩,⟨(R u7 Z1981 7),Z6200,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7270 u52 52) u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z292,Z4936,Z292,Z292⟩,⟨(R u7 Z1146 7),(R (R Z5531 u29 29) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2236 u111 111),(R Z6430 u104 104),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3524,(R (R Z7632 u52 52) u116 116),Z3524,Z3524⟩⟩,⟨⟨Z473,(R Z5071 u84 84),Z473,Z473⟩,⟨(R u96 Z1640 96),Z5701,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6668 u52 52) u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3776⟩,⟨⟨Z679,Z5221,Z679,Z679⟩,⟨Z1796,Z5968,Z1796,Z1796⟩,⟨(R u57 Z2941 57),(R Z6878 u111 111),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4490,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z942,(R (R Z5419 u29 29) u93 93),Z942,Z942⟩,⟨(R u48 Z2038 48),Z6260,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3328,(R (R Z7393 u52 52) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z320 71),Z4957,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1231 u84 84) u87 87),(R (R Z5550 u29 29) u93 93),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2270,(R (R Z6486 u52 52) u116 116),Z2270,Z2270⟩,⟨Z3620,(R (R Z7754 u28 28) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u76 Z526 76),(R (R (R Z5105 u29 29) u84 84) u93 93),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u65 Z1698 65),(R (R Z5728 u109 109) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,(R (R Z6710 u52 52) u116 116),Z2658,Z2658⟩,Z3827⟩,⟨⟨(R u7 Z714 7),Z5279,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1829,Z6016,Z1829,Z1829⟩,⟨(R u121 Z2960 121),(R Z6995 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4192 u90 90)⟩⟩,⟨⟨⟨Z141,Z4603,Z141,Z141⟩,⟨(R Z1044 u29 29),(R Z5456 u109 109),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u121 Z2117 121),Z6328,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3384,(R (R (R Z7486 u52 52) u111 111) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4978 u29 29) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1369,(R (R Z5575 u29 29) u93 93),Z1369,Z1369⟩,⟨(R u126 Z2391 126),(R Z6536 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3666,(R (R Z7813 u52 52) u116 116),Z3666,Z3666⟩⟩,⟨⟨(R u76 Z586 76),(R Z5146 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1740,(R Z5785 u117 117),Z1740,Z1740⟩,⟨Z2829,(R Z6783 u28 28),Z2829,Z2829⟩,Z3868⟩,⟨⟨(R u48 Z773 48),(R Z5321 u90 90),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1871,Z6068,Z1871,Z1871⟩,⟨(R u57 Z3032 57),(R (R Z7066 u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4290 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4380 u29 29) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R Z5360 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6152 u104 104),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z7186 u52 52) u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z247,(R (R Z4917 u84 84) u117 117),Z247,Z247⟩,⟨(R Z1123 u94 94),(R Z5503 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2187,Z6386,Z2187,Z2187⟩,⟨Z3471,(R Z7590 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z428 65),Z5046,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,Z5669,Z1553,Z1553⟩,⟨(R u57 Z2512 57),(R (R Z6622 u52 52) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3735,(R Z7850 u111 111),Z3735,Z3735⟩⟩,⟨⟨(R Z646 u93 93),(R Z5193 u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1765,(R (R Z5834 u109 109) u117 117),Z1765,Z1765⟩,⟨Z2878,Z6856,Z2878,Z2878⟩,(R (R Z4067 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4406 u29 29) u93 93) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5384 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z6218,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3259 u128 128),(R (R (R Z7285 u52 52) u104 104) u116 116),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z296,(R Z4941 u90 90),Z296,Z296⟩,⟨Z1189,(R (R Z5536 u29 29) u93 93),Z1189,Z1189⟩,⟨(R Z2240 u111 111),(R (R Z6442 u52 52) u116 116),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3548,(R Z7693 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z484,(R (R Z5076 u84 84) u90 90),Z484,Z484⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5706,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R Z6680 u104 104) u111 111),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3784⟩,⟨⟨Z689,(R (R Z5226 u29 29) u93 93),Z689,Z689⟩,⟨Z1813,Z5980,Z1813,Z1813⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6883 u52 52) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4524 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R (R Z5423 u29 29) u93 93) u109 109),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u48 Z2047 48),(R Z6276 u104 104),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3351,Z7412,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z327 71),(R Z4962 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5555 u29 29) u93 93) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2277 76),Z6500,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3641,(R (R Z7763 u28 28) u111 111),Z3641,Z3641⟩⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5110 u29 29) u84 84) u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1704 65),(R Z5748 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2662 u116 116),(R Z6738 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3833⟩,⟨⟨(R u7 Z722 7),Z5302,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1839 u52 52),Z6028,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2964 121),(R (R Z7020 u52 52) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4248⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4642 u109 109),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z5463,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R Z2131 u109 109),Z6336,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3390,Z7497,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z362 71),Z5007,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1378,(R (R Z5579 u29 29) u93 93),Z1378,Z1378⟩,⟨(R u48 Z2402 48),(R (R Z6552 u28 28) u104 104),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3672,(R Z7823 u104 104),Z3672,Z3672⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z5157 u84 84) u109 109),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1746,(R (R Z5792 u109 109) u117 117),Z1746,Z1746⟩,⟨Z2834,(R Z6796 u28 28),Z2834,Z2834⟩,Z3882⟩,⟨⟨(R u96 (R u76 Z790 76) 96),(R (R (R Z5328 u29 29) u90 90) u93 93),(R u96 (R u76 Z790 76) 96),(R u96 (R u76 Z790 76) 96)⟩,⟨Z1888,(R Z6084 u104 104),Z1888,Z1888⟩,⟨(R u121 Z3046 121),(R Z7104 u111 111),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4314 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4334,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5334 u29 29) u90 90) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1919 u109 109),Z6104,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z3057 121),(R Z7153 u104 104),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z185 76),Z4702,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u30 Z1078 30),Z5479,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6348,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3424,(R (R Z7528 u28 28) u111 111),Z3424,Z3424⟩⟩,⟨⟨(R Z386 u104 104),Z5018,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1390,(R (R Z5584 u29 29) u93 93),Z1390,Z1390⟩,⟨Z2413,(R Z6568 u28 28),Z2413,Z2413⟩,⟨Z3691,(R (R Z7832 u52 52) u116 116),Z3691,Z3691⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z5170 u84 84) u109 109),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1754,Z5809,Z1754,Z1754⟩,⟨Z2842,(R Z6813 u104 104),Z2842,Z2842⟩,Z3967⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4386 u29 29) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,(R (R Z5365 u90 90) u109 109),Z866,Z866⟩,⟨Z1968,Z6172,Z1968,Z1968⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7224 u111 111),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z271,Z4925,Z271,Z271⟩,⟨(R u7 Z1132 7),(R (R Z5523 u29 29) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2198,Z6404,Z2198,Z2198⟩,⟨Z3500,(R Z7615 u111 111),Z3500,Z3500⟩⟩,⟨⟨Z450,(R Z5061 u84 84),Z450,Z450⟩,⟨(R u96 Z1585 96),Z5679,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u121 Z2541 121),(R (R Z6646 u52 52) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3757⟩,⟨⟨Z653,(R (R Z5200 u90 90) u109 109),Z653,Z653⟩,⟨Z1787,Z5868,Z1787,Z1787⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),Z6865,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4415 u29 29) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z922,(R (R Z5394 u90 90) u109 109),Z922,Z922⟩,⟨(R u7 Z1997 7),Z6232,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3319,Z7303,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4948 u90 90) u117 117),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R Z1206 u32 32),(R (R Z5541 u29 29) u93 93),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2245,Z6460,Z2245,Z2245⟩,⟨Z3570,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3570,Z3570⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z5085 u84 84) u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u1 Z1666 1),Z5714,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2629,(R Z6692 u111 111),Z2629,Z2629⟩,Z3803⟩,⟨⟨(R Z702 u94 94),(R (R Z5232 u29 29) u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1818,Z5996,Z1818,Z1818⟩,⟨(R u121 Z2953 121),Z6928,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4566,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,(R (R Z5429 u29 29) u93 93),Z973,Z973⟩,⟨(R u57 Z2086 57),Z6296,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3359,(R Z7449 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4970 u29 29) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,(R (R (R Z5561 u29 29) u93 93) u109 109),Z1341,Z1341⟩,⟨(R u76 Z2288 76),(R Z6516 u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3649,(R Z7791 u111 111),Z3649,Z3649⟩⟩,⟨⟨(R u76 Z579 76),(R Z5127 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1723,Z5758,Z1723,Z1723⟩,⟨(R (R Z2740 u54 54) u61 61),Z6757,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3859⟩,⟨⟨(R u71 Z739 71),Z5312,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1859,Z6048,Z1859,Z1859⟩,⟨(R u57 Z3019 57),(R Z7050 u111 111),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4266 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4362,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z827 1),(R (R (R Z5338 u29 29) u90 90) u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6116,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z3069,(R Z7163 u104 104),Z3069,Z3069⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4717 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u30 Z1087 30),(R (R Z5484 u109 109) u117 117),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2173,(R Z6364 u28 28),Z2173,Z2173⟩,⟨Z3430,(R Z7561 u111 111),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z398 1),Z5028,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R Z5655 u109 109),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u48 Z2463 48),(R Z6584 u104 104),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3710,(R (R (R Z7840 u52 52) u111 111) u116 116),Z3710,Z3710⟩⟩,⟨⟨Z599,(R (R Z5183 u84 84) u117 117),Z599,Z599⟩,⟨Z1758,(R Z5823 u109 109),Z1758,Z1758⟩,⟨Z2857,(R Z6829 u28 28),Z2857,Z2857⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4390 u29 29) u93 93) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z879,(R Z5372 u90 90),Z879,Z879⟩,⟨(R Z1975 u118 118),Z6188,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3211,(R (R Z7254 u28 28) u111 111),Z3211,Z3211⟩⟩,⟨⟨Z289,(R Z4929 u109 109),Z289,Z289⟩,⟨(R u7 Z1141 7),(R (R (R Z5528 u29 29) u93 93) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2210,Z6418,Z2210,Z2210⟩,⟨Z3512,(R (R Z7628 u52 52) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R Z462 u12 12),(R Z5068 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1605 u87 87) u93 93),(R Z5686 u109 109),(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,⟨Z2560,Z6660,Z2560,Z2560⟩,Z3762⟩,⟨⟨Z663,(R Z5207 u90 90),Z663,Z663⟩,⟨Z1792,Z5956,Z1792,Z1792⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R Z6874 u104 104),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4420 u29 29) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z938,(R Z5409 u90 90),Z938,Z938⟩,⟨(R (R Z2024 u104 104) u111 111),Z6248,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3323,(R Z7367 u111 111),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z317 7),Z4954,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u96 Z1223 96),(R (R (R Z5547 u29 29) u93 93) u117 117),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u48 Z2254 48),(R Z6476 u104 104),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3610,(R (R Z7749 u28 28) u104 104),Z3610,Z3610⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5094 u84 84) u109 109),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u65 Z1692 65),Z5723,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2652,(R (R (R Z6702 u52 52) u111 111) u116 116),Z2652,Z2652⟩,Z3823⟩,⟨⟨(R u7 Z707 7),Z5267,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1823,Z6008,Z1823,Z1823⟩,⟨(R u121 Z2957 121),(R (R Z6969 u52 52) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4590 u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z994 u28 28) u52 52),Z5449,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u57 Z2095 57),(R Z6312 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3376,(R (R (R Z7481 u52 52) u104 104) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4975 u29 29) u93 93) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1364 u28 28),(R (R (R Z5565 u29 29) u93 93) u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6526 u52 52) u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3661,(R (R Z7801 u52 52) u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u76 Z583 76),(R Z5142 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1734,Z5780,Z1734,Z1734⟩,⟨Z2826,Z6779,Z2826,Z2826⟩,Z3863⟩,⟨⟨(R Z754 u111 111),(R Z5317 u90 90),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R Z1868 u116 116),Z6058,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z3029 57),Z7057,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4274 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4374 u29 29) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R Z5354 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1931,Z6136,Z1931,Z1931⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7172 u52 52) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4907 u29 29) u84 84) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,(R Z5499 u117 117),Z1105,Z1105⟩,⟨Z2183,Z6376,Z2183,Z2183⟩,⟨Z3447,(R Z7578 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z422 65),(R Z5034 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5663,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),Z6600,(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3718,(R (R (R (R Z7846 u52 52) u104 104) u111 111) u116 116),Z3718,Z3718⟩⟩,⟨⟨(R Z623 u29 29),(R (R Z5189 u84 84) u117 117),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1762,(R Z5830 u109 109),Z1762,Z1762⟩,⟨(R (R Z2874 u87 87) u117 117),(R (R Z6843 u28 28) u104 104),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,Z4064⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4402 u29 29) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z897,(R Z5380 u90 90),Z897,Z897⟩,⟨(R u7 Z1984 7),Z6208,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7275 u111 111),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z293,(R Z4937 u90 90),Z293,Z293⟩,⟨(R u7 Z1148 7),(R (R Z5532 u29 29) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2237 u111 111),(R Z6432 u104 104),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3545,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u76 Z477 76),(R Z5072 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u96 Z1649 96),(R Z5702 u117 117),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6672,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3778⟩,⟨⟨Z680,(R (R Z5223 u29 29) u93 93),Z680,Z680⟩,⟨Z1797,Z5972,Z1797,Z1797⟩,⟨(R u57 Z2945 57),(R (R Z6879 u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4133 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4494,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z943,(R (R Z5420 u29 29) u93 93),Z943,Z943⟩,⟨(R u48 Z2041 48),Z6264,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3335,Z7398,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z322 71),(R Z4958 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1235,(R (R (R Z5551 u29 29) u93 93) u109 109),Z1235,Z1235⟩,⟨Z2271,(R (R Z6488 u52 52) u116 116),Z2271,Z2271⟩,⟨Z3633,(R (R (R Z7757 u28 28) u52 52) u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u76 Z529 76),(R (R (R Z5106 u29 29) u84 84) u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u65 Z1700 65),(R Z5729 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,(R (R Z6712 u52 52) u116 116),Z2659,Z2659⟩,Z3828⟩,⟨⟨(R u7 Z716 7),(R (R Z5288 u109 109) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1831,(R Z6020 u111 111),Z1831,Z1831⟩,⟨(R u121 Z2961 121),(R (R Z6996 u28 28) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4200 u29 29) u93 93)⟩⟩,⟨⟨⟨Z157,Z4614,Z157,Z157⟩,⟨Z1046,Z5459,Z1046,Z1046⟩,⟨(R u121 Z2119 121),(R Z6330 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3385,(R (R Z7488 u52 52) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z343 7),Z4991,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1372,(R (R Z5576 u29 29) u93 93),Z1372,Z1372⟩,⟨(R u126 Z2393 126),(R Z6540 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3668,(R (R (R Z7815 u52 52) u111 111) u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u76 Z587 76),(R Z5148 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1741,Z5787,Z1741,Z1741⟩,⟨Z2830,Z6786,Z2830,Z2830⟩,Z3875⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5322 u90 90),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1877,Z6072,Z1877,Z1877⟩,⟨(R u57 Z3033 57),(R Z7072 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4306 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4382 u29 29) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R Z5361 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6160 u111 111),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z7200 u52 52) u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z267,(R Z4920 u84 84),Z267,Z267⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5505 u117 117),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2188,(R Z6392 u111 111),Z2188,Z2188⟩,⟨Z3472,(R Z7593 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z430 65),(R Z5051 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1574 u29 29) u32 32),Z5670,(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u57 Z2518 57),Z6628,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3737,(R (R Z7851 u52 52) u116 116),Z3737,Z3737⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R (R Z5194 u29 29) u90 90) u93 93),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1767,(R Z5836 u109 109),Z1767,Z1767⟩,⟨Z2888,(R Z6858 u104 104),Z2888,Z2888⟩,(R (R Z4068 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4408 u29 29) u93 93) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5385 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),Z6220,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z7287 u111 111),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z297,(R Z4942 u90 90),Z297,Z297⟩,⟨Z1195,(R (R Z5537 u29 29) u93 93),Z1195,Z1195⟩,⟨(R Z2241 u111 111),(R (R Z6444 u52 52) u116 116),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3550,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5077 u84 84) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5707,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R Z2611 u118 118),(R (R (R Z6682 u52 52) u104 104) u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3786⟩,⟨⟨Z693,(R (R (R Z5227 u29 29) u93 93) u109 109),Z693,Z693⟩,⟨Z1814,Z5984,Z1814,Z1814⟩,⟨(R u121 Z2949 121),(R Z6891 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4145 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4548,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z967 u84 84),(R (R Z5425 u29 29) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u48 Z2048 48),Z6280,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3352,Z7416,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z329 71),Z4965,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5556 u29 29) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u76 Z2278 76),Z6502,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3642,(R (R (R Z7764 u28 28) u52 52) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u76 Z575 76),(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1706,(R Z5749 u117 117),Z1706,Z1706⟩,⟨(R Z2663 u116 116),Z6741,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3835⟩,⟨⟨(R u7 Z723 7),(R Z5303 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1844 u52 52),Z6032,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z7029 u52 52) u104 104) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4254 u90 90)⟩⟩,⟨⟨⟨Z164,(R Z4646 u109 109),Z164,Z164⟩,⟨(R (R Z1074 u93 93) u117 117),Z5472,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2136,(R Z6338 u111 111),Z2136,Z2136⟩,⟨Z3412,(R (R Z7499 u52 52) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z363 71),(R Z5008 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1381,(R (R Z5580 u29 29) u93 93),Z1381,Z1381⟩,⟨(R u48 Z2404 48),(R Z6556 u28 28),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3675,(R (R (R Z7825 u52 52) u104 104) u116 116),Z3675,Z3675⟩⟩,⟨⟨(R u76 Z591 76),(R Z5163 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1749,(R Z5793 u109 109),Z1749,Z1749⟩,⟨Z2836,Z6802,Z2836,Z2836⟩,Z3883⟩,⟨⟨(R u76 Z795 76),(R (R (R Z5329 u29 29) u90 90) u93 93),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1893,(R Z6092 u111 111),Z1893,Z1893⟩,⟨(R u121 Z3047 121),(R Z7130 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4315 u29 29) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31192 ok31192)
