import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s28934 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375481) (lf 90117) (lf 90117)) (node (lf 10846928735012479320070) (lf 102266661453876) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166948361) (lf 1103486371706159116) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 108856349032468) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 1026930675263766600) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226791) (lf 8412724203990356328502) (lf 12819226791) (lf 12819226791)) (node (lf 16040714439) (lf 1130512368456482842) (lf 16040714439) (lf 16040714439)) (node (lf 2007221) (lf 101166881636400) (lf 2007221) (lf 2007221))) (node (node (lf 46732801155093) (lf 9150539907251877609496) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642742935) (lf 123158724870216) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769417) (lf 138001058758704) (lf 66526963769417) (lf 66526963769417)) (lf 3293455)) (node (node (lf 10537353356) (lf 8486511165991677591580) (lf 10537353356) (lf 10537353356)) (node (lf 1153027620231119024) (lf 136354475212896) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369543845) (lf 7231754255613330292744) (lf 15369543845) (lf 15369543845)) (lf 3178821))) (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 1368201) (lf 8043735278220454035508) (lf 1368201) (lf 1368201)) (node (lf 58829979639883) (lf 134701180551188) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080995317645164718) (lf 8191246163922941165590) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 253969) (lf 1026943869403299936) (lf 253969) (lf 253969)) (node (lf 11879686289) (lf 8634031091878768312378) (lf 11879686289) (lf 11879686289)) (node (lf 16175079569) (lf 138001460477984) (lf 16175079569) (lf 16175079569)) (node (lf 17249018103) (lf 108863999901766) (lf 17249018103) (lf 17249018103))) (node (node (lf 1253401) (lf 131951596797976) (lf 1253401) (lf 1253401)) (node (lf 136901614297241) (lf 8634103159368411021388) (lf 136901614297241) (lf 136901614297241)) (node (lf 1126021967331868874) (lf 134703463465030) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3440925)) (node (node (lf 14966579355) (lf 7822230229749414133804) (lf 14966579355) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 137999850315814) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15503777959) (lf 828753600028393480) (lf 15503777959) (lf 15503777959)) (lf 3375437))) (node (node (node (lf 4630814725) (lf 810733698323546123) (lf 4630814725) (lf 4630814725)) (node (lf 15772016803) (lf 123157382692916) (lf 15772016803) (lf 15772016803)) (node (lf 1053962173398221003) (lf 134706147213332) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 958563) (lf 104465953177632) (lf 958563) (lf 958563))) (node (node (lf 1695903) (lf 16643981319) (lf 1695903) (lf 1695903)) (node (lf 12550840499) (lf 8486457142587358347328) (lf 12550840499) (lf 12550840499)) (node (lf 14698569923) (lf 134702523777060) (lf 14698569923) (lf 14698569923)) (lf 17248952513)) (node (node (lf 101165338640520) (lf 8486322014807327686684) (lf 101165338640520) (lf 101165338640520)) (node (lf 105015911276699) (lf 123159530176596) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967070927) (lf 138001460691006) (lf 14967070927) (lf 14967070927)) (lf 3391789)) (node (node (lf 3422871587) (lf 7822338316140471222316) (lf 3422871587) (lf 3422871587)) (node (lf 117111747289283) (lf 1103473177297993736) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175112393) (lf 909801897425715208) (lf 16175112393) (lf 16175112393)) (lf 3162463))) (node (node (node (lf 1630343) (lf 1008905281637974068) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 7822320307239519846454) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062962225558880396) (lf 1130525562327777302) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023603) (lf 792724799788285990) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 7822239225953552613400) (lf 1204243) (lf 1204243)) (node (lf 134152768102564) (lf 9150666030031676768320) (lf 134152768102564) (lf 134152768102564)) (node (lf 16577716423) (lf 101166210785318) (lf 16577716423) (lf 16577716423)) (lf 3383707)) (node (node (lf 120409073901723) (lf 8265042150715703230492) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911309471) (lf 125358956118106) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504023779) (lf 138001997561926) (lf 15504023779) (lf 15504023779)) (lf 3424567)) (node (node (lf 11611185315) (lf 126455380754476) (lf 11611185315) (lf 11611185315)) (node (lf 1630279) (lf 1103512759717183496) (lf 1630279) (lf 1630279)) (node (lf 131407411962059) (lf 7010456379322219577356) (lf 131407411962059) (lf 131407411962059)) (lf 3457383)))) (node (node (node (node (lf 155655) (lf 3473785) (lf 155655) (lf 155655)) (node (lf 88859811120685952352403462) (lf 7822320306140008218676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512069) (lf 1130512367516958732) (lf 13490512069) (lf 13490512069)) (node (lf 62129856897103) (lf 882809985133166612) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 95118293082253) (lf 1053954470104891403) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416622125) (lf 123157516910646) (lf 35737416622125) (lf 35737416622125)) (node (lf 16174932173) (lf 1130525562596212762) (lf 16174932173) (lf 16174932173)) (node (lf 7986798647) (lf 891809489148756016) (lf 7986798647) (lf 7986798647))) (node (node (lf 83418980732527781374738436) (lf 8634085116382599184408) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651925142) (lf 126457259802696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691792317210304249880) (lf 1103490772168654896) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3227925)) (node (node (lf 2214846491) (lf 8486529180390187106332) (lf 2214846491) (lf 2214846491)) (node (lf 1597507) (lf 128658162139236) (lf 1597507) (lf 1597507)) (node (lf 65428391780391) (lf 74772696432648) (lf 65428391780391) (lf 65428391780391)) (lf 3211591))) (node (node (node (lf 1597587) (lf 702645113813434392) (lf 1597587) (lf 1597587)) (node (lf 1351817) (lf 8634031088580233429044) (lf 1351817) (lf 1351817)) (node (lf 99740291233317385855918090) (lf 138000520839188) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 202317723713584) (lf 891797393312579610) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 385031) (lf 15033491552) (lf 385031) (lf 385031)) (node (lf 132503030833297) (lf 119859250413626) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080987069697327248) (lf 138001997414432) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 2056379) (lf 130854232637528) (lf 2056379) (lf 2056379))) (node (node (lf 18143619768329) (lf 8412490002516081475612) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416622745) (lf 126457528238156) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 12348989528) (lf 1826911) (lf 1826911)) (lf 3211553)) (node (node (lf 35736342732825) (lf 7527091331768779194412) (lf 35736342732825) (lf 35736342732825)) (node (lf 55530505150531) (lf 138003608412254) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076870067985174806694) (lf 855785093397463048) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424597))) (node (node (node (lf 11074117765) (lf 1026906486007955484) (lf 11074117765) (lf 11074117765)) (node (lf 128654538801314) (lf 125356405981236) (lf 128654538801314) (lf 128654538801314)) (node (lf 42336231399437) (lf 1130493676490096662) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 891817184522125344) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 9150287705672744402968) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 9150566950839874437184) (lf 12282388643) (lf 12282388643)) (node (lf 48933972254741) (lf 1103489671851704356) (lf 48933972254741) (lf 48933972254741)) (lf 3187075)) (node (node (lf 50029725442067) (lf 8412553052910864777244) (lf 50029725442067) (lf 50029725442067)) (node (lf 1564735) (lf 125358553464916) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 1130512371275055172) (lf 53332690018337) (lf 53332690018337)) (lf 3522861)) (node (node (lf 15235063971) (lf 8412670155297269645356) (lf 15235063971) (lf 15235063971)) (node (lf 125907840344261) (lf 134702523547656) (lf 125907840344261) (lf 125907840344261)) (node (lf 16712081609) (lf 738667307118788620) (lf 16712081609) (lf 16712081609)) (lf 3408225))) (node (node (node (lf 9740205138888510980100) (lf 864791188308672523) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228259887) (lf 9150485880549023481910) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 1103472078994309146) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 909828290939273254) (lf 1859795) (lf 1859795))) (node (node (lf 5570207763) (lf 102264782405656) (lf 5570207763) (lf 5570207763)) (node (lf 30239992635415) (lf 112163608428616) (lf 30239992635415) (lf 30239992635415)) (node (lf 135254830104774) (lf 1130507971215212582) (lf 135254830104774) (lf 135254830104774)) (lf 3260681)) (node (node (lf 981886983952629915) (lf 109961632350236) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 864796144299262110) (lf 131956025983066) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15772475619) (lf 1130534361642156102) (lf 15772475619) (lf 15772475619)) (lf 3440955)) (node (node (lf 125905692565667) (lf 136350985551916) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736542807803314182) (lf 137998104690700) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9224444023324234498250) (lf 828753600296828940) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3457387)))) (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 8633977045384704884788) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512009) (lf 1103503963892465676) (lf 13490512009) (lf 13490512009)) (node (lf 132507192090855) (lf 82469277925398) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 112710479093893) (lf 1053958870097805396) (lf 112710479093893) (lf 112710479093893)) (node (lf 11215908654132681342992) (lf 128655075131446) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16174915785) (lf 137999715434528) (lf 16174915785) (lf 16174915785)) (node (lf 2023655) (lf 1071953475720118320) (lf 2023655) (lf 2023655))) (node (node (lf 10256524826167014998022) (lf 8486529178191163850776) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115288719541) (lf 136352864600136) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232909840411) (lf 134701986283568) (lf 52232909840411) (lf 52232909840411)) (lf 3277079)) (node (node (lf 2080595991) (lf 125354795368476) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 128658296356966) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012120989734) (lf 7305586267904576503816) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3342663))) (node (node (node (lf 872488965) (lf 954846692946640920) (lf 872488965) (lf 872488965)) (node (lf 1515657) (lf 8486484157588052852788) (lf 1515657) (lf 1515657)) (node (lf 120410282221763) (lf 134703328296980) (lf 120410282221763) (lf 120410282221763)) (node (lf 17248952559) (lf 882790195266093082) (lf 17248952559) (lf 17248952559))) (node (node (lf 1187975) (lf 15301927012) (lf 1187975) (lf 1187975)) (node (lf 8855301943827497320592) (lf 125356808634426) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6107603027) (lf 16845045792) (lf 6107603027) (lf 6107603027)) (node (lf 2105589) (lf 8191246185913173721150) (lf 2105589) (lf 2105589))) (node (node (lf 48930482233365) (lf 7527082315773431414812) (lf 48930482233365) (lf 48930482233365)) (node (lf 16711688377) (lf 131955086458956) (lf 16711688377) (lf 16711688377)) (node (lf 12913153249393756454942) (lf 138004682702958) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3195173)) (node (node (lf 53330676293657) (lf 9150422824656682041388) (lf 53330676293657) (lf 53330676293657)) (node (lf 55531042054213) (lf 1103464381204840456) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892581) (lf 7231979435594699227144) (lf 1892581) (lf 1892581)) (lf 3178841))) (node (node (node (lf 1105927) (lf 918828887084204043) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 9150666023434607001652) (lf 1417261) (lf 1417261)) (node (lf 13758980293) (lf 138001058545686) (lf 13758980293) (lf 13758980293)) (node (lf 13651122103079349665842) (lf 108857557303328) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 3288473609) (lf 8264916047727113371672) (lf 3288473609) (lf 3288473609)) (node (lf 1482805) (lf 123158187999296) (lf 1482805) (lf 1482805)) (node (lf 12544308436063486509076) (lf 1130514568150859812) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3260675)) (node (node (lf 85232590831888008332066826) (lf 8043645193033766928412) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576148527) (lf 126458065109076) (lf 34638576148527) (lf 34638576148527)) (node (lf 17248821471) (lf 138001863344196) (lf 17248821471) (lf 17248821471)) (lf 3260721)) (node (node (lf 1466531) (lf 119858310889516) (lf 1466531) (lf 1466531)) (node (lf 125907840311429) (lf 1103489669972656136) (lf 125907840311429) (lf 125907840311429)) (node (lf 1117024664420122824) (lf 855760899175251980) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3162467))) (node (node (node (lf 10268844169) (lf 954868679756480519) (lf 10268844169) (lf 10268844169)) (node (lf 7449600047) (lf 112162400469046) (lf 7449600047) (lf 7449600047)) (node (lf 1695947) (lf 1103478676064174106) (lf 1695947) (lf 1695947)) (node (lf 2007157) (lf 7231979452087373643814) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 7822320290746845429784) (lf 14161207443) (lf 14161207443)) (node (lf 11437260579116744491030) (lf 8855392028460266979400) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135254830006422) (lf 1130512369261789222) (lf 135254830006422) (lf 135254830006422)) (lf 3195149)) (node (node (lf 18143888236565) (lf 112160655638556) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 9150612004428334268512) (lf 35738356162593) (lf 35738356162593)) (node (lf 8634112179769926238370) (lf 1103512764146368586) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3277119)) (node (node (lf 12148056197) (lf 8043600170231632674868) (lf 12148056197) (lf 12148056197)) (node (lf 15503794375) (lf 134699569905676) (lf 15503794375) (lf 15503794375)) (node (lf 15906726061) (lf 891789697939456012) (lf 15906726061) (lf 15906726061)) (lf 3408241)))) (node (node (node (node (lf 1106053) (lf 3441021) (lf 1106053) (lf 1106053)) (node (lf 11879637129) (lf 8043699249423435006004) (lf 11879637129) (lf 11879637129)) (node (lf 1646729) (lf 137998775795732) (lf 1646729) (lf 1646729)) (node (lf 1080995317913796814) (lf 792716003695263766) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 918820095555379332) (lf 14228185172) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12953460911) (lf 105565599039546) (lf 12953460911) (lf 12953460911)) (node (lf 16174915729) (lf 138000520839200) (lf 16174915729) (lf 16174915729)) (node (lf 1693419988264583256) (lf 104465953390654) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10671562903) (lf 126454038577176) (lf 10671562903) (lf 10671562903)) (node (lf 12953526455) (lf 9150566957436944203852) (lf 12953526455) (lf 12953526455)) (node (lf 1558295504352788506) (lf 1103512762401538096) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195163)) (node (node (lf 6375596055) (lf 128653330300956) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 131957099724906) (lf 13624729795) (lf 13624729795)) (node (lf 16577847527) (lf 101164196823048) (lf 16577847527) (lf 16577847527)) (lf 3162443))) (node (node (node (lf 1409392645) (lf 1116976279532273688) (lf 1409392645) (lf 1409392645)) (node (lf 12550774947) (lf 8412724202890844700724) (lf 12550774947) (lf 12550774947)) (node (lf 129207314800843) (lf 134703730999316) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177905) (lf 101166210138144) (lf 16175177905) (lf 16175177905))) (node (node (lf 1302663) (lf 1117021359509012586) (lf 1302663) (lf 1302663)) (node (lf 3557187619) (lf 7822320312737077985344) (lf 3557187619) (lf 3557187619)) (node (lf 14295916691) (lf 1103473179177041956) (lf 14295916691) (lf 14295916691)) (node (lf 17249018097) (lf 999906875724726340) (lf 17249018097) (lf 17249018097))) (node (node (lf 101165338640520) (lf 8633886960198017777692) (lf 101165338640520) (lf 101165338640520)) (node (lf 34638576115739) (lf 8412724220483030745172) (lf 34638576115739) (lf 34638576115739)) (node (lf 123710025195727) (lf 1130512370872401982) (lf 123710025195727) (lf 123710025195727)) (lf 3227943)) (node (node (lf 87046201075363972919820304) (lf 8265042159511796252716) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 97926681079912863791333380) (lf 134699301470216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16711999689) (lf 7453367386077380771848) (lf 16711999689) (lf 16711999689)) (lf 3440987))) (node (node (node (lf 581639) (lf 864790093561856052) (lf 581639) (lf 581639)) (node (lf 164929764360204) (lf 9150422830154240180278) (lf 164929764360204) (lf 164929764360204)) (node (lf 15906480325) (lf 1130512368188047382) (lf 15906480325) (lf 15906480325)) (node (lf 2007219) (lf 855774095059959844) (lf 2007219) (lf 2007219))) (node (node (lf 1187981) (lf 8412526029114077249560) (lf 1187981) (lf 1187981)) (node (lf 1387172460461588500) (lf 8855473088855513284672) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 16376307908) (lf 1103512761596231716) (lf 16376307908) (lf 16376307908)) (lf 3449251)) (node (node (lf 102814874558611) (lf 9150449837458353291292) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405495) (lf 131955623329876) (lf 106115691405495) (lf 106115691405495)) (node (lf 7181475939) (lf 1130534361507938372) (lf 7181475939) (lf 7181475939)) (lf 3424565)) (node (node (lf 55528894341157) (lf 123156845821996) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412634141899923931268) (lf 1130514566271811592) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 199018987479138) (lf 76971719688204) (lf 199018987479138) (lf 199018987479138)) (lf 3457381))) (node (node (node (lf 106507) (lf 12886007872) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 8634031089679745056822) (lf 16040468655) (lf 16040468655)) (node (lf 13893198023) (lf 1130507970409906202) (lf 13893198023) (lf 13893198023)) (node (lf 958517) (lf 999890383050309670) (lf 958517) (lf 958517))) (node (node (lf 29139004465171) (lf 112160387203096) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107957911) (lf 119860189937736) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332377) (lf 137999850078246) (lf 53332287332377) (lf 53332287332377)) (lf 3162383)) (node (node (lf 1279039888305635348) (lf 116558702215196) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115691389105) (lf 9150621011627589025888) (lf 106115691389105) (lf 106115691389105)) (node (lf 13134604253569890156580) (lf 138004682096728) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3408193)) (node (node (lf 8412526040113556504708) (lf 7822257255745224917044) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 1130494775330652172) (lf 1646665) (lf 1646665)) (node (lf 15906676941) (lf 82469277843476) (lf 15906676941) (lf 15906676941)) (lf 3539313))))) (node (node (node (node (node (lf 155653) (lf 3408249) (lf 155653) (lf 155653)) (node (lf 10847144907794593103878) (lf 8633941016587685855284) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1477229061188665412) (lf 1130507969470382092) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 62129856929895) (lf 5905842196) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 80999653353768227677749252) (lf 1117002667811340360) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 8486511180285328752694) (lf 16040452263) (lf 16040452263)) (node (lf 16040845519) (lf 1103492969715548186) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 1071957878195994672) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 116558433779736) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322647) (lf 9150611991234194735176) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287234073) (lf 1130507971886301232) (lf 53332287234073) (lf 53332287234073)) (lf 3326223)) (node (node (lf 10537353356) (lf 8634085118581622439964) (lf 10537353356) (lf 10537353356)) (node (lf 140750441922744) (lf 9150621013826612281444) (lf 140750441922744) (lf 140750441922744)) (node (lf 9003074083391570215076) (lf 630578720528236552) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3195205))) (node (node (node (lf 1335431) (lf 83571943604235) (lf 1335431) (lf 1335431)) (node (lf 1450149) (lf 8265096207105371308084) (lf 1450149) (lf 1450149)) (node (lf 58829979607107) (lf 134701314785300) (lf 58829979607107) (lf 58829979607107)) (node (lf 1076488969238724782) (lf 999881586957287446) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 385041) (lf 1053965467167572064) (lf 385041) (lf 385041)) (node (lf 16174686381) (lf 9150539925943575281722) (lf 16174686381) (lf 16174686381)) (node (lf 1080987069697327304) (lf 134703328296992) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 1153058410315284664) (lf 999907981276201030) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 18143619768341) (lf 136349643374616) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953526453) (lf 9150611993433217990732) (lf 12953526453) (lf 12953526453)) (node (lf 1126021967331868826) (lf 138001998348358) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3490077)) (node (node (lf 12819095703) (lf 8633886968994110799916) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 138000521404464) (lf 1613893) (lf 1613893)) (node (lf 131407143526599) (lf 7231871349203642138632) (lf 131407143526599) (lf 131407143526599)) (lf 3457357))) (node (node (node (lf 9463472261) (lf 864776894657298439) (lf 9463472261) (lf 9463472261)) (node (lf 15772115119) (lf 8486529193584326639668) (lf 15772115119) (lf 15772115119)) (node (lf 1053962173263995074) (lf 138004682096660) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 958547) (lf 107764488110112) (lf 958547) (lf 958547))) (node (node (lf 1695919) (lf 16644104312) (lf 1695919) (lf 1695919)) (node (lf 12148170915) (lf 8634031095177303195712) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 138001058660388) (lf 14698569875) (lf 14698569875)) (lf 17248821441)) (node (node (lf 12349284488) (lf 8633895967397272535068) (lf 12349284488) (lf 12349284488)) (node (lf 12819325083) (lf 8486529211176512684116) (lf 12819325083) (lf 12819325083)) (node (lf 14967070879) (lf 1130525565012131902) (lf 14967070879) (lf 14967070879)) (lf 3440941)) (node (node (lf 6644097059) (lf 8633995055385167888428) (lf 6644097059) (lf 6644097059)) (node (lf 125907840311491) (lf 1130494775062216712) (lf 125907840311491) (lf 125907840311491)) (node (lf 1974501) (lf 675616911396077580) (lf 1974501) (lf 1974501)) (lf 3211615))) (node (node (node (lf 1122313) (lf 1080962874132037643) (lf 1122313) (lf 1122313)) (node (lf 1062946280693858444) (lf 8043681236124437119030) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695823) (lf 1130534358420930582) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 855785095410728998) (lf 2056419) (lf 2056419))) (node (node (lf 1543675923) (lf 8264961083723387158552) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 136352327729216) (lf 1499191) (lf 1499191)) (node (lf 14966907031) (lf 134702523793446) (lf 14966907031) (lf 14966907031)) (lf 3178761)) (node (node (lf 120409073868947) (lf 8412616103305648078876) (lf 120409073868947) (lf 120409073868947)) (node (lf 7084410014100092207262) (lf 126458467762266) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15772459235) (lf 1103503967784779846) (lf 15772459235) (lf 15772459235)) (lf 3522871)) (node (node (lf 12148056227) (lf 9150638997438796218412) (lf 12148056227) (lf 12148056227)) (node (lf 56630151028807) (lf 1130534357481406472) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040943843) (lf 7305604284502109274124) (lf 16040943843) (lf 16040943843)) (lf 3359083)))) (node (node (node (node (lf 155659) (lf 3506553) (lf 155659) (lf 155659)) (node (lf 12282290339) (lf 8043681235024925491252) (lf 12282290339) (lf 12282290339)) (node (lf 110514274869385) (lf 1103492968776024076) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856897071) (lf 104459510726676) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 112710479126669) (lf 13690830859) (lf 112710479126669) (lf 112710479126669)) (node (lf 62126769446959) (lf 9150611981338590085174) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101190345) (lf 1103512760925143066) (lf 15101190345) (lf 15101190345)) (node (lf 1684412239321022518) (lf 8191246178216592326704) (lf 1684412239321022518) (lf 1684412239321022518))) (node (node (lf 83418980840616371656237060) (lf 8855446045267516456984) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9076626847213796245654) (lf 9150639012831959007304) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691900403601361141784) (lf 1130512369932877872) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3162391)) (node (node (lf 2214846487) (lf 8634103132980131954716) (lf 2214846487) (lf 2214846487)) (node (lf 4765294659) (lf 131956697071716) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 675614713043927048) (lf 61029808136231) (lf 61029808136231)) (lf 3227975))) (node (node (node (lf 1597603) (lf 819738698689216523) (lf 1597603) (lf 1597603)) (node (lf 12416589961) (lf 9150539922645040398388) (lf 12416589961) (lf 12416589961)) (node (lf 99740291233317385788735498) (lf 16443179028) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 202317723713584) (lf 828753601236353050) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 647199) (lf 15033171979) (lf 647199) (lf 647199)) (node (lf 12953460881) (lf 8634085135074296856634) (lf 12953460881) (lf 12953460881)) (node (lf 1080987069697294480) (lf 134703730999328) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 3113076) (lf 7305793463174249873470) (lf 3113076) (lf 3113076))) (node (node (lf 48930482233367) (lf 8486276978811053899804) (lf 48930482233367) (lf 48930482233367)) (node (lf 16711622837) (lf 9150639015030982262860) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034767) (lf 16443179096) (lf 53332690034767) (lf 53332690034767)) (lf 3244321)) (node (node (lf 53328528777241) (lf 7822239236948668891180) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042021443) (lf 1103458883646619656) (lf 55531042021443) (lf 55531042021443)) (node (lf 16175128805) (lf 882806691161735176) (lf 16175128805) (lf 16175128805)) (lf 3473749))) (node (node (node (lf 13221601413) (lf 1053928083772227612) (lf 13221601413) (lf 13221601413)) (node (lf 128655344124076) (lf 126455917625396) (lf 128655344124076) (lf 128655344124076)) (node (lf 182524098199620) (lf 1130494776001740822) (lf 182524098199620) (lf 182524098199620)) (node (lf 811091) (lf 104459510726688) (lf 811091) (lf 811091))) (node (node (lf 2214731789) (lf 85772107743256) (lf 2214731789) (lf 2214731789)) (node (lf 12282388627) (lf 119859653066816) (lf 12282388627) (lf 12282388627)) (node (lf 12544308436063486623812) (lf 1103490771363348516) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3195139)) (node (node (lf 50031738724379) (lf 8633913981795782049820) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244535) (lf 8634112170965712289876) (lf 35738356244535) (lf 35738356244535)) (node (lf 193520556818520) (lf 1103492972534120516) (lf 193520556818520) (lf 193520556818520)) (lf 3178801)) (node (node (lf 1368227) (lf 8634031084182186917932) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 138001058430984) (lf 117111478853765) (lf 117111478853765)) (node (lf 2040049) (lf 747674506507747340) (lf 2040049) (lf 2040049)) (lf 3440993))) (node (node (node (lf 9740205143286557491204) (lf 900819990092513334) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7449485359) (lf 109963377180726) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 1130493676758532122) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 101166210547750) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 8855301930079440338968) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 8265096218100487585864) (lf 34638307581975) (lf 34638307581975)) (node (lf 122059885166742) (lf 1103489671985922086) (lf 122059885166742) (lf 122059885166742)) (lf 3293449)) (node (node (lf 981886983818403986) (lf 7822338307344378200092) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 864796144030826654) (lf 136354072559706) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007363) (lf 134703731114058) (lf 15504007363) (lf 15504007363)) (lf 3473723)) (node (node (lf 12148121765) (lf 7379517383576880857140) (lf 12148121765) (lf 12148121765)) (node (lf 12027736546106405347334) (lf 1130485979237498892) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16175177963) (lf 101164465717260) (lf 16175177963) (lf 16175177963)) (lf 3506539)))) (node (node (node (node (lf 548883) (lf 3375485) (lf 548883) (lf 548883)) (node (lf 12416508069) (lf 9150485879449511854132) (lf 12416508069) (lf 12416508069)) (node (lf 1646789) (lf 1130525561656688652) (lf 1646789) (lf 1646789)) (node (lf 132507192090831) (lf 738672808166719510) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 112711552835717) (lf 1080980466318344199) (lf 112711552835717) (lf 112711552835717)) (node (lf 11216124826914795126800) (lf 131953610063926) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 13758963857) (lf 134701314785312) (lf 13758963857) (lf 13758963857)) (node (lf 16577781943) (lf 882809992917844030) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256632912558071889926) (lf 8855464059666025971736) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12416639157) (lf 8634031101774372962380) (lf 12416639157) (lf 12416639157)) (node (lf 50033349713947) (lf 138000521166896) (lf 50033349713947) (lf 50033349713947)) (lf 3293463)) (node (node (lf 4228112411) (lf 8634112140179386712092) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 131956831289446) (lf 13624713411) (lf 13624713411)) (node (lf 16040911075) (lf 675614716802023432) (lf 16040911075) (lf 16040911075)) (lf 3408201))) (node (node (node (lf 1409359877) (lf 1008889888475185176) (lf 1409359877) (lf 1409359877)) (node (lf 828759099600830600) (lf 8634058110177997701172) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 129206375243971) (lf 108859503460372) (lf 129206375243971) (lf 129206375243971)) (node (lf 1974511) (lf 891797394520850458) (lf 1974511) (lf 1974511))) (node (node (lf 1302673) (lf 15301640203) (lf 1302673) (lf 1302673)) (node (lf 1466419) (lf 126456320278586) (lf 1466419) (lf 1466419)) (node (lf 1745107) (lf 138003608223776) (lf 1745107) (lf 1745107)) (node (lf 2105581) (lf 909831584239665214) (lf 2105581) (lf 2105581))) (node (node (lf 48929945329673) (lf 7822230220953321111580) (lf 48929945329673) (lf 48929945329673)) (node (lf 16711622809) (lf 136353133035596) (lf 16711622809) (lf 16711622809)) (node (lf 1576312652513787934) (lf 1103489673596534846) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3227941)) (node (node (lf 53330676293649) (lf 9150449846254446313516) (lf 53330676293649) (lf 53330676293649)) (node (lf 55531042086981) (lf 1130485978969063432) (lf 55531042086981) (lf 55531042086981)) (node (lf 16712081639) (lf 7305766411889671651336) (lf 16712081639) (lf 16712081639)) (lf 3227993))) (node (node (node (lf 73735) (lf 954857684640038919) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 131953475846196) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980237) (lf 1130507970141470742) (lf 13758980237) (lf 13758980237)) (node (lf 2023669) (lf 122052099637280) (lf 2023669) (lf 2023669))) (node (node (lf 3288604689) (lf 9150359763266782461976) (lf 3288604689) (lf 3288604689)) (node (lf 1387172460461703204) (lf 8486529200181396406336) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 134154714497220) (lf 134701180977188) (lf 134154714497220) (lf 134154714497220)) (lf 3293443)) (node (node (lf 85232590957989897410068490) (lf 8412580074508629049372) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96111964126363120197550110) (lf 9150639019429028773972) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 17181712606) (lf 1103503967650562116) (lf 17181712606) (lf 17181712606)) (lf 3309873)) (node (node (lf 1859747) (lf 8486511174787770613804) (lf 1859747) (lf 1859747)) (node (lf 125908377182341) (lf 1103490769484300296) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925227) (lf 882782497342128140) (lf 1925227) (lf 1925227)) (lf 3375461))) (node (node (node (lf 13490069641) (lf 954868679756480523) (lf 13490069641) (lf 13490069641)) (node (lf 1450159) (lf 8265096208204882935862) (lf 1450159) (lf 1450159)) (node (lf 1695943) (lf 1130500273828397082) (lf 1695943) (lf 1695943)) (node (lf 991349) (lf 855775194571587622) (lf 991349) (lf 991349))) (node (node (lf 12013756563) (lf 8265042148516679974936) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 9150539933640156676168) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108007568218308758) (lf 1103492970520854566) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3244301)) (node (node (lf 18143888236557) (lf 8412670146501176623132) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028272) (lf 125359358771296) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 1130534361910591562) (lf 1876069) (lf 1876069)) (lf 3309887)) (node (node (lf 15369412773) (lf 8633895980591412068404) (lf 15369412773) (lf 15369412773)) (node (lf 15503777987) (lf 137998104789004) (lf 15503777987) (lf 15503777987)) (node (lf 16175177957) (lf 999876089399148556) (lf 16175177957) (lf 16175177957)) (lf 3457393)))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 1204357) (lf 1204357)) (node (lf 1450151) (lf 8633995059783214399540) (lf 1450151) (lf 1450151)) (node (lf 1663051) (lf 137999044263956) (lf 1663051) (lf 1663051)) (node (lf 1080995317913796782) (lf 101165136805910) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 918828891648401540) (lf 14227767307) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16174686383) (lf 109963645616186) (lf 16174686383) (lf 16174686383)) (node (lf 16175079625) (lf 16443179040) (lf 16175079625) (lf 16175079625)) (node (lf 206716307161204) (lf 999903583229689918) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12282175639) (lf 9150638986443679940632) (lf 12282175639) (lf 12282175639)) (node (lf 106115288719513) (lf 119860458373196) (lf 106115288719513) (lf 106115288719513)) (node (lf 122610245066907) (lf 1130534360165761072) (lf 122610245066907) (lf 122610245066907)) (lf 3244315)) (node (node (lf 6375858207) (lf 9150666010240467468316) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 136355146301546) (lf 15235342531) (lf 15235342531)) (node (lf 16040911047) (lf 882780298318970888) (lf 16040911047) (lf 16040911047)) (lf 3195211))) (node (node (node (lf 2483134469) (lf 10201653272) (lf 2483134469) (lf 2483134469)) (node (lf 15772000419) (lf 8486511179185817124916) (lf 15772000419) (lf 15772000419)) (node (lf 129207314768067) (lf 138002265882644) (lf 129207314768067) (lf 129207314768067)) (node (lf 2105585) (lf 891803990382395424) (lf 2105585) (lf 2105585))) (node (node (lf 1433735) (lf 15704580202) (lf 1433735) (lf 1433735)) (node (lf 3557187603) (lf 9150503900445091135552) (lf 3557187603) (lf 3557187603)) (node (lf 1794259) (lf 1130494776941264932) (lf 1794259) (lf 1794259)) (node (lf 17249018081) (lf 999910174259609674) (lf 17249018081) (lf 17249018081))) (node (node (lf 10268885128) (lf 9150395794262824747036) (lf 10268885128) (lf 10268885128)) (node (lf 172627486793778) (lf 8486511196778003169364) (lf 172627486793778) (lf 172627486793778)) (node (lf 123710025195679) (lf 1103492972131467326) (lf 123710025195679) (lf 123710025195679)) (lf 3260711)) (node (node (lf 87046201075363972919787536) (lf 8633977040986658373676) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 97926681115941660810297348) (lf 137997836353544) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2040039) (lf 882780299661443080) (lf 2040039) (lf 2040039)) (lf 3473755))) (node (node (node (lf 1122439) (lf 864790088797028363) (lf 1122439) (lf 1122439)) (node (lf 11879686309) (lf 102266795671606) (lf 11879686309) (lf 11879686309)) (node (lf 13758931085) (lf 1130514567211335702) (lf 13758931085) (lf 13758931085)) (node (lf 2056439) (lf 891802892078989348) (lf 2056439) (lf 2056439))) (node (node (lf 11879456905) (lf 8486313005409049673752) (lf 11879456905) (lf 11879456905)) (node (lf 1098979476296319140) (lf 126456722931776) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14967005383) (lf 1130534359360454692) (lf 14967005383) (lf 14967005383)) (lf 3482023)) (node (node (lf 120407060603027) (lf 105563585773596) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691405487) (lf 136353669906516) (lf 106115691405487) (lf 106115691405487)) (node (lf 6778806339) (lf 1103492972668338246) (lf 6778806339) (lf 6778806339)) (lf 3473717)) (node (node (lf 10773132750418740527108) (lf 8634103141776224976940) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412670170696942895236) (lf 134699301928968) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 199018987479114) (lf 999876089398591500) (lf 199018987479114) (lf 199018987479114)) (lf 3506533))) (node (node (node (lf 221195) (lf 12885426187) (lf 221195) (lf 221195)) (node (lf 1433767) (lf 9150539923744552026166) (lf 1433767) (lf 1433767)) (node (lf 14966972619) (lf 1103489671180615706) (lf 14966972619) (lf 14966972619)) (node (lf 2040053) (lf 1071947978161979430) (lf 2040053) (lf 2040053))) (node (node (lf 46732801122323) (lf 8265096191712208519192) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015777091751) (lf 8412724213885960978504) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426865737) (lf 1130525563401519142) (lf 66526426865737) (lf 66526426865737)) (lf 3211535)) (node (node (lf 1279039888305635340) (lf 8634058096983858167836) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 141300197744825) (lf 126458870415456) (lf 141300197744825) (lf 141300197744825)) (node (lf 1603345245796859940) (lf 1130534363252768862) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3506497)) (node (node (lf 1368103) (lf 8264979113515059462196) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 1103478675124649996) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676909) (lf 855768595756695572) (lf 15906676909) (lf 15906676909)) (lf 3359091))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 286725) (lf 286725)) (node (lf 10847144912192639614982) (lf 9150449850652492824628) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1477229061188648968) (lf 1103489670241091596) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 62129856929871) (lf 101166210138132) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 81000833945388945089052676) (lf 13422878792) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 8634085132875273601078) (lf 16040583343) (lf 16040583343)) (node (lf 13893214409) (lf 1130514567479771162) (lf 13893214409) (lf 13893214409)) (node (lf 8121147495) (lf 7231979457584931782704) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801122309) (lf 9150566928849641881624) (lf 46732801122309) (lf 46732801122309)) (node (lf 7010591510958326464662) (lf 125357748158536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769369) (lf 1103489672657010736) (lf 66526963769369) (lf 66526963769369)) (lf 3178773)) (node (node (lf 1286284) (lf 8855446047466539712540) (lf 1286284) (lf 1286284)) (node (lf 140750441922736) (lf 126459138850916) (lf 140750441922736) (lf 140750441922736)) (node (lf 1892455) (lf 675614712372822024) (lf 1892455) (lf 1892455)) (lf 3227973))) (node (node (node (lf 1597575) (lf 112159246352395) (lf 1597575) (lf 1597575)) (node (lf 12416491657) (lf 8412670159695316156468) (lf 12416491657) (lf 12416491657)) (node (lf 99739700883462732043010058) (lf 137999849668628) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974385) (lf 1071939182068957206) (lf 1974385) (lf 1974385))) (node (node (lf 647185) (lf 1080987063388209163) (lf 647185) (lf 647185)) (node (lf 106114751766673) (lf 116560715481146) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008919579920498832) (lf 108859503460384) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2056427) (lf 111063023157322) (lf 2056427) (lf 2056427))) (node (node (lf 13745439023113) (lf 7379472334386467536924) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288703129) (lf 125358016593996) (lf 106115288703129) (lf 106115288703129)) (node (lf 1126021967331803290) (lf 134703731900490) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3522845)) (node (node (lf 14966579351) (lf 9150395803058917769260) (lf 14966579351) (lf 14966579351)) (node (lf 46734143692867) (lf 138001997799494) (lf 46734143692867) (lf 46734143692867)) (node (lf 135805726941383) (lf 747672310840082440) (lf 135805726941383) (lf 135805726941383)) (lf 3490125))) (node (node (node (lf 11074084997) (lf 864776894657298443) (lf 11074084997) (lf 11074084997)) (node (lf 15772115107) (lf 8634103146174271488052) (lf 15772115107) (lf 15772115107)) (node (lf 1053962173398212802) (lf 1130488178931875862) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 974947) (lf 108863999754272) (lf 974947) (lf 974947))) (node (node (lf 927837191354318982) (lf 16643981323) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12148170899) (lf 9150539929242110165056) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 1103486373316771876) (lf 1744981) (lf 1744981)) (lf 1157561459784024256)) (node (node (lf 1269787) (lf 100066027552796) (lf 1269787) (lf 1269787)) (node (lf 12550824091) (lf 8634103163766457532500) (lf 12550824091) (lf 12550824091)) (node (lf 1008928926708908190) (lf 1130534361105285182) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3457325)) (node (node (lf 1351843) (lf 112161729380396) (lf 1351843) (lf 1351843)) (node (lf 125908377182403) (lf 1103478674856214536) (lf 125908377182403) (lf 125908377182403)) (node (lf 2040037) (lf 693631310173995020) (lf 2040037) (lf 2040037)) (lf 3277151))) (node (node (node (lf 9739988966106397196292) (lf 12080701492) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1433647) (lf 8265042165009354391606) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 134700509429786) (lf 5302214727) (lf 5302214727)) (node (lf 2056403) (lf 882806693175001126) (lf 2056403) (lf 2056403))) (node (node (lf 1812111379) (lf 100065759117336) (lf 1812111379) (lf 1812111379)) (node (lf 34638307680295) (lf 8633995070778330677320) (lf 34638307680295) (lf 34638307680295)) (node (lf 16577716375) (lf 138001058676774) (lf 16577716375) (lf 16577716375)) (lf 3211529)) (node (node (lf 837756402579759250) (lf 8633977032190565351452) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 864796144299327662) (lf 9150639022727563657306) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15369789635) (lf 1130525565549002822) (lf 15369789635) (lf 15369789635)) (lf 3359035)) (node (node (lf 15369281699) (lf 128654404042796) (lf 15369281699) (lf 15369281699)) (node (lf 12027628456416746422278) (lf 76973665845260) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16040943819) (lf 855760899175350284) (lf 16040943819) (lf 16040943819)) (lf 3391851)))) (node (node (node (node (lf 286731) (lf 3539321) (lf 286731) (lf 286731)) (node (lf 12282355879) (lf 8265042163909842763828) (lf 12282355879) (lf 12282355879)) (node (lf 1646791) (lf 1130514566540247052) (lf 1646791) (lf 1646791)) (node (lf 61030076833871) (lf 101165136347158) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 112711552868493) (lf 1008922873824018516) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416605713) (lf 125356540198966) (lf 35737416605713) (lf 35737416605713)) (node (lf 16175079631) (lf 1130534358689366042) (lf 16175079631) (lf 16175079631)) (node (lf 2040055) (lf 909823887658270768) (lf 2040055) (lf 2040055))) (node (node (lf 1237015) (lf 9150593950447406153752) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 128656283091016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 1103492971191943216) (lf 1794139) (lf 1794139)) (lf 3211543)) (node (node (lf 4228128799) (lf 8855464061865049227292) (lf 4228128799) (lf 4228128799)) (node (lf 5033730115) (lf 136354743648356) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219110) (lf 828744803935240200) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3260743))) (node (node (node (lf 873787397950718084) (lf 900803497418096664) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1515697) (lf 116560312827956) (lf 1515697) (lf 1515697)) (node (lf 120410416455883) (lf 134702925594644) (lf 120410416455883) (lf 120410416455883)) (node (lf 24696987696) (lf 855785094605422618) (lf 24696987696) (lf 24696987696))) (node (node (lf 647215) (lf 1080989262411497483) (lf 647215) (lf 647215)) (node (lf 16174817457) (lf 123157785346106) (lf 16174817457) (lf 16174817457)) (node (lf 1080987069563076752) (lf 138002265882656) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 2105595) (lf 882809986475393086) (lf 2105595) (lf 2105595))) (node (node (lf 48929945346057) (lf 8633850931400998748188) (lf 48929945346057) (lf 48929945346057)) (node (lf 136901614280857) (lf 128656551526476) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332690034719) (lf 138003608961118) (lf 53332690034719) (lf 53332690034719)) (lf 3277089)) (node (node (lf 53330676293661) (lf 8633895976193365557292) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734412161093) (lf 1130480481410842632) (lf 46734412161093) (lf 46734412161093)) (node (lf 16711999717) (lf 101164197281800) (lf 16711999717) (lf 16711999717)) (lf 3490133))) (node (node (node (lf 13221798021) (lf 10470088732) (lf 13221798021) (lf 13221798021)) (node (lf 128655344107682) (lf 9150639001836842729524) (lf 128655344107682) (lf 128655344107682)) (node (lf 182524098199564) (lf 1130500273559961622) (lf 182524098199564) (lf 182524098199564)) (node (lf 811059) (lf 891820483057057824) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 7379472332187444281368) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 8486511185782886891584) (lf 12550824099) (lf 12550824099)) (node (lf 12544308436063486623764) (lf 1130512369127571492) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3227907)) (node (node (lf 50031738740763) (lf 9150422815860589019164) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244527) (lf 8855473099850629562452) (lf 35738356244527) (lf 35738356244527)) (node (lf 193520556818464) (lf 1130514570298343492) (lf 193520556818464) (lf 193520556818464)) (lf 3211569)) (node (node (lf 12013854883) (lf 9150539918246993887276) (lf 12013854883) (lf 12013854883)) (node (lf 125907571875973) (lf 1103486371437723656) (lf 125907571875973) (lf 125907571875973)) (node (lf 1974473) (lf 792710503452540940) (lf 1974473) (lf 1974473)) (lf 3490145))) (node (node (node (lf 9740205143287027277830) (lf 12214255627) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4228243495) (lf 8486421108292781178934) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 1103473178505953306) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 999900283486847014) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 9150449835259330035736) (lf 10403111059) (lf 10403111059)) (node (lf 65425170161703) (lf 8412670170690432434248) (lf 65425170161703) (lf 65425170161703)) (node (lf 135254830104726) (lf 1130511269750145062) (lf 135254830104726) (lf 135254830104726)) (lf 3326217)) (node (node (lf 981886983952621714) (lf 8412634117704157593628) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 860289795624386718) (lf 8486529217773582450784) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15772442819) (lf 138002265997386) (lf 15772442819) (lf 15772442819)) (lf 3506491)) (node (node (lf 11611185285) (lf 7527091336166825705524) (lf 11611185285) (lf 11611185285)) (node (lf 12027736546106338197510) (lf 1103466580496564236) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726117) (lf 855760900920426508) (lf 15906726117) (lf 15906726117)) (lf 3285391)))) (node (node (node (node (lf 548899) (lf 3391869) (lf 548899) (lf 548899)) (node (lf 1368229) (lf 109963242962996) (lf 1368229) (lf 1368229)) (node (lf 13490495625) (lf 1103512759985618956) (lf 13490495625) (lf 13490495625)) (node (lf 132507192090799) (lf 828753600967917590) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112711552966797) (lf 1080980467862077524) (lf 112711552966797) (lf 112711552966797)) (node (lf 11216124835161333678096) (lf 136351656640566) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16175079629) (lf 137999849668640) (lf 16175079629) (lf 16175079629)) (node (lf 2023607) (lf 891817192172601406) (lf 2023607) (lf 2023607))) (node (node (lf 10256632915856673923078) (lf 9150611964845915668504) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 101717107974297) (lf 9150539935839179931724) (lf 101717107974297) (lf 101717107974297)) (node (lf 1558297154224275530) (lf 1103503966308384816) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3326231)) (node (node (lf 6375596059) (lf 126454307012636) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 136354877866086) (lf 14161584323) (lf 14161584323)) (node (lf 15504007367) (lf 7231817306008113594376) (lf 15504007367) (lf 15504007367)) (lf 3424585))) (node (node (node (lf 2483101701) (lf 1026904284635267083) (lf 2483101701) (lf 2483101701)) (node (lf 12550791341) (lf 9150566944242804670516) (lf 12550791341) (lf 12550791341)) (node (lf 129207314784459) (lf 134703462531092) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194289) (lf 909811793030365210) (lf 16175194289) (lf 16175194289))) (node (node (lf 1433745) (lf 15436144742) (lf 1433745) (lf 1433745)) (node (lf 3691421747) (lf 128655343566906) (lf 3691421747) (lf 3691421747)) (node (lf 14698586323) (lf 134706147213344) (lf 14698586323) (lf 14698586323)) (node (lf 2007277) (lf 891820484265033796) (lf 2007277) (lf 2007277))) (node (node (lf 48930482233353) (lf 8412526031313100505116) (lf 48930482233353) (lf 48930482233353)) (node (lf 9150449853405433594008) (lf 8634058127770183745620) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1576312102422429726) (lf 1130511271360757822) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3162407)) (node (node (lf 87045020344130017658339344) (lf 105564659515436) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55531042021381) (lf 1103466580228128776) (lf 55531042021381) (lf 55531042021381)) (node (lf 16175128777) (lf 855758701897170952) (lf 16175128777) (lf 16175128777)) (lf 3277145))) (node (node (node (lf 188423) (lf 1053936877918584843) (lf 188423) (lf 188423)) (node (lf 164929965760548) (lf 136351522422836) (lf 164929965760548) (lf 164929965760548)) (node (lf 112713566560397) (lf 1103489670912180246) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 828753601907441700) (lf 2007267) (lf 2007267))) (node (node (lf 9731940489) (lf 94568200896536) (lf 9731940489) (lf 9731940489)) (node (lf 1387172460461703188) (lf 9150611986836148224064) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16376307922) (lf 1103503965503078436) (lf 16376307922) (lf 16376307922)) (lf 3318163)) (node (node (lf 102815008792731) (lf 8633941003393546321948) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732417495893935505438) (lf 128657088397396) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1859683) (lf 1130525565414785092) (lf 1859683) (lf 1859683)) (lf 3375413)) (node (node (lf 1351717) (lf 8634085127377715462188) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 1130512367248523272) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61030076801099) (lf 891789696731086860) (lf 61030076801099) (lf 61030076801099)) (lf 3391845))) (node (node (node (lf 13490135177) (lf 981890277923356679) (lf 13490135177) (lf 13490135177)) (node (lf 11879702695) (lf 8412670160794827784246) (lf 11879702695) (lf 11879702695)) (node (lf 1827023) (lf 134702523695130) (lf 1827023) (lf 1827023)) (node (lf 958565) (lf 891803991590617126) (lf 958565) (lf 958565))) (node (node (lf 14161240211) (lf 9150485864056349065240) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503480342) (lf 116561655005256) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332287332425) (lf 1130514568285077542) (lf 53332287332425) (lf 53332287332425)) (lf 3260685)) (node (node (lf 15944730714125) (lf 8634031075386093895708) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028256) (lf 8634112177562782056544) (lf 175926223028256) (lf 175926223028256)) (node (lf 1603345245797105732) (lf 134705073340504) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3350935)) (node (node (lf 125905692565637) (lf 100067638165556) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503843527) (lf 1130493675819008012) (lf 15503843527) (lf 15503843527)) (node (lf 16175177933) (lf 82465519747092) (lf 16175177933) (lf 16175177933)) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 1335429) (lf 1335429)) (node (lf 12416508041) (lf 9150503893848021368884) (lf 12416508041) (lf 12416508041)) (node (lf 50032947060803) (lf 16441933844) (lf 50032947060803) (lf 50032947060803)) (node (lf 8855513644349823500462) (lf 882787996242837526) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 918828892453732493) (lf 14630838362) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 132504104607919) (lf 112162668904506) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101141137) (lf 16845832224) (lf 15101141137) (lf 15101141137)) (node (lf 1693419988264583256) (lf 1071961177267748926) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12282159251) (lf 128653061865496) (lf 12282159251) (lf 12282159251)) (node (lf 12416639129) (lf 8634085144969901506636) (lf 12416639129) (lf 12416639129)) (node (lf 122610245001371) (lf 138001461477438) (lf 122610245001371) (lf 122610245001371)) (lf 3277083)) (node (node (lf 10671579287) (lf 131951865233436) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 136355548954736) (lf 14161633475) (lf 14161633475)) (node (lf 16040911015) (lf 891787497707929608) (lf 16040911015) (lf 16040911015)) (lf 3293515))) (node (node (node (lf 2483200005) (lf 10200743947) (lf 2483200005) (lf 2483200005)) (node (lf 15772115117) (lf 8634085131775761973300) (lf 15772115117) (lf 15772115117)) (node (lf 981897982156300482) (lf 16442392596) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1974449) (lf 101166881308704) (lf 1974449) (lf 1974449))) (node (node (lf 1695879) (lf 15704342539) (lf 1695879) (lf 1695879)) (node (lf 3959873587) (lf 112163071557696) (lf 3959873587) (lf 3959873587)) (node (lf 1728707) (lf 1103478676735262756) (lf 1728707) (lf 1728707)) (node (lf 17249018049) (lf 1071967769371279434) (lf 17249018049) (lf 17249018049))) (node (node (lf 12349284502) (lf 98966515908636) (lf 12349284502) (lf 12349284502)) (node (lf 1414164371814629402) (lf 8634085149367948017748) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101321423) (lf 1130514569895690302) (lf 15101321423) (lf 15101321423)) (lf 3309863)) (node (node (lf 1335331) (lf 9150485875051465343020) (lf 1335331) (lf 1335331)) (node (lf 112713432342723) (lf 1103472077786349576) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892553) (lf 8781532959386884407304) (lf 1892553) (lf 1892553)) (lf 3490139))) (node (node (node (lf 1237127) (lf 900818890580885556) (lf 1237127) (lf 1237127)) (node (lf 11879686285) (lf 8412580088802280210486) (lf 11879686285) (lf 11879686285)) (node (lf 15906480269) (lf 134700241453078) (lf 15906480269) (lf 15906480269)) (node (lf 2023651) (lf 999889283538681892) (lf 2023651) (lf 2023651))) (node (node (lf 1187977) (lf 9150395792063801491480) (lf 1187977) (lf 1187977)) (node (lf 134152768102578) (lf 9150639008433912496192) (lf 134152768102578) (lf 134152768102578)) (node (lf 14967005335) (lf 1103478676869480486) (lf 14967005335) (lf 14967005335)) (lf 3514795)) (node (node (lf 120409073885339) (lf 7822320292945868685340) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405471) (lf 9150593986731289870426) (lf 106115691405471) (lf 106115691405471)) (node (lf 7181492323) (lf 1130514570432561222) (lf 7181492323) (lf 7181492323)) (lf 3522869)) (node (node (lf 10773348923200854310916) (lf 9150611975841031946284) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172895966150788) (lf 137997836812296) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 199018786078794) (lf 1071933684510261260) (lf 199018786078794) (lf 199018786078794)) (lf 3539301))) (node (node (node (lf 614411) (lf 954873077803057159) (lf 614411) (lf 614411)) (node (lf 1564847) (lf 116560447045686) (lf 1564847) (lf 1564847)) (node (lf 16040714443) (lf 1130511268944838682) (lf 16040714443) (lf 16040714443)) (node (lf 2007269) (lf 882806693846089776) (lf 2007269) (lf 2007269))) (node (node (lf 29139004497941) (lf 8412670144302153367576) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015777091735) (lf 8634085142770878251080) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972287513) (lf 1130534359494672422) (lf 48933972287513) (lf 48933972287513)) (lf 3244303)) (node (node (lf 1279038238836817932) (lf 119857237147676) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 141300197744817) (lf 9150639026026098540640) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789637) (lf 630578715964833800) (lf 15369789637) (lf 15369789637)) (lf 3522881)) (node (node (lf 30239724199971) (lf 8412553066105004310580) (lf 30239724199971) (lf 30239724199971)) (node (lf 40136939708425) (lf 1130500272888872972) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906480301) (lf 12348293140) (lf 15906480301) (lf 15906480301)) (lf 3162487))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 548869) (lf 548869)) (node (lf 10847144912193109417990) (lf 105565196386356) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13490512069) (lf 1103490769752735756) (lf 13490512069) (lf 13490512069)) (node (lf 62129856929839) (lf 104465953177620) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 81000834017446539126980612) (lf 13422362635) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 9150593966940080570422) (lf 1450033) (lf 1450033)) (node (lf 15101190349) (lf 137999044771866) (lf 15101190349) (lf 15101190349)) (node (lf 8121147447) (lf 855780692129726512) (lf 8121147447) (lf 8121147447))) (node (node (lf 83417800140907063963435012) (lf 119856968712216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361651925158) (lf 9150620998433449492552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426767385) (lf 1130511270421233712) (lf 66526426767385) (lf 66526426767385)) (lf 3195157)) (node (node (lf 1302559) (lf 123155772080156) (lf 1302559) (lf 1302559)) (node (lf 140750441873584) (lf 9150639028225121796196) (lf 140750441873584) (lf 140750441873584)) (node (lf 61029808365607) (lf 74768938336264) (lf 61029808365607) (lf 61029808365607)) (lf 3162439))) (node (node (node (lf 1335443) (lf 1105931) (lf 1335443) (lf 1335443)) (node (lf 1515685) (lf 8486457135990288580660) (lf 1515685) (lf 1515685)) (node (lf 99740291179273090748661770) (lf 134701985955860) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 24696987758) (lf 855768595756744730) (lf 24696987758) (lf 24696987758))) (node (node (lf 253963) (lf 1117015861950873696) (lf 253963) (lf 253963)) (node (lf 132504104607917) (lf 8634058113476532584506) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080977173958426768) (lf 134703462531104) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 2056411) (lf 122058139484248) (lf 2056411) (lf 2056411))) (node (node (lf 48929945346069) (lf 7822194192156302082076) (lf 48929945346069) (lf 48929945346069)) (node (lf 136902151184565) (lf 9150621000632472748108) (lf 136902151184565) (lf 136902151184565)) (node (lf 1126020317460381850) (lf 138002266783818) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3178785)) (node (node (lf 14966841503) (lf 98967589650476) (lf 14966841503) (lf 14966841503)) (node (lf 46734412128323) (lf 138002266234954) (lf 46734412128323) (lf 46734412128323)) (node (lf 131407143297191) (lf 792708307113869320) (lf 131407143297191) (lf 131407143297191)) (lf 3391829))) (node (node (node (lf 13221568645) (lf 1008892087498440732) (lf 13221568645) (lf 13221568645)) (node (lf 102266259734690) (lf 9150611980239078457396) (lf 102266259734690) (lf 102266259734690)) (node (lf 1679437) (lf 137998775877654) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 12348751904) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 8855139800492854706200) (lf 1187857) (lf 1187857)) (node (lf 12550856883) (lf 116561118134336) (lf 12550856883) (lf 12550856883)) (node (lf 48933972369477) (lf 1130507971080994852) (lf 48933972369477) (lf 48933972369477)) (lf 3162371)) (node (node (lf 50029859676187) (lf 8264979100320919928860) (lf 50029859676187) (lf 50029859676187)) (node (lf 1126004372998078618) (lf 9150611997831264501844) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843297) (lf 1103490773510832196) (lf 1843297) (lf 1843297)) (lf 3506477)) (node (node (lf 12013838499) (lf 8265096202707324796972) (lf 12013838499) (lf 12013838499)) (node (lf 117111747322053) (lf 1130500272620437512) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876169) (lf 76967961591820) (lf 1876169) (lf 1876169)) (lf 3318163))) (node (node (node (lf 79791760533807327459983364) (lf 12080021515) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719399) (lf 8633977046484216512566) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 137999044313114) (lf 6375989323) (lf 6375989323)) (node (lf 2056371) (lf 891813892429758502) (lf 2056371) (lf 2056371))) (node (node (lf 3422724115) (lf 9150422813661565763608) (lf 3422724115) (lf 3422724115)) (node (lf 34638307680279) (lf 9150503904843137646664) (lf 34638307680279) (lf 34638307680279)) (node (lf 16577519767) (lf 1103486373450989606) (lf 16577519767) (lf 16577519767)) (lf 3227913)) (node (node (lf 981871590655615122) (lf 9150485866255372320796) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 864796144299327646) (lf 128657491050586) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15369789603) (lf 1103512763877933126) (lf 15369789603) (lf 15369789603)) (lf 3391803)) (node (node (lf 99517413499043) (lf 131952938975276) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217785703672605851654) (lf 134699569807372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772442827) (lf 891789696731185164) (lf 15772442827) (lf 15772442827)) (lf 3441003)))) (node (node (node (node (lf 548875) (lf 3187075) (lf 548875) (lf 548875)) (node (lf 15503646887) (lf 8412616116499787612212) (lf 15503646887) (lf 15503646887)) (node (lf 13490512009) (lf 134699570364428) (lf 13490512009) (lf 13490512009)) (node (lf 13503516619794991923246) (lf 891795194289324054) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 95118293049477) (lf 1026937272333533268) (lf 95118293049477) (lf 95118293049477)) (node (lf 62126769446957) (lf 126456051843126) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101173961) (lf 134701180551200) (lf 15101173961) (lf 15101173961)) (node (lf 16712130743) (lf 999895880608448560) (lf 16712130743) (lf 16712130743))) (node (node (lf 84022336846697872777953286) (lf 123155503644696) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653868811560468630) (lf 131954818023496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909905947) (lf 1130514568956166192) (lf 52232909905947) (lf 52232909905947)) (lf 3227927)) (node (node (lf 6375612447) (lf 9150611967044938924060) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 9150639029324633423974) (lf 5033746499) (lf 5033746499)) (node (lf 13208364209366475784230) (lf 7231799291609604079624) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3293511))) (node (node (node (lf 1089541) (lf 918817895927611416) (lf 1089541) (lf 1089541)) (node (lf 1450121) (lf 8412697181293080428596) (lf 1450121) (lf 1450121)) (node (lf 129206509478091) (lf 138001460477972) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194349) (lf 7305793443383040573466) (lf 16175194349) (lf 16175194349))) (node (node (lf 81605370723245044590002182) (lf 15301640199) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132504104607889) (lf 9150611983537613340730) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728595) (lf 16442392608) (lf 1728595) (lf 1728595)) (node (lf 2056429) (lf 891817185730150462) (lf 2056429) (lf 2056429))) (node (node (lf 18143619751945) (lf 9150359765465805717532) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526425) (lf 9150666036628746534988) (lf 12953526425) (lf 12953526425)) (node (lf 12913153249393756454942) (lf 134706147819630) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3178789)) (node (node (lf 35736342700049) (lf 100067101294636) (lf 35736342700049) (lf 35736342700049)) (node (lf 55530505183301) (lf 134699301371912) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504023753) (lf 1071957875511640072) (lf 15504023753) (lf 15504023753)) (lf 3539285))) (node (node (node (lf 882795696314450053) (lf 10469212171) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 128655344124066) (lf 128654940913716) (lf 128655344124066) (lf 128655344124066)) (node (lf 1495237412451287052) (lf 134702523662358) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 679987) (lf 909835981346619424) (lf 679987) (lf 679987))) (node (node (lf 2214731785) (lf 7822194189957278826520) (lf 2214731785) (lf 2214731785)) (node (lf 12550824083) (lf 8855446067257749012544) (lf 12550824083) (lf 12550824083)) (node (lf 12544308434414017740820) (lf 1103492970386636836) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3252619)) (node (node (lf 85231410240267290920763402) (lf 102265050841116) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356211759) (lf 9150621005030519259220) (lf 35738356211759) (lf 35738356211759)) (node (lf 193520556769312) (lf 134703328460868) (lf 193520556769312) (lf 193520556769312)) (lf 3244337)) (node (node (lf 15235080355) (lf 116559775957036) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289221) (lf 1130507969201946632) (lf 117111747289221) (lf 117111747289221)) (node (lf 2040009) (lf 101164465160204) (lf 2040009) (lf 2040009)) (lf 3514795))) (node (node (node (lf 10268778629) (lf 12482723851) (lf 10268778629) (lf 10268778629)) (node (lf 7449468967) (lf 9150503894947532996662) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 1130494776270176282) (lf 7449862223) (lf 7449862223)) (node (lf 9224480056518695862450) (lf 1071957877524906022) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013723795) (lf 105563317338136) (lf 12013723795) (lf 12013723795)) (node (lf 65425170161687) (lf 8634031099575349706824) (lf 65425170161687) (lf 65425170161687)) (node (lf 135254024700054) (lf 1103490771497566246) (lf 135254024700054) (lf 135254024700054)) (lf 3178765)) (node (node (lf 1286173) (lf 8633995046589074866204) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 8634103170363527299168) (lf 1581121) (lf 1581121)) (node (lf 15772442787) (lf 1130525565817438282) (lf 15772442787) (lf 15772442787)) (lf 3522875)) (node (node (lf 15369347237) (lf 7822239241346715402292) (lf 15369347237) (lf 15369347237)) (node (lf 13490512067) (lf 1130488178260787212) (lf 13490512067) (lf 13490512067)) (node (lf 15906726093) (lf 7305793435686459179020) (lf 15906726093) (lf 15906726093)) (lf 3309935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589991) (lf 7822338320538517733428) (lf 12416589991) (lf 12416589991)) (node (lf 13490495625) (lf 1130534357749841932) (lf 13490495625) (lf 13490495625)) (node (lf 131407411994831) (lf 747680007421476886) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 774704907479523460) (lf 1117009264881107028) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879702701) (lf 8633941019886220738618) (lf 11879702701) (lf 11879702701)) (node (lf 15101173905) (lf 134701985955872) (lf 15101173905) (lf 15101173905)) (node (lf 2039929) (lf 909831590682116158) (lf 2039929) (lf 2039929))) (node (node (lf 10256632915856606773254) (lf 125354526933016) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136901614297269) (lf 116561923440716) (lf 136901614297269) (lf 136901614297269)) (node (lf 1558297154224275482) (lf 1130525564072607792) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162395)) (node (node (lf 4228112407) (lf 9150638988642703196188) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 9150666053121420951658) (lf 15235326147) (lf 15235326147)) (node (lf 15504007335) (lf 7305604282303086018568) (lf 15504007335) (lf 15504007335)) (lf 3490121))) (node (node (node (lf 4630585349) (lf 1035911486239457304) (lf 4630585349) (lf 4630585349)) (node (lf 15772016813) (lf 119858847760436) (lf 15772016813) (lf 15772016813)) (node (lf 129206509461699) (lf 138001997414420) (lf 129206509461699) (lf 129206509461699)) (node (lf 1974509) (lf 891802890870751264) (lf 1974509) (lf 1974509))) (node (node (lf 1695889) (lf 15435874315) (lf 1695889) (lf 1695889)) (node (lf 3959857203) (lf 136351925076026) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 138004682096672) (lf 14295916739) (lf 14295916739)) (node (lf 140754267570412) (lf 909834882774548548) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 101715094462601) (lf 8486313007608072929308) (lf 101715094462601) (lf 101715094462601)) (node (lf 1531963) (lf 119860995244116) (lf 1531963) (lf 1531963)) (node (lf 15101321435) (lf 1103490773108179006) (lf 15101321435) (lf 15101321435)) (lf 3211559)) (node (node (lf 87046200935750735069642768) (lf 7822320301741961707564) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 97926090784102505085681668) (lf 1130488177992351752) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1974503) (lf 7305793433487435923464) (lf 1974503) (lf 1974503)) (lf 3359067))) (node (node (node (lf 319495) (lf 11543085067) (lf 319495) (lf 319495)) (node (lf 164929965760524) (lf 8633913996089433210934) (lf 164929965760524) (lf 164929965760524)) (node (lf 130305886871693) (lf 1103490770423824406) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007251) (lf 7231979450987862016036) (lf 2007251) (lf 2007251))) (node (node (lf 11879456909) (lf 7379508360984463310872) (lf 11879456909) (lf 11879456909)) (node (lf 11363716796102272647188) (lf 125357211287616) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 134154714497220) (lf 1130525563267301412) (lf 134154714497220) (lf 134154714497220)) (lf 3416479)) (node (node (lf 120407194837147) (lf 8855301932278463594524) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732412989545260630046) (lf 9150666041026793046100) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6913040483) (lf 1103512763743715396) (lf 6913040483) (lf 6913040483)) (lf 3391797)) (node (node (lf 29140078338083) (lf 9150593961442522431532) (lf 29140078338083) (lf 29140078338083)) (node (lf 7822338331541218279556) (lf 1103492968507588616) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1630363545429098570) (lf 909804095509004300) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3424613))) (node (node (node (lf 7379382255801213173892) (lf 12885426183) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12819243183) (lf 8486457137089800208438) (lf 12819243183) (lf 12819243183)) (node (lf 1958095) (lf 138001058578458) (lf 1958095) (lf 1958095)) (node (lf 958549) (lf 8191246172719034187814) (lf 958549) (lf 958549))) (node (node (lf 945853788618670227) (lf 109961363914776) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 101717107957927) (lf 9150566955237920948296) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 134701315194918) (lf 66526963769429) (lf 66526963769429)) (lf 3293453)) (node (node (lf 18143888187405) (lf 9150539909450900865052) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926222913568) (lf 8855473106447699329120) (lf 175926222913568) (lf 175926222913568)) (node (lf 1603345245797105700) (lf 134706147213400) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3375425)) (node (node (lf 125906229436549) (lf 7527109350565335220276) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486430125394151096454) (lf 1103473177566429196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177901) (lf 101165136265236) (lf 16175177901) (lf 16175177901)) (lf 3506545)))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1597573) (lf 1597573)) (node (lf 1515687) (lf 112162266251316) (lf 1515687) (lf 1515687)) (node (lf 58829979623499) (lf 16844587028) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080995317913600174) (lf 891795195497594902) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 918828892453707908) (lf 14630469643) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12953460909) (lf 8265096210403906191418) (lf 12953460909) (lf 12953460909)) (node (lf 16174882961) (lf 134702925594656) (lf 16174882961) (lf 16174882961)) (node (lf 206716307144792) (lf 107764488273988) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 6715326495144419672198) (lf 9150666008041444212760) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16711622839) (lf 123158993305676) (lf 16711622839) (lf 16711622839)) (node (lf 120410684874907) (lf 134703329247300) (lf 120410684874907) (lf 120410684874907)) (lf 3375389)) (node (node (lf 12819095707) (lf 136349911810076) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 137998776573974) (lf 15235375299) (lf 15235375299)) (node (lf 16577781959) (lf 74772696530952) (lf 16577781959) (lf 16577781959)) (lf 3342667))) (node (node (node (lf 4630683653) (lf 810733703893778460) (lf 4630683653) (lf 4630683653)) (node (lf 12550791331) (lf 9150593965840568942644) (lf 12550791331) (lf 12550791331)) (node (lf 1053955576194228418) (lf 134705073340436) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 17248952497) (lf 891809487940616224) (lf 17248952497) (lf 17248952497))) (node (node (lf 1433759) (lf 16107044875) (lf 1433759) (lf 1433759)) (node (lf 12282405043) (lf 8412670166292385923136) (lf 12282405043) (lf 12282405043)) (node (lf 1728659) (lf 1130500274499485732) (lf 1728659) (lf 1728659)) (lf 17248952545)) (node (node (lf 101165338640520) (lf 8043600157037493141532) (lf 101165338640520) (lf 101165338640520)) (node (lf 172627285393434) (lf 9150593983432754987092) (lf 172627285393434) (lf 172627285393434)) (node (lf 15101321375) (lf 134702925807678) (lf 15101321375) (lf 15101321375)) (lf 3326247)) (node (node (lf 2617548835) (lf 109962706092076) (lf 2617548835) (lf 2617548835)) (node (lf 125907571876035) (lf 1130493675550572552) (lf 125907571876035) (lf 125907571876035)) (node (lf 16712081637) (lf 891787498916200456) (lf 16712081637) (lf 16712081637)) (lf 3539291))) (node (node (node (lf 1368199) (lf 954862086109429812) (lf 1368199) (lf 1368199)) (node (lf 11611185293) (lf 105565330604086) (lf 11611185293) (lf 11611185293)) (node (lf 130305886822541) (lf 137998776336406) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023635) (lf 828759099599880230) (lf 2023635) (lf 2023635))) (node (node (lf 1450129) (lf 98966247473176) (lf 1450129) (lf 1450129)) (node (lf 134152566751396) (lf 128655746220096) (lf 134152566751396) (lf 134152566751396)) (node (lf 14161600663) (lf 1130500274633703462) (lf 14161600663) (lf 14161600663)) (lf 3547567)) (node (node (lf 120407194820755) (lf 8043681221830785957916) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911309487) (lf 123159932829786) (lf 105015911309487) (lf 105015911309487)) (node (lf 106993846205060452603936802) (lf 134703462678598) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3359031)) (node (node (lf 10773348927598900822020) (lf 125355869110316) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670172896167501956) (lf 1130525561388253192) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407546245347) (lf 675616915825278988) (lf 131407546245347) (lf 131407546245347)) (lf 3408231))) (node (node (node (lf 1155085) (lf 954873081225707592) (lf 1155085) (lf 1155085)) (node (lf 1958063) (lf 119858981978166) (lf 1958063) (lf 1958063)) (node (lf 14966972615) (lf 1103490770692259866) (lf 14966972615) (lf 14966972615)) (node (lf 2007253) (lf 891813893100847152) (lf 2007253) (lf 2007253))) (node (node (lf 46731190542357) (lf 8486457120597125791768) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107859607) (lf 9150593976835685220424) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865689) (lf 134702523875376) (lf 66526426865689) (lf 66526426865689)) (lf 3260687)) (node (node (lf 1286298) (lf 8412724189696705167388) (lf 1286298) (lf 1286298)) (node (lf 106115624272048) (lf 128657893703776) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906676933) (lf 828739306377019400) (lf 15906676933) (lf 15906676933)) (lf 3547567)) (node (node (lf 56628540203047) (lf 8633913994989921583156) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964745) (lf 134702523580428) (lf 48933166964745) (lf 48933166964745)) (node (lf 8855504637150434525356) (lf 104457765650452) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p28934 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ffe01980649ffb3d947d18d011f2e312c234807d04d61aa4352827d0496093c01381e11f0632ec63781911f8632547cf823117853e5e7d18f969ff733d42c58d5c9ff33ec40434ff790221bc27afcf5f05253fd635386a518de32142c58f1919013b7632886ab1dba1fea7f9cc0909c6304a7f8cf070aed3fbe06c8fed8092025a7cbcf9703461ab4354823104fa3d427d5cfab0e713fae0c48173015e02147f4c6f9101e1bba7f3c0d908b63f86025809a9f2f1aa4352827d04963f847cb4fe5819a094c14949378086025a495c92b126e07644c44fc788e23f1a7d3c0d301a22eea36ac46908da3572364c7350e7a1b2436a86e30f1e3e9a7f1c6fd015d3f860d186a90d4a09f4125836d04be0bf41194fdf815e1be437e86c90d9e1b8c3c58fa79f4e01a27eec0af07ce1bf47edc7ff0f153f662a284e89faf1cf43e3878e9fab015c02c8cf09fa706f41274fd18cca196c2744fcf88ea3ef402b8fc71a1e3f362718d0b1f33162c7cc4fcb883201da7e4c4011a253f1e35386a51ee13f160678c989f871ab435486670cb60c2c7e0c38706c93e661c783ec9a033d947de8fa319be09bc7cc81870346067c639807b1a013e6635686a904fa3e627dcc027049d3406680822704623ee27dfc27d049d3ef635386a508d211b47ddcd0f1e32342a7dccc99197e2f1c7cf8c4c9f6f3c646b24fb580ca000c0874fb381060a447d8c6f110221d327d7c47101893ea67d480ae9f5b1ffc3874fab8ffe1bf27d4c6ff1e22043a3a9c6d50ea53e9e00383e69f4b203c3854fa385023d9a7cfc055006a033c0948f9580ca3d760578f5d0dc51c763f6871c9ecf1aa43528f669ecb1aa43528f6505023d9e0e5824e9ecb3d9c7b28f691f2a097468d4f959f3e336c67e81bf1ed2094435486a504fa093c0138f83191a01ec7ca8fa101a632da7cac6a904fa1a9412780231f2a118c7ac80c5034e35ea7d0c26700ae1aa40578f610dfa0dbc36783650e720b8c1004f9f9eca097c7b44f7b9ef61cd27cec80f0e693e6e35686a91f330db41b48319070d3dd640887189ecb305c7b48f97196e032c7b2827700f2094435486a70d4a096c1278cdb004e00ac01d8f83191a05cc04186ef0d921c5c7ba83690182069c0d184451af6318c6b980eb0a2205427bacf691eea3e5e35786a90d4a098c13e8f909f2b3da435786a90d4a02cc05a8369054a03647c9c2631f2307141274f8f901e1e1a7c6c0af0e32204437d4f8b8e4e06da7c4c6a90d4e05a27aac6670cb6017402f830b1ea93e1e05786fd1f0b1b3c38781109f07067c79c4f8184021c443f6873a9eff043c0328f7d8e163dee40786e29ef31ca47bbc8110e0d3dd61bc8d309ed31aa43528f689ee711d40624f7188a611027b7c6d50e791b8637087e28fcb205c3f24f6d8e7a02bc36a87009ed71aa43538f629ed309f41254f67996e3d960c386a90d4e06240c58c8d18c63d8e076816c9ec30a447afc0af0e963d7640786f89eb7088c1c34f598d4e1a9423584671eaf35a478c8d729eab1aa405c80bb06d93d4e05987f3816a0db236dc6db0fe53d461c383689e9f07cc78b4f398d521a9c0b647638cca196c1fb847f09d90d9e332865b09dd0d961b380bf06c9134e35486a5050a188c0608368878f19fc1e384d28dbf1b7c3b141cf9e721d920e6c1cd039e19ba36ecf450a951a7626687ad0d3a1b744054f4d82360c2a7a5c6850d313b9640186d78dae20547724f2b9e561d927a4c8030eaf205c3ab4f478d020afc16e4f3f8d56153479f88148dc31b84409c8130d553d1679987c88eef1b843bb4f3b8cf63cea7a1c4b10a2d3d06370877706e91d7e410875e8f5319ec160832d05b91b663d486d9103320643554f3f902e1f2279ec67f1e7712cc26a4f3990421d523acc2d503931aac0e487589e6f06b41ba8f358ef23cce36b88150d553cc6339869a8f6f201c3d4471f8f6e208438f4f2f8f7a1f3c3b64f2d90421eda795c82110013ca63548347059a0922157c8070eb10a76157829d018918be31786b69e4f022c0c04f258cc6195435b4f2384fa091a3e5c27b049112b640288070f95128e25180b709593c8600d802907ad3c7e1a381c51e3b09f41244f1b89c6136c07b4efb87323bea78cc4790732111278bc68106460b6a78ac735101e1d2a789c0b3016e1512788c7ed0e213c3e1fb85950b3e19ba786c2c105b53c2e05e802c9e1319d42bd8f078d561f5c0e4c8071031071e0e381c90cdd13ae34884eb00c211e41fb4f0588f61112781c48301893c0632e866909d91f0640787c09dff11d42554efd8d4a1aa455a4efb88f210f2278c4f10cbe13aa77cc5510d6d3bde5ec851117bd3bd636186b69ddb0e4c7764ef388e6101e030840707220fda775c4731dd53bc623a85449ddf016c06e841500ed3bb6228847108793bae20784aa9dd31aac1b98815102e1de2764c8190db21d6440a86d710063b22773c6870a0a1a72772c6730d553b8e32b86b69dc3107c28a8edf8d561edc76ec82110253b6e339869b0aee3b6640187d5902e1f5212ac2551daf1aac3a287f510353b5620f85189da703d40bf448b891612740624ed181ea059a767c6730d0e1a72766c4b7097200b2765c6731d931a7432482d29d8f181430380ae9d8b0a3c3164ec3857a0d2c19d4ec1839609ec1084ebf851e095234cc6730d31) (ReplayFast.packedGroup 6 0x1aa4812826d211e422465981291f6a1f1c39e90919fa608027dac0530dd61c4c7da508f817e033c064908da0da2fca844d02504da30640c380c1017e014c35290890fda1bfc39d8201040e00342c280af0c46422e2378f58a11340941368c191ed6067c333865b03f60c3c0a2820d030e030405f80530d4a420c436902b0546187c5498cb70c063b1c7d5cfab040d409660c819f030e014c8128ca1019e04a403286e3101e1c2c08a50878d4e29fa842ccad1e3232a2841c711030e41de02981290229306683b819f1ed6014c3568c4718a6033c1368c19070a41d41b8887b21033dac623819f18a60dc40d08c6120f2061c83fd0311ec141f68238c6298333dac0d08c6120f2067c629826d188e033c0c38053017e41ec05786f9101e1b8c60c8033025e019283dc07920da2faa83cc6a70d4a119c2358c5b1e32316283bc19f00a60bac8128ca1019e04a403286e3101e1c2c0cf8ca10252061c0298c2f01c6044283acd0305d63132839c6a904ee40ca838cfad0e353e4635286a91f2232fa837c2fd1e81096e0e2825a8f0b1ffc3c247918eea1e42836c6a50d520974125506b84f2411a7f4cfe9015d41a637d80aea0cf033c64a506581ca038c6378f6b1895096e35286a904b60932829c12520a5418e80a81b498bf32c462f5061a0261bca82fc0eb021d4176354819f04ee0da282dd049015d4166139824ea0af1a94354904e8ecf205c3b3505580a6033c0c581b5021e3eb43955053825e311a828c7c70ded3fb606b82611fd9413e0e5827b049d41363e386d28d371a6c40ac6ab1006205c40a504b8cca13a2824c7ed0dfd32c66588c47026a2eca658c12d02562eea62fcc5f196204a45ee50478c6a187a821c6010b511a7633984b109fe1a727a0c6a906f20d920e7c679039d1d967a08764900b201c4024fc38e0202ba7b3cc791ed6314a3d3cf6b18ed1e7640b87a689a70adc16a420d8d4e1a94354879d09a63f0c7b5820d1a06314c650818b208e02fc06081a11a86093c7b3802b038a33a42228cc704ce34f403e84672085411e1068ca10d4e1aa40b68169004e06147b58c5303161a9c35286a92056093c12f80950186099413f8cc70882351469e807d08d2410e7cf8d1d207f08c45e7420d9ed61ab481f820d070a2a5a820c22704c50836333865b041940fe333865b205e0836187820d1ecd40be1b790411df92a5e35286a9152d3f0e269879d0d5a0e147e14a97a0822a5a7e1cc670f3a31cc2698c790d4a0dc456f44d38f3a134c7a88c7289a7407c333865b1ed640d40cf8fc309a60c2a3cec79d205e407c333865b0d4a1aa44f2829f06ca0da40d1822d04360c2a817cefd0cce196c81f8c7920860a7c820822d205d41161168306a0871a944f250418d4a41041a58adea0831a94548503f845a40fa3bbc3730eee1d9281fcf6b0d4a40fc14f89e4a07f1a9456f86670cb60c2477e86a51a3a0d2c548479d8f3a3bf281ec1a3061540ee15b82d38cf20b4a3cec25120561e7281ccd3d08d23512815c6a5205540de0e2824ca06b1aa480f9033833e0db23cec79d04a23da463c479d84a21ab435286a906921e74171834b11762b7c818824d0496009c0e580bf04e631bc1c082eb065e047c62250318d4a0944815c6a9049a092c01380bf1e711e761a482510d4a1aa48158f6b0f3a06f4126479d84a21a9c35286a9049a092c00e802b038a072c05a80c304ca09cc13f844518d631bc6398c8d190a094c02b820100fa11a45f7873d01361f1c223879d084e0e3422d8c7ca05f086c183502d844e31da764cec90d5540ae333865b0d4a2a44184821f061d3dae0ce8f6aa04b00cc617501f850a09dc6804fc18d4a0a1423b90208e0f1c1c40886e49def3bdc5db4f51a03e0a1c35686a91f82407c81282871a020a14333865b0d5a1aa418581a31ea140a62cd8622a04f11dc0625025850e134e68086ad070e1aa41b2820f09a540262358467201124de06a8936a047408c8128be902e22fba812c17702e6306a811cc1f18ce05d45f9501fa03e0a143528fc30182408631185b70c3d3f0e3548fc2a03b01740d1901ca03f0a1c680501d85fa047a0e7c2b7039d40168028c450312311a80dc031010940663ff8738a02f049408750158e56404e3ff86e69fff015c7ff5011825206d2805c6a70d4a11a4236900999ea3c6467846cf80aa1b3a7cbc0e101d63e5a0e7c2d3039e0cf27fec8210ec93f0e1b4831906d93e861ff8d6c9f2f3e0c6374d019f4634047fe8fc31f2e3d9435486a5201233d413e824b049e0da412881bd195a061c0d3819f01a635bc642846f00f63e82804c27d0d4a1a9c78c86a90cca196c80583689f873ff47cb8fa30d521a9c35290091f86316a804cffd1f2e34047d18f650d521a9c35290091f8709f4127802b1f86111418c900f81820db2806c36d2017069c27950098d521a9467a827d0496093c1288027037a3f0c6568f830632034c0c58c8506da01ec0d38fa108de35ba801c6a70d4a3c642208453181140063528ade9ffb3ff47b446cf815e1bf4367870f022d3ff6128900320023ff47b2846900fa340435486a504fa093c01381bd1f0640147d080d301a2401e1188bbaa00b062c0c88c66a0073ff47b2846900fa3e5c68086a90d4a09f4125824f04a2009c0de8c471f06034c62281891f4140067d18f971f85)) (q (ReplayFast.packedGroup 6 0x3db41014205840a06940d38c53188e18346288371045a3132306c205034a312c7e981fb188a01ec0d38c5304da311c06786670cb60c3c0c380c1017e014c35386a50dee080c2c2860d0c463134631858b18b23c6462d8469015e1be440786ef200118367e981fb188a01ec62380cf18a6061c02986ad050e0e1454b8aa918c6183478a46f780a608140d281a718a607ec6228c4b188e033c7cb807b04da199c32d830f030e030405f86ad0d4a1cf439a87c7101e1c043a586f720ea0e1414a8a970c4a3b1c30f8c628def081439e87c70dee40060fd81a5188a01ec62380cf017e1a94354824b20da09443788bea9f2f01ec1368187018202fc35386a50d52423c39e87350f8e203c380874b015e093c125802b04a211141488c5b189a11a483e4f918d4e1a94234846d21093e1606086a5017e411a78ac26f00a6034405786f90dfa203c3ff874b0e720a54101860320012aa613380c1017e1a94311861f0b0a18941018f15052918263008d00840b08143048aa9034e32827a0c3f707f201a2388c2010e7a1f1c38981168c13182410281fb0e22319a663c22d1a59330e828873c8e230bac13680eb030e014c08b87110fda1cec8474aa9821a1b9e32d866509d918261028c9486a31a9c354908706962aa21a6c6a7159508161a68351040a182437382e31e823392373c609069a0d441028f9703f631bc09480bf20aa05cc8368bf88c130d440d380c1017e1a946808623021a196c332859b09e5081609480cf00a6081439587ff0dce1c3c0328129030e014c0018110840b081409480cf030e014c0da816f19861c2c388880f0fda1b8c3a586ff0e7601940178001000a00c401b8cc7030e030405980bf0d4a099c1488295015e080c12886250c12025c30f8c16998f02cc5fe90811a0d330e0c380cf025206ec0d381fb00a6330c6448549190d330e0c380eb0221081610282e30252033c0fd818700a63d0463b80eb04b6330c8488c1980a63e421a8c34d0252033c0fd818700a60d4460c90651f0a31e468180eb20be4154385816f02e6203c80d8c030dc6019c7f68035198d3e160c38351183204a4067826d1efd30661a881fb069a04a463780eb183241521a8c1fb069a3e146378ce918320d427dad0130e9d0d468338bf903f631bc1a68129019e061c05f80530d4a1aa40da8fb50e5a0d443f68751049641b4128829119bd419e0fd8c6f00f60d3409480cf030e02fc35286a902e606d439687ed0dea092c128803101053ed6075807b20cd3e160fd8129019e061c02982eb18f203ac7da816f1f0a06d27dac2eb21110d36354836f069a0b8c1b28fb505d641ec844d01b03f631e40758129019e061c029908900ce4246371880f0e160442844c0b3005e00c401b8c03210234d27e9c0bf0d4a1aa47e9501b87f2406c69a90838802350280dc1fb18f203ac03d8129019e061c06080b300a60444385880f0dde1c9c84181b70a8e1294223845b2036300a841c171185d420622d8098a0f707ec35482e306ca0bac63c80eb0252033c0c3805302de41ec0db8f859f0a1caa83dc1fb03021aa4171836505d631e40758129030e014c088870b101e1b8c83d8d4107f2151c06080b30802129422d8d34a0f704a4067907980a601b27dac36f0d520d341718365025207ec0c3805318de33a403d80eb06963ed40b79067829e3e1438d4fb583f631bc354894f183305c4612434d8252033c0fd818700a60d341028c6f20be1c2c40786e3183232ec7c8c03500c9306606780b300a60194017803117f2097c04b46f180623e42102c1fb030e41943788c73040a096c63542058252033c0fd8187018202fc02986a5037e3dfc7da826f0f8e323439e82048de3061c83286f10252033c029905f0e16203c3718c1917fa00c403250658252033c1338f7e9833014c094818720be1c443f6873b0e16203c37180cf018202fc3528f7f00ca09bc00280351832081610285850c453e460b980829833096c66d434d869a07ec0c086f180a604a40c386f120be1c2c40786e30252033c0c380bf00a63dfc0328267006a41b47c846f18252033c0fd8187017e3dfc133906d18e50d360fd818102de04a4067810d030e014c637807b01d6417c388870f0fda1ffc37f871b029e05441a68fc719e90d3603d81870cce196c2888cfb034e0c3c674902f069a108405741fb818202fc35386a50d52067c0fd8c190de2415c8338ce9192a414c815824f04a2009c015816b088a05bc67a807d20ca0dc466f908320da1fb45fc86f501054196094905520ca3092804c0531f291bc60fd81a10de2415c67d46f1983207ec0cf8187018202fc02986a70d4a1aa482b906719d23254094900920a640ac1278251004e00ac0b5844502de33d403e907910221bc40418bf920da337c1b882691ec141e637d8729015e0d3c0da505380663092804c6a70d4a4022812c371052930660fd8f6b20ae312a434c59d0c4507ee0d0819f1ed6061c05f8053183240946238c5318c2033c136907903f641ec05786fd0ffe1ce484741fb9ed6067c8128c5304da311c0678c190cce196c0fd830f00a61ab41c28c4d06e221a4840502580c6422481280cf1f4e3262812cc191ed6061c812826d1efe414c0948c1ea11f02fc35286a921213dfe0298fb50f8e1cf41008011000a3dfa844cc190342061c05f80530d4a) (ReplayFast.packedGroup 6 0x2e94271830f17ea1d8c126825105220a4c81786030c1a081c0e082eb173e421a3b1c6fd0ffe1ce437c880f0dc6014c01581bd038a080c100858505d61d8c62483f91e812fd602990751a2631340968114974b1bf43ff87390df2203c3a586e304e207ec02986a50d52342c3978251049a009c0de81c50402333417182eb18323164090811e8e5f09c414883711951161e0fd86a50d52092c1278251037a07142c3847f20bd161e37e87ff0e721be4407872f04e2014c5d28ccd006a076c1018201056a161a20ec27100f6064c02980af0dfa1ffc39c878b07c2107467a8ffb040600541f6441d80f6014c05786fd0ffe1e2c1c7841d17ea0f92663c6f9101e1b8c02986a50d52093c0e28cbb006a01a45fac3ff19f110761c78053015e1bf43ff878b2095052603d8053015e0b940fd86a50d5209cc12d87010496093c1288023037a052452b841d1ab9295e23f80df0189107637d88110d961be440786ef00f6014c6668c09006a10720a4c07b00a602bc37d88110d961be440786ef14ae00d41778cf517f20e3c0a442ef80a60bba52bc6fb10221b2c37c880f0dde01ec0298cd117ea0e3c01881498292020a37bc2e520a20d24333865b0d4a1aa46b9905719fa331c36a842109c60c3c631902f01d60bac65b8a5702961bda663d05719fa0d24102819300f6014c05786fd0ffe1e2c6638d6909c60d546314cc7871e331c6a1c3ff1af1331e02983e490d30a0c4344ba985d63dfa5d3c26904da337a3b8c6a504fe40a21abc6a520d50d5607582eb0d9d0bbe2c5860c85cb41441aa8d7b0d4a1a9c1728f191aca11b403d905719f609bc2c5877106ae350c0c982ee8ee30d5417280d1174e09cc68b42ef8ee21a943538f1905de35923b8c6a50d4e3c646b283fd1dda3552172c35505ca03446638d168e0309cc83642e586aa35bc1728d4320a20d5468081fb0d5209dc842836886af01ec0fd80530d4a1aa482b827d19f6093c1b6826f037a0b8c100873d0f8e1c040578339831232ca172d05706aa33ec8288d7b08d201ec0c9805304e202bc37f87ed0ee2144c5d4833906ae3bf417682e50baa3b7219cc07b032609c419c8587210d41ee3ff878b1f31412e2c583ec883b14cc041841d0293052400b4f41806a01a278ac6a70d4a11c406f907b088934c61168d309a8b3d946a243558cb61a9435383551e32412a6a6c0531ad23c546ac4ba783f61a9435480c7049e008c7d745338062021a287c5470a650d567a0826520a21444845819500f6014c13e82731a7a343c06880af0dfe1fb43b8850f06aa0dc4656450fa0a2422c03d81951e820994029851104e6343c06880af0df2203c371905719ea35cc13e8d3d174e143c19c90870b0a3fec7798d4d006e01a42008d6ca10f02bc37e87ff0e72183410381c305da3b72800c4731fa116266b986630cb61aa42c44f41a0a214446b9908b032a01ec84390011e81421e06880c91a1e41b460645898b523fec55945878b12161c76e4f4180a61a943549057049e33d4011802b037a07141378cd1015e00d437c860d101e16147a08ffaa00302f482885111ae6422c0ca807b03f6014c35286a920ae093c67a8027037a07141378cd1015e00d437c86fd101e1ffc371873900ca080409082e3023e0db480082eb1a7942161bc8d2ca10309447f0507d81a203245fe505f8d4a1aa412780230d5e1a94354824b049e03140e2905ea0f700940625067804602ec127505f81b2098a82ac6a90d4a09fc127802b0d4e11f4222505188ee411e352827f2041406e65486d502e6400a381c703015d4006630851118b53f7e631846918b51b363ff86cc9eaf1a9c3528f569f6f02bc37c880f0dc601a27b6c053025204427acc6a70a2225f278ac03707fa01a2177c0531fbd0b9e17782e71db9336e78c8d6e8c0b1a943028ade8def04a482a41fba0ae07ea36ac6d51ad211946b946f18df202ba0fdc0c10d4a02fc81081fa8dcf0a8c12541fb8dce068c0fd8205840a09bc1388ce8840b33f41368d4483f71bdc10281fb030e02fc02986a50d521bc46468cb71af63d6403d80af0df2203c371824f038a336c60c81351af13b1e156838498a33f1c60b46f18dee08143788c5119f5335e7db8d6e98a307ec644807b030e030405f80b900a61a9c35286a9049e00ac0de81c5088a335c6b7803508d2183405785850b161be46b2880f1e811bc637b86e703461a9c35686f1070a3db46288ec7192a33a467a8f1519bd3e5e1b88aca9d8f3f4c7634f1586e214445654ec788de061c029807b015e1bfc3f687c50dfa1ffc39c86ad03460e1410082e31d8e3e5c78a8cad0a220d42763c46f030e3b1c69e4f979e2a0dc47cb83509e2b01ec23786a715963c547cbc5111a1d3db635686e703460e1423781fb030e02fc35286a918de31e46338c7306e2093c43d81bd1e291bc623786f703f61bc463781fb030e030405f80b900a61a94354824f20da00ac0de8bef00f200c4057860d0df216142c5880f19023d063718f408de311bc37b818700a601ec05786ff0fda1f1462886f11d8e32b2378c46f0dee061c029807b015e314437f87ed0f8a1be440786ef017e1a943548f6d0a22092c83682510de230327b6c1870a693b1e288853498a3030405f86a70d4a1aa4554c4450056093a37bc0bf019e0344064908d19311b9e10286e68c1b))) (q (q (ReplayFast.packedGroup 6 0x2da47af85cd04a20fdc015824c998f1be4407874b0d4e1a945b38603204a32a238ccbf500f6014c05786f9101e1b8c7ab8d690e323bcc0348d59080235e2658c0af0df2203c3a586a50d52107430682e3037a0d44126825105212e965fa86a50d5232c2172c65b20a2198c1f085a9028e1a9c5d282e519d12e968288ced00f6014c10280af0dfa1ffc3c58cdb19fa2e940618cc699b7051c031905119da01ec0298205015e1bf43ff87390df2203c3a58bf503f61a943548d0320be02d466d86251ebe0a541288351049a0b8c0de820099b7196c33183e10b52051c3538d5d028e0f8403d8053015e1bec408879b0df2203c37186a71a9a3bb46b9838f0826336a681d05119da08145fa86a50d52030c658c24f1962092a676c1930312328266dc425088e129a658c1bd04a232c25fac06317ea34047e08bf580c601ec0298d030326414468d8271015e1bf437f87ff0fda1c3c3e28cdb1a16415c6818193028e337c5fa85351a2d336e0319051028e415c62f4ccd8d4e1a947dd471980f6014c05786fb10221e6c38c8147005e001c0018005006210940a88cb1182e111c0b78251013d32c603d8053015e1bf43ff8739028e3d8410082e306a12fd62718bf498bf0f8432d86630b521a9c66f8d5d1a35302603486e3101e1e1c1f24063a0ae018a3b1c4731a710ce633283e109dd018e0fd86670cb61aa4031827706d20db41bc830b0672118c1ab82771eca422c2348f150daa138c6b743398672018c354827703f633b219cc76308ea0ce23b1c0630d5209dc0fd836906f21d8c2398d22913b07ec13b86a906d20de464e476388ee018c7b286a904ee07ec1b4837919ca07ec03182770d520db4171807b00a609bc2c5841d9f5602ba19cc1950671018e03180df028e07ec20e83570ec634e40308c508ec735146aa8ce8883b018c67481470d4e198c32d847308ee34e42d482e59aba3512031c14703f61a9c333865b0d4a064c1728463113a15141ab85471812257c78c84e3061e3f7c1a8806320160bac53f406380c610746bc870b196232dc407876292bf1a9c23181fb0a8a051c0a286a50daa11047e38eed091e06046a4901b1ac210044af4c0983f60f8436a82731e29227623186a70d4a22748458d7b08da11a466d82a8913b118c1ab42e5832601ec029889d08ea0d5c10280af0dfa1ffc3c5870f05ca2e942c3889d08ea064c03d805303f6051c1ab8205015e1bf43ff878b0e1e0b945d286f9101e1c9c37186a70a8a151c03186670cb6070460484e3061e311c62f8351037530266548d61026a06dc60c816f02e633347f68c0885cb014c20e8d4305c922760a381fb0d4e400406f889d18a13d0606f8c509dfb05cc7ac4d5d8b162d8a6aac6a70cc6196c1f0858b0b522d8a6a0c78919f320443cd4c5184e60312154c6a70cc6196c3528d690b522d8c5b3889d0c062da413982a89807014c05786f9101e1b8c03480050c190aa635286a904960aa40624a578a6a33ea37bc04b01311b9e06181470d4e198c32d86a50d5235a42d48b6716c6180c3738b688c131c045fc42e587c20f941f58389071e35447fd8d7282931c04601414783f61aa41728149028e031c06780d11942326413b836906f211d46284147a0ae295c0a386f70c111d8e39381ba8def051c0fd87630d5209dc676414794ae18040a381490d4e1a9469c86f71e3240e252bc763029235141ab8a571a8a314e14281fb1f35295e0a48763028e1dc469c46f7840a051c172814900f6014c69c84e318a635040758191025a3e1a0a3c763029201ec029814714ae1bdc6a28fa308da340c6a08ca104d60ffc0c48135173f02bc37c86fd101e1ffc371878b00ce001c1f24a57828e1d8c0a4807b00a6295c6a2846d174a2e7c3c587ff0dfa02bc0c48d011941295e3b1904686030a1481041478436051a0a6c30106d9051e3b1814900f607ec02983571a8a11b467c8ba50f161ffc37e80af0312051c6568ca104ee3c520a3c1490ec60d5c6a2846d00f607ec67c8053174a1e2c3ff86fd015e051c0a681890f0e203c37781450d4a1aa452b807f0062021420f818112952e9623683e100a62e941c4838f1aa23fec7d083ea9aa31a9c352844499f31aa4132820519db0da41bc80df18a33d540624ba588da014c1f283ed07fe162c67c4b9f84d609bc66f41498292033c06880c91932295e3808bf290d31c0460b476388ea0b92397c3ff07fa354237bc6a510d11076029835501d604440968d7886ab35a42718c628383064c03d83548293064c172807b0d4e1a94354814908363c6423d8441088a111c015839303824154127824d04e6094420e8f571a16352401b90031ff21cba20ec6a50d4e3c642368d5918a2353401b9061010d0706353847b0d4a11141c98389004a00ac78c834900a61aa482b9055049e081413980af0df21bf440787ff0dc61e2c6a681c1174a33c20e0c05307ca0fb41fe858b19d905260c982e503f6414437b81490daa11a403084e320ae3f7c80582eb195a4194687827314ad052682b86f704e201ec0c98053015e1bf43ff870f05ca052420e858703823574271835518b50706172819304e201ec02980af0dfa1ffc38785870a2607022c3c05319e2138c62580eb022204b467c41c184e2014c05786fd0ffe1ce438786f9101e1d2c1a486670cb61a9435485870176) (ReplayFast.packedGroup 6 0x2b2c1878137120e06c40d78531015e41243e246cd82e6256a304c05b1f9516260dc895512a21cb4210905a86af1bfc05743018a2208c4102c6670cb61ab41838381069901b635286a90d9a02fc05980c1030e01b463c8c8518de01f402b826d1f0a323412d8701049611a46358bef04a200ec10282e50196319a102c063176e111c2248c7d082a0a8c253406d860201b40318bd90456349a036c6e7040a199c32d806d061e096c3808181045e01ec03186a70d4a2f0c5d98be317762efc5d6805705d611a401d81730196250c7f5841f127d01b603686cd017e1a9435481a506ae103c2c4801d049d162605980b9023201da1abc06317be2eec380818106733bf45d6406d80da0c0603181fa80db1b3403680c106ae35cc7fd865b0cc616a4353858916c6052c4ca8701030101b636680c106ae081432d86630b521b547ea807b030e02fc33386a50d5201b41878d3104b61c04125824f030209440de83390e5e33c46258c950c1232ec1c780eb02e600ec06580170602020a397c2eb18b2311c5f5858b0196183219cc063067208bc5e14339845e018c5ea8bad1776162c0b9894080db196c36680c106ae199c35681a5067208ac183838300da0d32366c6a90d4a09cc12780230d9a1c2e06f847301891b3635486a504e6093c0118fd106a3037c7b943398cb6198c2d480630d4e2f0c5f18bd51dee3572180c6cd0de50b967f4808685530a6406241fb845e2f3a036c5111a59018e82b806300da3404036806318a5051e82e907306f20c2a031c06d00c607ec333865b0d5209dc1b4836d06f21e9c185406d80da051c82b8ce8828f018c0368f67028e062c6504147855201b40318f6718f21a9c35481fb02da30bc09282e51ffe1b8c407870b01c2014c088406da0ae1a94353806d1e32018c0298301014202ac0a3847b1aa20d9c1c483931ed631f4640872f006e3022180c2a9174e1a94353806d1e32106c0318339199a320467880d11ed60c0219cc2a900da1a943538f1903f6196c354866506723dac0b68029088a11ec2794339974e415420d806300a632346398c6f1fea11b406884711aa20e4c63e83fd18061b24006820280db415c19c806d055208145d28f6b0ee20aa40368339040a2e941728f6b0f0e01b410282a906722e947b586670cb60c3c031820d06a21bec23484210ec50d46815807d0d4e1aa40fd816d01c20b947b58053015e1be437e880f0ffe1b8c387895f113a0d448298c4b10d230921a8c07d00a602bc37e87ff0e721be4407874b0dde0944031820d05263d8430183510c1a081c20f8005037e0bac0438c4904be2faa44ec053189a30a444e8cde974b018c6468c73190a3204637807d08d22e940cb814709c631125d2c0d100a602bc37c880f0dc603440318c1b1ffe04cc6434339a0ae0ce23fcc37103690ce6154806d040a1fe432d8f6b06711fe61f086d500c632346428c6f0ff2063463347f98b1601f40318c7301a2014c30681bf205a31aa3b8c197031a311a036c47700da1dc47b5827f0ff1295e17581168ff31a94311859b06cd0c0662c8301186d1dc60318771190101b61f0806d1ed60d9a3c3ccf518b630ec180c2eb024a3dfa036c063190a0e3c23282a900c631cc0688c8700c6014c1ff83e50f0e203c371806d026a319a177c47108890aa6154827306010aa682b87f9055207ec52b827305dd295e03181fb0d4a1aa4640806104e6092c15080c48ff30aa435386a50d521fe4222802b20b11fe61f086e7040a196c33287f91ed613ba3fcc3e10daa018c0298c8d18de32142c5838f04b60fb4635878f037e1f1c39e820285df1a9c35487f88553086c0318475018607ec35386a50d520bbc154847319010bbe06181fb1e2a018c0a386e7040a030c0fd86a70d4a1aa415484630186018c35286a9191a31bc642807d0e02093c5f781bd01920bba4afc05318c6310c67e889d85d6405a3fccf8902da00843fc80c490d3049403247f981ae06123cdcf8f0dc51b9e23b83568603018c0fd86a70d4a1aa463c82a99f7205b20a3c197033631847b58c8880c7018c06780d11932051c03180cf113905263fc877f0efa0dda0a3c14700c6034418086a70292415c62f8d0b05523bcc683840d1f922be2154c6a700c603440a48301028e41f482b8c5f1a1611cc063840d0b6e129c57c845b1a261004683414980c603240a4821b00c60324304830110d207ec0a380c70cce196c3738d55055201840628299208a0d32373c14706021a9c331865b08e616a46ae86e6860311dc1ab806305cb03447e2406380c61e6c68082e50f361a942318300869b0d441a6479b85ca018c0a386a70d5a1a94828908b0df61d8c23684690f36257c1c28f911e321c6469e479b8d4e1a9466b47638d5a35141c28cb70e330dc41a646fb9f7a346a172c06305ca3404172806318a50b9682b82e48b0f036404e42e585ca33b403d805320a2081405786f9101e1b8c5fa8063028e07ec35386a50b0e34e43b18ce91e32417c69e80b50df63bcc69a8037210601a237dc0af0df620443cd86a50d521614306840d037a0054126842504a2111c7af8625094d161e1728ced00f6014c8288205015e1bfc3f687c50dfa1ffc38781470e32161c52b471985ca33b403d805320a208140578bf5028e1a9c35286a9174a32c405d80c30b0a1c646638b670c06)) (q (ReplayFast.packedGroup 6 0x157a378c80f0de11b1e40786c68eff203c3cc477d8efe1df23b7c77f0edd1d763bf875c8e931dfc3a447258efe1c923c5c7cf0f991e1e3e787bc8f071f3c3d647758f9e1e923b9c7cf0f2d1c8e3e787228ee31fd43f447638fea1f823a2c7f50f451cf63fa87d88ca32084328473990421f8a39ac7c70fdd1cc63f687c48e5f1fb43da472d8fda1cb2365c8110d951c6640887828e2f204439846ab903e1aaa388c81d0d551b4e40d86aa8d171ff434546518ff619422afc7d10abd005e36980168da31b4400b46cb8d96005a363c6c7002d108606780530841053e0c4814e89a719e4269470f81ba3baa16fc68105bd084602f8210868f1aa41a344d58cfe1352291c6a70a45149635385248a4f1a9c29345218d4e14821fbc06107ed047e02e811e80ef016c03b45838cfa160a26cc67f09b1135e33f84d68bd31a942f442dd8d020b72170c68105c10b6e34082da8d4719ec35141478836051a37fc6811e191bf602f8ec08df7018c5ef46f980c62f72373c06317b11b560318bd48d9b018c5e3460580c62eca2eac063179d162614290268a631a2476e45138bf21ada211c135036d10868318064829f01ec0728171029d0d562b6802c869b09643ad83398fea1d12180c0d11ffd096e13480d306e20a4210ec5450976149a0dcc7c70ee5051e03686670cb606e47b58146840b1dd43cf41b9845e07ec036827700fa1aa41bc906f06d240140d381b904b61c047b482510456018c5db8bbb1dee2efc5d680eb007605cc065808302a21bbc0e0c80f0e2d06e6036906f00c608ac5d9406d840a349c1028d1d20ae01b410281b903f608a40e0420d80f20334129803b0105081603681b9040a018c5ec821d19ea089466881bf1a7a2e9c7b58c5b00aa0bac1008735101e1d2c6878cad01a60dc48188290840b08c418041c18d5a0e147b581c10cce196c187807d028a08345d3834d0842108c1aa85130672325464882eb1fa6423c39e87c70da6307c07182048a273dac0e08ba706aa1a9c354816d01c20ce464a8c91183e0bac0df803d0402005c826873c8673065c5d38f6b03820ce40e08cdf185232fc83a81bf1f0208621aacf6b188e31340c6833981a60dc483f430180fa05141068f6b00c61ab45e78bc7176609a402a8197070a3e9c5dd8371205609447b084210e3108660718123021d06e603181b9042e08645e542e783420d42102c03d002d07ee0318bca8373018c0fd806d1ed6199c32d830f045e06e20e0c05500ae312a0dcc145041a3dac03186a717862f645dd8bb300ae09b403e818d05d61b9c5f184692056096c3808251177e2eb4065803b05ca107c53f406da0ae01b463b806304622eda0d7c0471ddd01b60368d1d015f018c81f406da0a201b45d386670cb61ab41c280af035e33d46878cad00ae0dc406981b91ade06941878c5b05d6297a0d7c0af017e1ab4036838520a2018c35286a9035e14a40d2824b040a07045dd82311939070612886670cb60c3c1a68513174e064c03d81c106e2034c54b8421067217541808ba118960b9c52f433999fa0c0602b8f608383199c32d830f069a144c3548cdf174641d452f902f1dc2296c1a6814b128a025453841af8d5a01b41c2905100c60c045e38cdf19321bec68b8057035d02be356806d070a41445d3819300f6018c35381c117b233d46878d73195a015c1b880d3037235bc19c83550a8a162439687ed0dfe1d44057860520490d5623186d4867332b460681810d9906e6656819300f61a9c354908b015e2b2c54c86f90296203c39381b90a9235b20e0c6ad00da0e14828853106020ce40e08c9d00c6401a0e0cba7032601ec03186a706e2034c0e08cfd1786402c23a85450b121cb43f686ff015e01547ea84e3189507060698371032601ec353805706aa11a405786f9101e1c9c0e086d50b12151236ac0570d4a1aa4061824b04a23d820e0c19300f6034c02b8469015e1bf43ff878b00c607045d984e31f322f521aac05701a60dc40c9807b00c61a9c5f184750a8a1624395872d0ffe1fb438786ff015e11941aa80eb14ad16262a380d50086016c0dc81bb02de048404c848f00ed0ce62948ba7032601ec3538181040a030c2a285470672325465b8f9117e6015c06680af03821bf462387ff09c61e2c7cc8ca88673064c03d837101a616245fc817310860ce22c4c19300f6015c19c8173182e11a40e080af17d61bf483d8ff286731a9c352858886031ab4036838520a21a9c19c86d506020dc43888cfd201633ec2888875035d0c061808cb28e23035402186ad070a1c440c9807b01a6015c5d38469015e1bf43ff878b0df2203c3a587270d5a0e140d7837100b61cbc2078077024206ec81285470c4a3baa397c46900ae3e646b247119af6144438c46d580c61a9c5dd8ef71f2d0ce6356838503020ce4388837110ee1b52388c1811966408c7ac46d586e21b5423481af0d9a304a36ac6a71af6305c288817312a10ce60318bbb06722f7a298c6ad070a2e9c0c98063178e337c64c86fb1a36015c0d78d170a621b5439784e3189a41d407587108e5f196c3328d0b09de162c7e78fd704051b5635286a9037a06fc126825f197d080e02b82028a63015c0c9807b17fa032c05786fd0ffe1e2c0e08fcd1899081635786a50d523e4c12541af974e064c03d86a70cce196c2888205069a) (ReplayFast.packedGroup 6 0x13a21e6c6030aba175a1dfc3bf079a00b27c3c6791f0d3f2e2ac8577195332a43ee4fc9855e0b4a7e3c1eb05c13f16343869a9f8319cc2808bde9f7b1a242ae8edc9f770ecc7844fb98aae19d476e4fb38c6612aa7d5c07502813e9e3c184ca9f4313dc7cfc6731f373ccc7ccc8030d3d3c3634c8f0d10053e5e27b8bde9f271a1c76d4f918aee3e2e39e875a9f130ad416a417d82fa1aaa7c3c1c92075311e33984f70e2220643c18c469f0b107c2eb4515883e14527c0c4f9096213327b6c559083e17727b5c4b109f204047b4c4cd0f5f0b543ae87ae8b27164c3374f67866633327b2c6d30db6189a7b0c6d30e7a15d2713c5610cdd37fe3438c609bcb1b842ec4de18ab215da0b9cde102e637fc0ba8de49bc337847134edf89623b7c28b4f5f90163b3a7acc2b70eb13d5e25d85269eab1a0435b4f2389623c7e62988189e2b1b64265462b8c563ccc3f84f0f8ce62f7a6fdc68d0d7a1a8a6f0cdfb02ee37820b9c17102e63742786c6791e653c1e4098ffd067507460e88f0383a619ba77ec057037e1b1a77bc469071e162c1f64eef985e1112775c07d08ce1bc2770c26d03363f8a760c1bf03b53af619282e09d77035c12e809a9af7067c1a181649af307141234d7387623c226b7c57b1adb3b6479842f580ba0bd26b4c5590af1359640a8ece9ac30a3c7744be397c617626aec6db101135661c7846507fe2e965d283e49aab37640968dc285eb018427842f185e2192417a4d4d8b4e08426a4c7d90de5351683080828ffb00fc3fe4d4384fa031269ec0d100c934e62008d3189921422383c40109921c1c03340eb81c603ac6e247078e0e0422696c6cb0dc9349e02a8f869a4701340164d1d8ad61a4c3374ced88f233b21b1c19f068609f41b14d1b86863c8a18bc68f062e1a8a68bc0d70135344e13b836c9a1f155c2bb4d0b853e0e1a683c32b05b9340e19282dc99fb0cb416e4cfb84fa0daa67ac5eb0d6d33c606c84a899db0e641fb417d8e4a05f2674c553070e20841c14cdf8cee1b4a66dc7990fcd335e35386b699a31ae435b4ccd8d1a1a8a663c67709ea32fe36c84d09977305c5ee43df8cf21b4a1eac3d5003e0f7a65bc6d30db618b2659c0d9013532c6025845507260f5a656c2b519531d741694ca18cd6160a64ec6771dbd326625a84d4992b3b7c5e34c918f8a113a644c79d0faa15d432584ca990f1e742654c7d85820b7a63cc0950309176e40987390bb50c2634a830898ef13dc34c4c7383e60b82635c6bf0d6d319e36987710bb9318e3b482af09a53186339869a98bf158c2f44c5b8746135a62cc695023613b2629c7b70999313636082ad070d312e40186988a2719f42894c498d821ada623c805099a191c34c4c458c8a15d2621c5670aca00b261dc7c5089930de0ae8c2f8976148a614c6530d6d30961478256983f040c0be4c1b865e0e1a60bc7250d55304e33c8c0990260adc7fe833e97fb19fc35b4bf98e8a1eea5fac2b7067d2fce0e2824897df01f403c844c97d701f45e54be3900a1f9a5efc8150d312f7603d807917b306b40bd4bd588ea2f3e25080c4979715642ee4bc7896214625e1c27d068640ca5dfc0570f1e3f6c7b78fe3001a080a5ddc07d08d21bc25dbcf2701892ece1f38bad8f3601a25d3c17701050d4e2b485e883733f0c0dc8352974b1e6c0334ba3808602625d0c5410976148254cc19d01da059254bc5fd08c1146e28d8ed094b70dc40c6842094af065c175810e92bf12ec29b85208b4b050c08f43558ade0d522d1c5a30b4a19ba4aac2770561254623983f6928706fc60c8f7b0401250615f82da927f4184042489d834a047a43bcfa51f1518e631f86390d6d21d6064803100c921a6286815290870d74062482184ee069c1a8481b834e206a1e3c4b3078d16260d1805d0b11207e0db80851fee1ca240ec4830ff5206e1428f02902f1c2437948119d7a11bc75d47ed9f4a1fb2407c1111e221b42403c473094918de31d86370d6d1ffe3788f8a8ffb132408447fb850a18823fac1c905a51fbe1c883f68eab19443aa47ed832203ac08847e9872210241ed47e38bde1ada3f0cf070af11f6680980648faf0e441ed47d19f5a04423e7c397072a19ba3e6c28506d51ed6066803b04a61ed23e3c44b0f8b1dd438841178e763c4408b430d8d2a0c3a182c3050cc20c323decfd707cd1ed603c8fb285cb01e4172460d80ae183220ec05708391ece0308f0e8d93016436447ad83163e7a275c4eb09d91e9e13490248a6b11bc29a47a58d523c7a10cc18b04311c2e030870a8f47062c7b6479f83164192299c0790a6501a6029806880cb014c032406b80a601aa033c05300cd15e633a85788403015c100408780f2021a0a8c07b02a1054e03d815287d301641f443e780b20f9a041c0790105109e03e842687cb01641f243ed80b20fb21f5c05907d5082602b8208840f015c103411780aa045a088c0550221044e02a8112822b015408a410f80aa043a212c07d084910a603e8428810b01e404242d78cf20b5a16ac67905a90b6633c82d889a319dc26844cf8cee133a266c677099910ae03e842a8d3f19cc34f44cb8cee132a2bdc6750af515d633a85748aef19d42bb4795900e1e523b0c8070ec11e6640387d68e83205c3a047978ffe1eca399c7ff0e651c263ff87088d17203c345455f901e)))) (q (q (q (ReplayFast.packedGroup 6 0x1f666c88063025e033c01983f9017a02c43ec84a50956111c6df8def1b3a0fe4030805d0cfa422c62b8d47180e06140718177102e0ec44244def817a02c41fc84ab094a04bc030805d00a2114c6ce8c571ab601f431e86331a12359c234849a9b3b018402d8d9c9b7f02f405883f90956018402d86d500be33bc31b47d99b22018c09780cf006636fc3ec872a9b7f151c6c88063025e033c0db8db780c2018c6c88db702ee0fe46df857f1bde10046f84dbf80c2301c02d86d51df20bd26dbc17102de02e405880210032026422d84531b6e257c0b34db780c238bc2008e329b23018402d80631b2236fa6cbc1771b2d367636a86369b2f032c0424d919cb613d46db805b00c201746c881270172008409d8d9d1066365c278853702cd36de72d84c500c2016c2648db7030a0fe4012801908b60f5a6cec05b00c201746c881271b3a04ec0b888289cb7016c030805d1b22049c09d8f3d1061225e4468501112d394e384871a9ca300e406588169c3f19a426b4dfd8d6602f4058845d212e129a6f9c6330c4136ae175879e810f094c043487980c20174334865d09e5209e336866109e51e4e1ff83fb1b55018e03186e78a520bd236ecf4905a9126e06882670de2349c371800300c90ba62bf86b680c71b9c1748063210d100e0ec82d91f1615ea031c3f907fa0ffc201882700c5100e8458d4e80c7018c1fc80bd017602c401186b70c6e423c25342e98dce0174030849b1c3e394409480cf1d421b741748eb5006e019402e80611c3e39440c58129019e017c73a80bb01721ba439681bb06de08b4744879f06e20b8c83242e980ba018424d8e1f0dce394402f8e751d420e8c11384031cb61e4c3ea8757045a0ba4744457f817a02c422c857f094d126e3738401210e21e424d806300c2351c31b449b8b86126a43cc6e70802421c41383f910f201846a380b1017a129c031909090f302c41fc80bd094e421c373882700c6422c22c86b6904f01844138df310f215441168e8a9be70ffc2a88ea7045a3a3a413c6bf07f202f4058805f00ba0144068882707fa0ffc6fe85511d4e3ae47118227094e3974729844708b600d40c590931be537f62a88e78904f018402f8879104e154473b48798aa23a8a413c82704ce3ac4068806110f2089c72d4879825a21e40cb8ba890f31b0c05d80b900c237f41b5831d1075209e1338eb101a21b0c05d80b900c221e44138e51025a250c17182eb06d637f2413c267104e1eb2758c06100ba1544710487984ce034436180ab211a3ac443c508d8d8602ec05c8061211a39440968ba9128637f4171836aa11b018402e8e0e9d63099c06886c3017602e4030805d06e237f41b582e30f3e250c09a8e1e9bfb154475846e780ba016c37381411bfa20ea373c6e701620fe405e84a720e60d9c8468636a0e702c41fc80bd094e009400c9072a12f006465990958bee1ada849c267037e094c172808707c61bcc80c82028dcf421c17a86e7211a15441b390918176008c35b908f8bfa17bc124508d80c2016c5ed8bd307f62f421b3c06100ba0d9a373c3f92116116422d908705ea15441138ff5211a3be402d86e70d99423614382630176008c123508b804a006433f867d07b51b9e05e805f00b600946a881470dcd422632482d4a10f1b74454508590061d5c7c450838b620f6a328c6990ca2200236ec05b0a8e1b746c48547207602f405c806100ba140427a889709e232642a2507f8cd21974277507d99f21cda174c1bf04ce00d406781290f3e019417486e30dca0b547ce871703be412c101507b84da2ea281fc1c91f1130ce348903e8df71b047fa46dda0761bec36e850109ea3cf444b46dd80c230cc36e46fb8df60fe41fe9039004a006433f867d07b630c283acdc70316370a714c0311f2935266a48084902f05dc40b4de39bc638a40ba8de69bc705dc0b88de2a0e7170c1ec4df9825237e2700c06100ba383c0928e00a0df20ec836c05d00b604ea835c4350bd141961b58eaea0c714742a2502d837e40b26a0c38f1dee3504212505f8cee3e6a82ec38f08491bee05e80b900b61a9c2a286faa0b7200c3ab82d2a0b307642bd457f804a00642fa857f07b1205e04288170211414e2fa85eb087d2ece00a80051765414615a8fbca09b1c64372504b8aae15d2824c5fb0d6d411e08084d083ff306437181ff0de14116346903f80c2017425984eea0770bd405e80b900c201742a2868d097613ba6fecdfd00ba016c706cdad025636326fec05b1b3137de6fe8129025e37da6fecdfd024a383208bc117041140e605880bd0c6e12aa819c15d02fd40c620f844c9943328416d4fb3817a02c47d9502f9efa0452816c2670c191b263648202a0530b1c1a3502587160fec1f25023837e40861378202a0370f9c0568202a02f010c06a8076a01712041fb414d85020532803c0b7016a188a802c45520070e4c21e50018a22054a1cfc4bd073e19ba7ffc47d0bc20e7c21f47bb8ee21eea7fdc0890301126e0128019093612541ec4ff990061f542ba471f8e3e05ea7fac6a90d6d3fce2598fed8d2a19ba7f5c68f1fd30c7c3514fdf8c9a0b5a7eac3b11fa715642ba4f698c8e19247b44315862a3d1a404c3af0ae91d6e3ad873d0aee19143268f311e920b5a3adc75b10120b5c3248f309fa313d41d88c889f9f1fc43164fcd8d2a) (ReplayFast.packedGroup 6 0x51420d823502c20314425817d109236062ac8c669097212c0bec677020605f25ecc05d00c213ca42cc27f0c3d20fe33b807f0a3e0514353883f004e00840b180ed02be03cc6a1824f04f636041878a070d561c945ec893c82f724e450181ad02f50c3e35e8a55061e21620bdc17b1271365e34389f49b1f19dc4098ffd0e72293c6c1c5dd0c9a156419f89fc861f1a1c341830f13e9360633b86b70cf6194c6cb483f80fe366c358883f10ca00b40e8868310b21a3436248598cee1af46c78d82907f1ac433b814508361b0435c883f005a074411c8683153221644098f330e72200c52786990bba156452348599b02363409d841109e120fe41f8859035a05ea6cdc6b70ca6196433d8d7b0cee219401681cb04722a646cbc30f1b1e29546cacf331006364676789f49b1f13dc52a4d8d89ea13dc5094d8397be29526c0c4f709f223722d2c1a50b49208e23e88228107034c0414c59897631626bfc0571dc1108e0678422810f00ec0434d4d832a4002646c67f1fe5321601a8ec0974f00e45d347a781a61e9a29ac19b0a69186e0d0861a85d306841744c818072365a0a6c1a3029931be1418d4c8f9b069c3e64533819214ca428c07b0d4a1a9c03e8c851e32320482b8c6f20aa3234331865b10a105a635386a902d600a43528169018211140cf806c9a8b19cc7734c5f8bda317a619c6bb19992e965d28c33013534f676b8258998701240fc4ca58b6e17341fb4c33803a007c12480c3087d1b262c586c897df192c28c4beb82ba14925d9c07b17e92e9605a80b7049200ac21f4ba3890609fc06248898aba319a428c58b0b5222da3e2c8670cf21f144338bef10a105ee60b817a90ab076412c46e18cf21b82428c8510bf2222a12bced704ad2146459867910aa21442f885fd1111215603c81d904b21d2433c86aa90a319e442885ef10a92e7e163830690ab2e7c42a488991122e7e3708bea969f2e7c000800f17492c9e094907a941f3df40334963825e00cc52d48a785820d1a44bc38b07d1187623e827f0bca1872364cbb30d9120e62418837834e1512419ca0f15da040c4b14831969e0ecc59348178062205a417c0d5174520962cd900a90471794777460981ba18223e5c1cb0f95205e0648d4500c91e4e07a851f02d91c560e8866f0bce093a373c2fd1785186e23d90628c3303b480e46058bde15b421985e88aff1afc84a4551806634f2180c6190186186a088d07102a502f638b873680c71a1403140b9856a3b72031c5571ff23cc2028c58b2041006605e80b100be017402d83f900c60c0402880190c0a02e41ff803307fa385c70e8111045a377c70c80c90aa212947d984471c4a162c1138e13010e330c811455180ba006418080b907fe0fe402d860507fa38742bf8c5d0dce3be471140b980ba016c1fc8d9307f6363c2bf80b905ea017402d8bb10c0a3be2041c1770105146e25884ca87c71cdc10043679e8a153a174c51d02cd086632984f283fb062c10c413985c60d8a088d08b027100660318019024a41ba00cc06303fa006418040b99e7a40ec44b84f509f6229a00cc12707f6038c1fc806100ba016c09d84f106ce0f8c2a882e91b36062c088870d0e2a3eb47fb87910e56006405c42e9a1160ba21f1c8332076140441c40b987f60fe405e80bb00be016c26c8da3106213ec41c80b9106e162c6f98dbc817302f4058805b0b0a16cc1f684a7000e0e3c2238d971b72114c6c0401980ba018427883fb07f202e402d8025003202941f1883718661a4441884ef09ea13ec0db883902de05c42d6851b07b636520fec06301c60c041fc805d00b607f46cf813b03161e4c1f18465106e04446e08c330e1a205c4188ff71b760eb401f882f1b2e114c6c1479383fa016c031805d0276208c6cf80510316017c02d8da501c608b46d382670433034c69341fd80b6018c0918d9e80a3018c02d805103fa04940938dac83fb0c0402e805b1b1a0ffc70d405180b6014418081fd0f2636b20fed073088e018c02d805107f207ec5e481391afe00e402e8d8d01c636640c58d970fa21bca09cc57f017a02c422d84a518d6129a028c051019e034471e805101920c041fe83ff07f202f4058863d094e37ac22d8e9e80a3018c0198065104a1b8c7d286e500c600cc18083ff07f2017c02e805b00a204e44118e471c3639ac40b82190316038c7528465071e07f262bc18b14af038c08841fd83fa1b2a414c199022107f60fe86f0904b0c041fe83ff1d3d205e01280190fb31144776873399320f5a19ac253037e099c3da808306de1bcc39990191d82080416882e30669020e12980828dab066408743a5851e0dda180c0610daa3914180822d1c7d0c06031806100ba1b5470780e300be38ec7228d911c02008418086e31f4a295c72483a502de1f646bd8de28fb3018c6c886d500c239141d2816f00ba383c0718e0100be38ec18086e31f4a295c375875304ce03440588019012e094414883750efa018465286aa874b018402e8e0f01c6380402f8e3b06021b8c3728f771fee034401983f9021213143ec8e4d075a0e940428de7044e38dc77e807d104a114c72747d980c2009400c83d7088e116c0428de68dab1f640c5805d00c2063c7108c571b22018c097805b0daa0fe440b8ef91b6e04ec6fe81851051205e02e806118ae016c36a83f92071)) (q (ReplayFast.packedGroup 6 0x16c45c94755820612c433c855d0d0a1a7449084f102362a4c15a87551f11211e33c841b17362064633899f055e1edc2aa864b0c9a040c423465d8cd219742744a9f945a106c01288a10db218fc52a8a4f14a615c47998c67100619142d78a1514bb13ec34c4a01833a059e0768166911f0e74274484785ae133c0ea83a30b051b7681f8a848db3228405d841b0db21b7433c888f0cf221343f3c679108d1b7631f86dc8db31f9c5278b5517121b641d8848f1619228e32984e8909b36044c847e7909a19e4500888f0cf2228c52e899f09ee1f9c4c84a5d8cf2040c19f8c67103213dc3258c5294032d545bf89990cf2040c5cd84f71e462d9a3f3c5590bba1f9c402869e929719e46c08f3318ce252c4c749fb89ee3e6a4cdcf331032200c15790891e61252e322880318ed228623888a09293155c7b046d98cf22d9c4cc810309621b6426748bb8cf222245b148a9853e252205cc4b10171228605d88a9114122c634684e891533c64222839d0d4213a2450c67b1fe9226633b86dc90970abc16c47c982060404465402589120092341c02d059e0bd625f866e84bf15644258fd484330ec40afcc891005009635480250cfa18da012c0bb0432125422285cb004a057c11a841b0932031424887c90cf2097c17a8d8116e6106c33c8d811692106c33c8d810d06228217ac67910c2226434188a906c20bd212fc8a906c2097a454c6a9068e196431b47c9892a172c0af87c90c7e106c36e47c9945228cc49c8a03147a291452684b1035a13dc248854f14221f241d88c8684bf097c5aa48a19b5a264217ac95b0cf2040c6c08a5d05ea2b5244cc8991585086605d82189133360455f4219888a00a40b3819d073a1aa478c82190c6d219633d8cd0909b18fc150c6dd149d057e11a86c1054e1224222802502be1aa462486590932210c1a3415f86860e1205dc15f012a060461b842d0862056c0ab80950176098c83382a118a102ee0e280ba854b0a9413140bb83da02ea425ccdb0bb9057e0af8c2e8dbb360452440bb849e02ec016433f9b022e3217ad0851d9d097e5cd8b7f1522266427b82b502061b74767417b83ea160a0afc41b028a057c0bd86bb04be0bd433c88a11542211c42542f58c7e106c19f8a4e84bf0bd4216841b04be19e445d884d1132211e08186ab18ce1d7432682d485eb10b4432825e82f705ec17a86a70836051442386b691432d5455a88a1133121264cd810316ad211e33e8679108e360433c8c091561211e33c8da285eb05ec21686a708361adc12f867d0cf222c445d417b828a106c0bd8a4f05ea0cfc31fc6730cee28aa19fc6ab18ce1dbc326833f14010bd60a2841b0b8a363c38a417b8a3e10b435386b702f6097e24b825e82bf051420d815f05ea18fc4a586791152211c33c8c091032319c4248a9e9297106c4fd8a23147a19dc3558c670ede251e326833e91532cf44c18aab1143040c631463f885a10c431f88a9160518fe216841b114219e431f825f11462cf44c181030cf22064157888d03aa0b62451cd8116e5228620d894690c319e46c0881918ce2ce44bf8849855e19341a2463f914621846db88a0868b040c16a42f582be10b442482f51532369c1a2863f0956103427848918cee040c42f45718da61dc41e68a4a868b0bd42168da71296106c0a28d9d209e2a640a283451b7e19dc0a28d811122040c2b88c0910321b4c55787b70ee213dc6dc84cc8ae3051435e8d830ae136fe33b81451b47302455a4c63856e318c19f4d83982e36921a2c677068a2f6635586d30ede1dc46c143458cee27fc355876f067e0acc15e830d13e50bd62168431068a2c0c17a80b1095618fe31f894890bb006442e4b038472058c12f802d01be07d413142f5885a124c17a825e90bf072416c43458472058c216843108360d1442f8da2911f36045a443458472058c2168431111e0d1425580b117b122e627a84f716051a0e33b84f509ee360458145b989ea13dc58545719b022b5a1a2c67704720d1428f842d08621a9c20d849304be16e42b88683117222c66c088b0917319dc7cb88b88ae31ac433785bd0ae116e635885b90ae236f6350866e911f147c216843109221264447825e9b770ec46b44db98c9617724a4c1ef04c522466048948911f0174275487f803221fa42fc85f1122223c6dbc6791b0136960d681789093369428f86a7109136b608181ad1c05369e05a80b3049e009c0b2484b8cf2212a6d2c15f0a3e10b421886a702c608e435b817b1b47097c5ecc02d01be07b4131488d8542098a0bdc65317b1057e0a2842d086201fc22a8093011a057c0bd825f148219e4446867902fa211a4a3ca39061e28f2446cc09153d211e604894684bf08d40b080c482f72184423817d1119057e12f814502be05ec5508a2c9b3b1c54550c67918122a924a5c27d1af6067c01080c490932a644a5483f8cf230245504715944a28a4187c6751b0105ee20d8163047200b4448885f0cf2360444788790b05057e12f807f028a1a9c41f867d0b061adc0af817b0cee05f4425417b8b06074c0b188790059057e0e9865d0cd6155433e851f028a1a9c20d8879005a058c076815f0e2a350c13d830f0cee319c0bd483f80fe212441f4d9b8c9e0b524a5c6b70ca613b2425cc09129d212633b8145083621240be8c09129636044a448498cee) (ReplayFast.packedGroup 6 0x265c0ec85b3076217244b249838b5a06e436e8495186e260a4bdc97b1d9d260e7d089828dbb16b420d830f186e26422d6c1b9017616b455486dd020619dc484896f0d5221944f149098d5221945c346dd9212125452e81030cee1b722dac7cb0b6924260818a5d146613fc24a8c5912112aa60dc85ad08361f9a521c6ab0e4a290c6d24aa7820619dc4cd45b586322e7a2d6ca4f149216b42e58a548b5b16b433b88190f3216d47ea8a148b5b16b424a8a408b5b19dc40c880509ee16b24cccf9113312a860ec82b51f9528e633a869a94371cf47e949fd8d0a3cc24eec6791325270e51689b38cf2273c5a4899383b226722d9c67710321e642bc85570b66264a4d6c677132a261c3428f9693330ad4169498b83b2252c82f84c91ad125be0ec885e899f040c33b89c313b60ecc0e487111f121e0c4d684cf095e3f324b6c6770d561d744b6417d8102290c0be496d964a252e0ec82d8926b15647b048898f3215d2419c6771b011c567718522837302ec2e181b90e2a20cc61b89749067106c1878ba5126a25ca38ac1b90176170c38a8679111219e420d88328e2b106c2e181b90e2922264e58b1312da2d12419c30f13311b6665686aa83731b643608889037202ec2e187cb13fe20cc451c939125a25bc4c581d91f7522260ae8ff50cae148a419c41b0cee3fd432b86530caa148c0ae830f1112176c821898883731b6405d85c30d821f2c4ff841b1066040c33b8ba50f9627fc0dc48a1858e0d641a348618d262e7a0dcc36f066e3fd432b8c35184630fc5f385230d5601642358079028a0d0c392875d02f230b47c4818f019609b40dc4833934619dc2ed8c671b0218042aa88a110651b6605d85c3174a1f2c4ff841b0b96228c36c867710c2265c49ac15d030521866c08c670bb6263c2aa855d0c0205744d98b828db3228c05d85c30f9627fc49a8c3710c225bc4c583b300c61b644c948618836172c4a58860926b27fc20d8935186e24e249ac6770bb6319c6c086010aaa24d4419815d136716a432f8522914702ec2e585c30836228c4ee8abb15ba281456a89b30ab20ecc5e581d919b615e24eec0bb1146172c33b85c3083627f44ee89e3165625b45c349dd93ba1aa420d88650cee36045b886bf0aa527760d6841b0cee36040818ba50d5221946e389dd01022c8a4fec67713fa268c6c085b3106525b60ec80811a79228e20d80bb0b86286c0b78a3910c327fc354841b185e147c43084e90ca61a4435b86bf163a2dbc4b68b7490c3218435f88a30d6d28e620d89ff143619dc3e586a91472268e33b89a2947336042ed8c67147220cc30085550d7e30a42d44a1b94ba19dc55089a39346291450d83b301023242550ca5d11312a7e38881c905aa1e0c32784ce94bb040c6234a478f06134205dc5c30175290e0a28c2e93f31afc7fa49999e66319c44488030c8a2d0c2d98f31168d1b6625d86d892db0ecc0314833948a222452140bb804a27fc20d80bb097620cc4b6830f16a925b633c8b4511121b645a14833897602ec33c802513fe27e420d8833061e25b427486530d1a3fd435f899907661aac388875d0f06291c4cb84f71305291e0818a2f9b36133a4cccb2b09ee2c724b6c8b1061e25b41d98a2f02062662517c679197d25b65958a4712dd20ce25d80bb004a27fc4fc841b106613a4329868d0d223fd435f896d170e13dc5b7496d8cf228bc44481031706311c5b64833916225b44198b87148e262a419c6791112319c388864b0f06132c26683ad020620cc2da898892db2c8c4b68a47820628ce7b48f0c945f252c4bf4a218cae228a4ffc39908f210fa4feca47061e29324fcc15d0a46130c1ce8239087e3c2c0478180933b15647f8497b856a416a45dc4710955220e060836a909b19fc66b48478032220a41fc16d03011a760138029049e030c2224643817e0304554464184fa16be0cf83688b5b3d2c525402598f200922b8c4f70d3d124e24980c4868b19ec35d86b6867f040434e42a18cf20cfa05dc41b0e2a19dc15040258176009420d85710cf2190c41f8847109a0d144ce8f330bb6319c4bc88030c0619144ca85ad0b5e267c52e8968868b19e4320881918ce052c157864d068a2a92450c6910b51213633c8d81109a19040a58ab0908f19e420d8847114219e47998c6716d62cdc45d88030c8a16bc34c84fb15f1228633c88470b5a22ea423cd8116c120fe0128571108e266420d8ab502962fd43b68787178e20fa423c0bb004a15c4553897b166a040c3aac6791eb1190e33c841b0b861d546c08b490b861d5420d86791b022d844c8841b0cf236043218ab08eab2d545b3899908362ad4321c14b178e3cbc5fa4571804a02ec20d857113f228844998a29029619063aa86410c8617743dd85188eab204c6338f2d17dd15c605d80250eaa170c20d8a4f0b6219dc2b88a528eab106c38a867710263cb43aa8d8117b227f4517814b12691d564ff8a331272052c5e340259142106c54f8679004a2d6c5aa8f3318ce200c3228f308db31a442744025953e19e401280bb11421b6420d88470eaa2a842ed8f331032319c3018803055e1914326869909f62afc2d7834512d12afe1a28994955713dc27d8afc95433c645b38999154216c45c84aa182061a1434e8f31123a200c3ab84f11f12046c54847559e322e645b4899d0eaa))) (q (q (ReplayFast.packedGroup 6 0x18ae147862a83ef07dc16f4a19945a2b2450c8a10959313d45644a19883e12c450c8a1492e325c458641838096060a57fccfb068d2bde146828906ad2a1e0808758946b0dac79449f188f610fa4f7c1011f0127ae15a875889970c747a642ef8b8e0bba257c32f02850c360d8837685df0bbc2578f3d141a0c3450e8a13145628d452684b1083e132a186c4af05de3cf41868a0d0c7e27bc4f58d6513e127ae31f8a8715ee35944f54af789620eb4265851b083e1e0c7af89f2959312c456484ca950f35944f649ef895e3cf41868a0d0c7e205476789ee895f0c3417784ae946312c420f8a1989ea132e1d684cb08961d143d544af9e7a12bc50c8a3116d62ccc4b88b10946313dc58e8a7f09ee2c744b78a71075a29aa50ccf3d095e24165438b80895f2d045ad8c3f163a29f2186cf3d061a283417789050c7e0b1c35487111e661e1c4018a19095e28d250ccaf7141705140bf44af9432282c1d68f4b0b6612bc5184af7978e287c564c41f149d241679e8a2c861b0bbc57f8f3d16b619e418688a116fa051418d8a230e221e0c3c38be316322bdc48283ad208d0c3679e8b5b0cf22e043e5817f0e221e1c163814506862f8c5648af71686241408d830c97c72f1c599841f17352df63e58b3d86b22cf25bcc4b11da92c0600e802b07ad12be257890895ff0bbc57f8b00960f191c2d949098cfa2422580cf3d0cf22bd45a08f330a023e6257fc6790ae33ccc54388030ae12a1e5808b5f150e13ec4b74a87963e0eb45804a2395fe23d243cc4f709f613fc47945b997c63cc21a6c34d05a50f26343868514ed0bbe0bf815d079217e400f809107a20bba1e4c15d121a3cf443c834318520e8c1e485b10b6a16e45068a2d14aa3644401879d0a3628da2dcc67918922d6c5118b6b096216cc5c384f50b720ad47de8b06944719e45438b79144641445be4c4998a62d746244c53988e31265f78f0c95ff13e427e8afe988f2d0461fc50115e930ee5a08505120530a62fc8583182f089c111837e970f2a1c27a8a6896bb13dc27d8b0090f305640aa815d0ace15947858879170d28fe3428a4a94472d742588b3e941b28345098a3f09ea28aa506ca0d1b1a14045044a0d941a13ec5114c0994e613ec532490d9096170c36248f5921a23d427a8900905b00644164bf5804608fc0624bef8d0e1a1454741e58ace07942c14bd98aba180c2ec4ba58ce6365243cc54510f12e461668346970f0b34016815914852e0e05b8fe0859b0b34167802c85df0bbc2304b7588c203642554b6f82123de40db4b5790263cb476a4b458cf219245ef4b438a060d9a59ec695173d2cd605f81a71e51212e33e85f91fe91d0e4258742965319347e445b586b21a542da4b2180fe060a58ec6871e192c0e1478cb695fb0d248144ae5851e18a256ecf3506ed2afe1c9844295571a1c5484aa983b235bc82c8a9f8c9232a2542c1d911322a1236cc1d90db12a062fb8ff494bb19e460b4a1b83b2286a3acc6790eb124d633a8934948f0abc7ef4a4583b22262521cf1d068d28ee3398d65151928ce40c87990ab212cc4cb40259e7a009250dc8190f3215e662d85789367135c1d189b293b71a1459449ad8d2219ba4cbcc5b0ae912d625a804d09ad00962e5802516b600944d68996936735b47e949ad8b6e19e45a889a38d0a1a6a4cbc025145925b61d88fd501773e9c3ed4025817600942fa84ce8b57076478440258b960092150c3b307622b92012c5ab054200942e18b890cee293c4f28b9b12da2dfa012c5c301760a845c4802516ce2e6c5bf8b2d096213dc4c1c3b30b650a862e582a0925b11c449642a1854216ae24a85aa92eb01341ed42a18b860a824b8c3ad09ea25be25885b28ca30ad4328496587663222430c20f10c10c3e50d87ab09950a8620d896505420c3c33b8b7309ee3c343228c6692db13dc0ec8ec892cb0c3c52449398f561dc45e5492d892a1102451c4f7150116ae05d84cf88e211020bec0ff11bd02ee0be80bb0bea17dc20d8c37099e16ac58989751396020433c8c3a91330ad43d7c6790fe916ae267817d017619e42f98b49132617dc4e744cf945a05f605d85f513fe17cc2fb841b186e16ac45185f50be617dc33b817d1346040c4b784ce82fb2c84522817d13b516ae20d88330b5516fe3d784d08b5702ec2f98c37132216ac2df80810cee106c61d45ab817630dc2d585f512e116ae2d585bf017617d42f9810312d9201652387da8b8319dc54f45bf8b7e19dc20d8d808b7f02ec2f985f713bd16ae20d80bb0be622620dcc4f7147502ee0dc8495017616fc05d85ab0b82106c402867916aa2d045ad8af50da63f043b886450bb920162d58a2c8fcf200c3ab82d30c9a3b6a05dc0bb0b5616b651689b316a916ae0dc84950b5a16fc2d5436783620d9a2d5c0bb037216b440287e7133e16ac4d6480582ba148c334866d0f4a160c22a81808fcf06e424a85ad0cfa1bec3f388050b7e2b8a402c92d02061f9c2d685c10cee24e42df86a90d561d747c48805150d24e60818677148520161638804925b1f9c2d685bf14a9201633e892c8fcf16b420d8805020628cc2e087e71555201640285ac925b12ec7e686951c4e33b2402c6771032201452084f71e9616ac52549098d2a389a36ec7991fa916ce33b8f148b5b260c2d680bb0dba242461b8939125a) (ReplayFast.packedGroup 6 0x15e417787a9121a262c4bd869514922d245b08b451e1a3dac342891709962e124c5ca4912f616b2486c90d151a1a1c3398bdf12f713dc5a445ad963a2a322bcc5ad0af20b044bd8a3d13aa0b1c542497b92f6279c2bc497b92f627f42d68579058e262c2d689d8931717244ef497b8b5a15e41608a408b5b15e433684d50b5a15e416382c1036625ec27b8a2914f229144e5497b8af216b40d9898b058e27940ec897b1521262e2bc82c10b5a06cc16389fb13e516b62bc82c70cda06cc4c5899d0b5a26bc34389b2931715e433684d51315279e33684d4933b06cc4f3899d139d279e4c585790feb0acc3fa498b8af20b040d982c7131613dc516498b93ce28b23fac6750fe916b62ac8675143515e62d689d9131612cc2bc8a308aef2a7c2bb498b8b5a262c5bf45c98cea076440c82af0f3217224efca4514e5262e2d68a31036619d45a089d910320abc3cc898a8f53277c3d44a319e7a2b2c51885ad1682290427f88a7121d2b2e51885ad148219d46b2890d15112b261e084d6946316b451849fd920e06ca4fdc6751ac9277e0ae84bb186e0d1c52185270a8615041af802300562edc21f47a982ba1ea461b49c3995235a22d6cf3d0b5915e633a81d910321e6415782d30c9a15e21a6c2b506991ea62a18afe8ca3078c0f8802c8b5b06cc3d485ad13be270c2da865113ca264e5488a45149d194627b86730ab219444c98ba48ca327442588673134e19444d749df94161ea24e1ca350f5116b63d481b305de2d544e18b551a06277c4818a7d0a0a1a1c2d681d51e2d1ea60d9867313f61ea24f3c6730da61cf4355875d1e66200c6c88b1d131626ba3d4c673158e273c79986ab10061d743d48a2d03b2291476589fd14fa14145a889030d22132e10784ca8f5319cc79988030ef2279c53e83150d2a240c0d8837506921ea24f3cd45114e240a0d9c1b305de279c5c64a3582ba290c0ae802b068e0d7461b84bb0a82149c5fa8f27087d28ce1978c4c93cf06cc4f481b3173606cc4f3867513262952518c1b317011d063a0877894330b04505c32305b927be25e8d1c93cf06cc5cd8c7d03aa2c624efc35906221a5430347dd8fba3afa4cec4f7120f19d47cd477f884e1bbe3bf86ee915f19d440987390e8520ce4c98a2a8f530c4c30346518d0e19422e4cd6905b3132416c45ad8d323b646f041b38b5a06cc1778b728b5b16b40d98b7e8b5b19d40d985ad0b9228cc4e345c98cea1b4c39e8fd50b9116b62d681b31632076452046078f962e7a2e4c5cf137116b633a8ac9133914b633a8d60878f02440c24327856a040416a41b383660c361988dfa859b1af416083271eb60b6a0d9c2ef059a06cc1868ad716c230fc5928b89078e2e2c2e48b0514623cf45a443c7949219e479987f11d8a277a186c30d0a5a06cc1868c3f078e19d4369873d0c0e16b44f385c906ee26fc51889ce8b5b0f1c0d9830d187e19d4369873d0c0e107c41985ad0b920ddc50c8af503b20ebc6b44607943e2cb459889c503b217246b4837715d215c61d88b168a5b172c5cc43c7859a30fc1e343778cea28ca186c1b3059a0ddc1868675099a27144f2841f0f8e0e8c1d984d9139d133633a8b02861b0b3418683c7878e27421bbc675157a2b2c56f841f0f8e20cc1d184d9158d0c360d982cd06ee3cec3d48675099a14b44e289e511aa0c344e7452d9e661de41d281b111f224742b88902899b1ea448343778f523cec55e8acb15be23bc563830d89f224e20d9c2ef0d5228d41868b8b061a0bbc22382cd187e2b5c5b08f3d1712277c5248b490cf21c443c381b314163d0a0d9c6791e661de4388878309620a3c45988af0a5a14ac315860706ee06cc2a49069099a3fdc6408256861b1aa451a830d0b5b19d44f38b99187e264c529430d8cea0bbc624830d1e7a16b44f289cf0da61cf47ea87498b9e26fa2d6cf3d0f5219d435586d30e921cf42d689ef03b23afa5a1c67515bb1aac3a48ebe93df293c7ea85cf14290f1e6148a36861b312433a82cd15ba30fc18688d5134e20643db8b43137e0f1c4f789ce861b30fc62486751e661de4186891d1326237a186c28f06192b7633a890793a2241c1478adc98932b7c4da8675187e264c5034c3f8582341a564c1d5159130a633a899316cd0d360ec834c97c719d47994a358bea21923a1c5590bb109660ec874304b11f763ee8de0859b19ec0ae82cd0d1a30dc25d85430a82149c5f1843f058e007c51a80b501360602166c15d0cf61a3425d8527207610c45f182cd012206025f1c6a91e06290a190c3210d451f763a487dc84af0a3c12b4add83622b725bec67903b22de640c82af0f321eee169864d0aed05260a4862c8927121424945d7978e1eec2eb47f583b21fd2533c5cb0bfd284633b89bb8dba206236cca6713761b645084939883e0ecc49c851a963319d44ce4ac986561bfa177d03305dd25c62818af28ae30a3c2b8490d86260b72453c32905b90bbe2e382ee8ae3204c7748f2d0692229c5bc42ef8b8a0bbc1608f4f0ae1241625e866e914f051445345718b8a243479e8571168215c42e289048ae33cf42e282ef159215c45b38971165915c62e2857116362dac57c83ad0a022c1e5838f0e8f133ddc3c445718cee171458c8a310ae22cca58cc6770ae22c42564cb5b15ea2b1c339850116863594481831514f9)) (q (ReplayFast.packedGroup 6 0x153255ac46d037e1ef2554c41b0bd12a862f2843e953f040c7c44a9782061d62549c68518c12a166ae8f3094f734b40344a798bf6387c2c140838072020a534c12318ad299e04a8a96810f03340434a658d76154a531c0cb174d26ee35489ba86431a3c35d8320866b032419a41ff80ae07fa3e8c1270fa1293602a8fa8948b1b0c67447bd8b161ef40284a3f8e761ba40328005040527e64fc81b289a7040c269457b83aa15ea51ec11b027d0a9604482a48c3f02fc060861e946b0474277897109d90bd63fa82f48cbf197c33080f681ab035404d4a3197420312514cf750dc9247629085271742068406245c9923a172249cc93915c5288e01681591721286e25e83a094170b1c30349058d2a2412501cdf71c1a36624fec1a7068d0c5e0ad831693f712ec7f649f185820b724f1c19d01da047a4e5c19f02d9270e22185650726160a4dec9bd1c0637e46c449bd824a364c0978e10824b048c0928d9e937700ac01386a702da3e0c0608d5100d926ce1ce843c923b3024280891c93570d24184463f8cf218fa4d3cced13e213a24c9c2850c4525c623f83f692732adc1a58a949243055c291491d94c2299427b8a689237225416e490d8d261fd433748f586962ad2479c391112923a605a80b306d10bd634a82f48c2b185412348a7937213dc4db489585860b1401647f585921fd2421c52102d920ce4de89d709ea27323fac2cb00591f7623a84a48f531ea4478850515d51ea627f84f711e5126e02b849a8eb7288c47a8971167d1b7634a84bf059619ba26acecd09a916d62da86d996ba311a303c6951e990c1608d83048b932e1c53d45b596222d6c27a8b808a2f3a6474083711c8d11661a588e886c301645a7435f81de13ba18bc4c30a450b3651f8f3081730d6c4214023861e02e401181b30d86154c486848f090e125c4fd82cd09f621fc177835b062d0b360d986c30aa624342438497059a0c5e1c2827312723142166c48f06b62214177402383660c3c05c848f13f6008c166831716a6278c5268a3516150b3616082cd1a06246a011c1b301721b0c2a9890d0a52123c243849713f626cc18b80230cb2270c7fa40238366272c0118833028a2dac2588b110a2e1b743dc431783660b661988c32817306cc24a8f3d06be279418780b906be0b645aa8317149e076455484c90eb50c5e5aa84ff062a247216cc0b906be1a540d982d906c22e5a16cc30f01721a541af831708b20b6433a85b5149a076456e45b586c206ca16cc6751406076440c8f09055e0b6222cc69503660d845a9435f81720c3c22c835f139e06cc27d848f137d133608d831d1f550d7e0d9835f099a172427d848f1429133627f8315124213fc26688ee86bf0d7c2ac8a2d03b23b6c3248fca86bf1a540d985b5112a0c4c1af45b5858e2b1c36c87dc88b3116405c869503660d8433a86d30e7a06cc7ea87f488b302e434a81b316b60d8635d8fe886bf181c1b0835f05dd0c5e0d98317062a2d6c2478a1a862f1aec18b40b99e7a116445387a90b6a279433a8559139e269c4d789d10d0e02e23d4c8a708b20c3c4c98a0b0f5213ec50a8aa114d523364d584fb09fe23324d5c9b70a0e233a453c2c108b20c3c50588a71343268427d84ff11ed268657a88af8a0e240a22cc9b308b22e6c4fe8a5488b306cc354834508b228a44d989e50b9e22bc33a89bb137d22be4d089ab056a22ba514c1b30d520d1422c89b3061e173c5148a31149e2c3451ac1d91ae528c62e785c90cea26ec50a4a298f522d52011c3470046290a4d9c2c1061e3cf450589b316b6229c50dc92309fa2c4248dcb53123613f45854a0b891e06ca4fec9e915422a524fdc6a9036619fc36184590d6d27ce1c8889d89de227427449df8d0e2a4a4eec15d0a4d008e0118d4288b3116426c499d816a02cc1b5498b891a2f3a187cf3d061d24e6011824891330c8c626430f920e0c3a36cc1d5131516d64e581b28af30ecc2da430f8af20c3c36c903316b62dac4b783b316651b660d989cb058e0b0436c8b6b12de0ec43fac48f16211b664e68a2b148a29ea187c1b3058e0b044e5830f0b9e1b645aa430f83660b1c4e582c10566173c4578939113212c43fa830f076226fa44cc89913a124e651b84b1061e0ec450a48af945a3f2c0ec89ce8db32d9c25886d8913307644ce81d91132298a3d4ca2d154229f22bcc1b30f5222bc4e589dd12722d94258857892731ea445789dd0366272c49c49dd8f5222bc5ad49cb8a6e30da457c1b30d52299c1a247a98366272c3d48a3513ba22bc3d48a35036620cc2478b6b096225b458848338cea20cc4e649dd93ba2d4a457c7a903661aa436189c31ea91ea60d987a916b622bc4eecb6512de0ec42478b0a915f2d6c3d488af16d627744b783b1092226f24eec7a916b622bc0d985f50d7e1aa47aa8b6b12de27741d8849114251b6633a85b307621b624eac31f1865272e0d986a9068a270e22e8184936706cc1958c32933b0ec44e1493996d624e4599498b86260b6a4bdc215061524360aa8b34915f27a45718b9d168607540ec82df14a916d61d88ae68af32d4c4c18b2a8997180c45742ef892e121c06241b38af20bbc5b98f3d05de132c16382c1036615e44c544cb9e7a132c2da81b30af20bbc4c58a0b099706cc2bc82ef099619b416082c709aa262a265cf3d0366) (ReplayFast.packedGroup 6 0xf245e845318cfa19fc44b83e917a20e241ed448d8cfa19fc0198039007e2f445d583c988b60f52176c0750242090409d81430792087c113822d05da1232256c79b00d512361fc80d9081a104c256803f091912b65e88ca319d634146a380cf04ce1b244b18d570b1234ca246c671099212345e98ca71a12332c677806b019e099c0df89430dc61b943838f9d0e32004c07480e704060eec2ab8530891b132406c838b091a111c22983b70fee1e040358f8f164a2f5a246c48d00d62ee45e08bbd178a06fc3de80d317c2162423b8bcd095206341b88547189206d2246c6e30dd23e3c39790250a12118c242c54709510bb603a8143079208b4113821f0b7a0c7409d83f90482048420680d9082612146538ca3192e324c5dc8c8f099200fc0688267037e1ef44a1806b196a1b8c37485891f1e1cbc64f8b2d0a12142c17684ac890b03640b7805d07f2195432b8171091a111c242845307421bb40ce8a9901da2fd4016802f0fee01ac5e88bd717a61bdc5928f8f0f011fde37186e51f1e1c6437b8d47164a352a37bc4c915ce0edc1c68d5a8ddb31ec5da8c7f007e2b9c826806a891b03642c3809904a200bc3768c7b18da31a40df848d00d62ed2246c6e30dd63e3c3a9848d164a320c30e87bd19151bb606c805d033a2a640b38b03046a28c2246cd0918fe096c1b18d3687c3116c37b43c982420fe4120807502860c74246803300d61ba439786e51fee1b8c7c783e1030a04ec02e86570b7a089c11686ed02ea067454c80ed02ce148429484e307921fdc0bb87db994e2c9465543c987f2195433f86570746132402783a10a161424644802d079212b412281ad158216e456146ed8d6a098c1fc867d0cfe1a0437684c90a1624cc4b98577124d1bb63ed86ed0fef0fe46028c0b08122c9460346ed841a1bb23edc3f9199e332459284090fed1bb62098d04891b061433e867b0cfe1ad43408bb9175616f4113822d02ee2ef41318bc51256094c494892f124e132403143e180ea050c09d83f9024200cc03586e51fee0f8424681750dda1f6c113822d09c61fde6038ccb041a34223edc03307f201ac3728f7701ca041c3fe86e90e5a061435885530fb624942048967180d12360c286530cae2c2c24647db9aa62c7465143e18836061403a813b0ca6195c1f087db161613a23edc12107f200cc03586e51eee3fdc0c280750286090433e81750dda039408387fd12fe032440b808508961dd43ed87f720b22634762895292ff104c60249678b56205a492c67d0cf625fc4c746ed98ca2fb4113822d14c631a41298c708d3719c434d44a18ca6195c246c40d09d109062e68cd109421ac4643848d05360314120855285371ac4121c53f0aa5090614d8cd10a6e14f429f82430cfa195433f86b50d0209fc24a83d519d2138c7b1817f0dda17a411b8241087a2b2c00f817503f2259c4928cf112b9249626484fb180a341466482531249259e33d899e8ddb334429b86ec925b19ec33f868115e6284c08189668487321c66884a11a0e14fc29e8537018a090c376c92d0dda33a2683c6b10aa533ee35881a70aa51bb62718cd1024219fc67d8cf115ea13246a58d471a3e2c94118822d0f222f4468286ed0aa133ee33e867f092a0f52678ccf11a8e347c1ff823117a133c61fd84011a4208c45e94ce9827608c409e44a1894233462e68cd099b71a0433d867f141a19f441981d911732d1c45c8b70967313ec59c4cd18cf619fc2da4cbf863a28f257dcafb11722bb259cc50116711f5e33e867f0fad32de3588ec6995b321c35885530a7e122a49dc977020224ea654c4e30aa5324608c813a991319fc5ac497f8cfa19fc4b984f712fd321e329865700ba018427745b98aba180c2dc457783b215da63bcc891895319e0688c1885eb0bd40164beb886a2faa4fec1a113f9315e15c82d48f6b0dc413487b496df315c60c455b8d2a046c27743a981c6062c5b740d5808603520eec253002a001c39b8ff70e2e021c0ee855b07523d824a0c3131281184630883528d9311b43644c63819201a23bbcec306961dda0bac17518ca05dc5f6417582ea05c45f84c5b845e0e1a3dec46d07160fec3de4a85950a18b23a8c72d0ea131660e8824698af3ed41484c5384da1bc2624c72b0f2e1422623c38f08ca0f9a61fc03100cd30de05980c1094d0cf615e833c985306840b24c099eea1ca25efc1231b9d2f3e2f88344974f06947784ba5977e0f9c007c00f174300543064987930e2b4447781ab12b5261e5d089870352243a5d0c1b1035a232a3f3d017046515de3f386450aed1f9e3f38f3090cb1a9c4324b9988f610f2468c66d0cc213b2467cb9911a213dc4674b9f939a275c27c88d29733141427f89c6972f14bc0a88f750f85184e23886130bd12e2621d8520970f12fc277431186223d1a5bfc31112811d0e3b8874296cb0a9c5aec6c107092d4e7fe833c969f114c67846fb8bee1bea5a2c243046a06ca5a1c0531f6d2cd62d08406966300cc0728171019e0544514806694af066452b4b2d88d64092595c27b01892c96232838f07c9092e072818902a1074e125824703a617a258ec549031e108a585c0ed05d12c0e23884530b0e026400f823d087d1c1e019870695cf0e2c1fd84c9076d21662f288589597036423884530132007c21e454d81a201a2256cf31095a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20a44a1cf110f4520a64118dd1034e376c4c681a31b86067c0758dc7019e25644148dd51286371403d88cf1b96015c0c386e9183237244bf8356928711bc2338ddd1286375a4bfc8cf1b96099c4db4829904637440cf8dc500f6371c06781a71bb6068c6e180eb131a233c6e5818708d620a424d8f111b9a1ba460c89d892b30fe42098dd3006e283c41448239046045a4a1c3991049208e4ac89431b86371c06781a51bb6061c1b88823037615246ec48239286370c6e380cf033a371403d81a51bb6233c6e5826d00ae061c39386f112fe11ac6ee88231ba927267b287a6928725644678dcb05d609b46e380cf1b56250c4e449d9844637224e4cdc9136f088c6e649a38c6a12aa4c6c1a31aa925fe05280ad119e372c0c3846f1bb606940d388db1ba121a61278445066e21a24b9cb271b8d208e05280ad119e372c0c3852908ce375c1cc88db033a208a4b3c0d112c123ee47d8dd092c316646be495d92ba371a3c6c7310f1925766e78135046235f24accdd9026a371a4a9c21f1b951b3e10b8dce8413086c6e641179b9a00361168dce8017065c02a82eb00163f8c367901900220822005c00b001a045a49ec93303750de61bc87cc92670484094811f1b8524b66e38d7d1bb204d483c492b9b9e084c6e449298ba6093a112c2251b91249e008820281b7016c06d80c4924b063413486f08f9f099c7a08dcc8f1f1f3c691450f8a1e162c3c78f6f204523fe17f8dce91f70bec6e748f781da35ea477c58b08da3f6c80c83e7002a0142112c2251b9d236e6e18d55175123661098dce91af372c467c21f1b9d18260d188a9023e006c6ec83ff0c1235f2454cdcf026f04dc43ccd7d0f530ffc6ec46e79b8e06240c68dc50dce37422ccc2311b9d143e2c5838b08da0fb20cdc4e3194a376c255846f0336143a2c9c5990b25102620488248eb71d6c3d488790a0e140447d47f795b62acc1a58a8e8fb72a3456b834b15611166472845911dd1f5e4f489d909ee273a3e4c12d026604d46fa47bd819e40423cdcac512b2040c5024781919e2e7a3bbc17d12051cee273866e8d37334c00b8c208b73005c5d7455180961f5a0bec7c902fa24f2299ca7d154a0d2c5634531803a00ac1ed448d8aba3e121fac28f0eed0f267678f2b1d850bb62fd88a885ab19e4774429b8a4e30a42904241805a058c5c8417b8bf60f4c0bd4207857603e416a41c3a0c214ca0b3c5a90ba1018e31e8cbc807b3e3c3d8401780c6005c264803d0202059c27d867111ee16f44d1891882cf19ec491407188a6036423884a6807b19ec3408a550d0219f427d84ff11ae00f446c40638cfe1a045168063002e19ec33f867102ce01c44804167826204cc64d82311771018e0b3867f002e19ec59f88fb0a0e1ea42de80631675059e00b867f02ce240c33d867f16b619fc2838af482cf173433e867b0cfe16f45ac8b4916a232b45ad8577139e1a1433f82370b722d52038c50111e216f44d188fe80c71a1434d403d8d0219ec46e85bd00c6236a00bc017065e050c19786b118b5005e0b382ed00de005c3eb867f0cfa0f6c1c982310712090433d85d10452088411785851982338c67f8d211a4a06fc133846504063f5c1f6401782ce08c433d82ed0482059c038806f038619f42e88229044208bc660803d0b0a016c68f83fb1a42338c67f83f507e61c3c2538057037e099c14d844704061cdc7b78ff7010e2ffc2298d2512be01f41c6801701c2038c072802d189e31d45fa8f628387059c0e182311a3d070e0b382ed0cb219ec33f867109922bcc11882210c0e3f14530416785da14c40a181670482048433e867b0792070c20085d10b42166c113822d0b0a33ac6ab8cc91a0a408c7bd855083870484298824105da123403586e90e5e1b8c7ce83c908e6050c0b3867d0cf619fc35a85d10b42166c113822d0b0a070c6758cdd09922bc455c8509051e1e020e1c67d0cf619fc39d8203040e070c0df8cc909922bcc7c98aec8e7709bc1338d1887930bb4298814302ce090424681210cfa19ec678806b0dc63e3c7ce85d1043e089c1168585079233bc6658d090def06fc376c26704050f2644b83eb07d233ac05680150405059e120848d0cfe19f41ea845b088e0e8c09086ed07fe059c1e48ca7180e1b940bacff71901059e33f867d07aa116c0c2813b08a2111c09086b10cae11cc2718c910aa614842558167018e05d403286e50dd23fdc396808517e22c7460846ed8cfe19f41ea845b030a04ec228844702421ac433d86810cae01ac49686e30dca3e3c7fb86f709c632442a98521141a059c376817509ee257237bc6f719021f6a37bcc07164a302a376caeb020625821e4c67d0cfe01ac03283ff0192351c1e48c068a630bb4376853117922f442648bbd048219f433d85d10b0a1234090867f0d6a087c1168bc1178a015c13381bf04061cdc39d873f1fee1cbc3c886f70f361ef45d5826304a6021c1d789c88f7b11cc35880d90956129c2298bd700fa0e3436580e319522ec23cdc67d0cf6174433f86b50d022bcc5048aed0a120fd42bb87818a8e26dc25584a3011a098a37bcbd117a633c444b45318dda2ef412082ed0cfa19ec2e885850cfe0f542238bc9043e08b45e08bc504ce06fc10187370e7e3fdc3c880871756012c29887e917a51bb61138bc88a6319f433f853107f6) (ReplayFast.packedGroup 6 0x11946ee8ddb1bae147421e861b1b8e0bbc1418279050a372c6e68dd10b3236ac6be40db81ea37140508dc30412038401088230326376c07780db1bba058c24180c505ce03746e38dcd1afa04a40fe40db800237541028dcb0b16064c6ed80ef033202846e1820901b6003a077c2051b9600046ea80a11b860824077827f1bba162c005827d1ba103be4b380ee840b09ec0c98ddb033202846e18021104611d46e380c5031603746be81290326376c07a8dc5000237540508dc304120384693836100fa0ff46eb8dd30a3a3bb20ccc0211046031c7b9419391ae371c0c98dcd000237541128ddd0b1602846e182091b9e066406782048333066400742258326373413c8163044a371a0b1c0f51b8a00a4013807d02c6375a112c1931b9a09e449480a11b86066410480e11a4e04a45ef8205845635f20c9c96112ce02846e181990002375407a8dc5041200a4013800f0b1637740c9807d1bae09fc0b1c47d0bca093c0b18444832702846e18209033203846aa8d26801f2efc00783ec81eb02840a2865f00022e1a078c59d1bb9000607880f50142370c00082eb1ba209f4078859f0b2a0004171802900360084013882317d22f9c341836c8227350c6e840f1805211cc27240db8316371a000c47312c203c46e68967005200041fb8585014208246aa80db1e2228fc07ac5a11b9503c601088231e81000605083f901e23c4437485991afa00046e580f51b9a35544b3907881eb208c13a870a800316646be80f11e221ba43898f6f07f2082408780f51b9a029400040f587f2082407a8068821f153407ac005040103c62cc8d7d01b702846e180e11aaa044a000c2730142370c10480e1005200844118be917ce031406d80c71afa371c094818b021e2934788807b00021ba46e2806701e603d41ab40a1840a028413f8ddc8143081405080ef84e63732050c0a11b9609ec10240a192ce028410280c301da371403d80290326376c23780ef1afa08946ea80f10b0a10441fb40f192ce03c2112c9670b1603c6816822481df028402b80ed1b8a01ec1048fe31fb63f0c7b780ef1baa162c214805081df02840768dc500f6082410280c301e203bc0148be917ce0c0c1abc3f90f650c0e6018b430b0a00dc4ac419391f6259c4b080a100ae03b46e2807b04123f8c2718dd50f5223ba050c205016a03b46e28209004202840ca81931bb6374440d8599050237746be8dcb09c637543d486c8840b371c1818ddd11f603b46e2818908560f646eb83031bba00844118205018a031c2cb8dcb00ae01ec10480e10052009c1ab8fc30e3a1cd430785d310d110ae2158dd5040a00a42c284e5881a0fda215c3031bba00844118205018a031c2cb8dcb01da371403d82090b1611b46e38189177e2572214c01507d90f661818ddd08d200844118205018a031c29a8dd10b2e372c02b80ed1b8a01ec077820901c20f646ea811d1e360db46ed8337032a3e346a643d9860637742cb8dcb0b160f62181c0f101de2fa45f384290e76081421586210c4a208c07685351ba210a42f28dd7004203140638dc504120384181836d06d60cdc1b7829d1b9a0a543a68f751a9a13946ed442b97ce2fa407780f1085217946eb85850b460f646ea4429840a14d46e880f101de2fa45f3859313250f660108823040a031406385351ba2165c6e580ed1b8a082423283d90312371a1ecc07b083a2e941718608840b08142cc8d7d01a2045a102c2050dce373a102c47101da371403d820908c6165c6e5805706ae1c7438182050bc203840138dd707b2093c19b8d4d08510f666eb846300f6082402b8703040a3f8c80985d318be0f64288842988ea376a1ecc4630052006c2158429071e0e342238dd51ba60f641fc840b1259178623180e1004e1204241847d1baa376c6eb85111a9a0e3c36745358b2e372c02b80ed1b8a01ec0778209004e0d240c98535125217842318481090611f43818dd51bb6375c1028511071e1e3421545e18a6a03b41a480f101de009c5f48be70bc21f3c2f189ac8bc314d42f080ef01e2188c5f48be709ca1cee2f1866e8bc314d449480ed1b8a01ec10481930b2e372c02b802901de03c40108823018a178438182050692009c5f48be71bb61cec6eb85110f9e178c2e9866f08560e3c2738dd48e77179429184448bc32fa45f389511bb611ac2338dd51bae178439d495197d22f9c2718dd512a211946eb49518c4212647ff84e50cdd24a60108823018e409a29ac0ed1b8a165c6e580211046377449480c7018a11cc23a84711baa376c6eb85110a691e362e987ce8a6b3bdc3c68534925337740768dc50326165c6e5805700f6082449488fb06ae3f8c3988fdb12a237542c5895d97420fb24a8c0ed1b8a00a4010882309c6376c29a850d0a22375c4a884931df524a634880ed069203c4077802717d22f9c33785690f9d23ee07780ed08de11b46ed8f1b1ba91f3e1a3824e8b2f23fc2cb46cf88560cdc494459781e203bc013821117ce2fa434885970cdd082613282091bba009c3e786cf0b3a0842367c7cf0d9e373413488fa84131f3c13582088f9f00846e5826f1bba208c23b87ce8bc311f42f08eee8f23063c6e3473f84f2409a035c0cf026a019a003c73f1f3a1e4437183e7000e01aa4acc4071ba520a64ae8dd8904725844118dd10346067c6e38dc301d6)) (q (ReplayFast.packedGroup 6 0xbe60ec87d50eae1eea14ec29d16b90bde155838685d7062c0db416b82621ff20b2c12f1661018603088f2815705940b581a10a41029628487b10f2e3e3c39583e5015602940db42e988d615241f2803d0a110ac620688068507119c2a4852e84f7100458e901500d509de072870684eb0ff45d68b2484e7014c1338f948417082c30342138a7a11cc27842098bee2132102c6bf033501be4c38e46808b1a441078f4d060a046c505866d0cce196433584ed09de23a423f81a707e60314486827700de011411941ff8bde41aa0e6c02b048e093413f8604838f17d4635419b8d4a33d20ccc89505bd04fe1e784d6808b011409f419183d625020b1c5fd04c5054e2388f7082771b0c1c141398ad2158c2e841378bee17f425341178c06189a08ac6a9203e0da2089c5fb0b05043e1d1857a81eb1acc23080f181b2025a077c6a917f902c633b8ede814f115455f409d81a60662010c1770f69003e13c863505610036229809c80170244511400388aa3f82000c8d71b9e0004133822d1b99000600085990016375c6e380211baa00346e18d7d01de372c00186e31f4a3e742068ced0b0a249c3d1400b801a370c2cc846908ce003a001cdc701de372c0068dc30b3235f4094800b014e00040108dd5018e019405880031ba63bcc2c28943147d03be0538001004237542d086fc814f000417180a71b9602ac0068dc30016031c2cc8d7d1aaa3dfa053c2e3015600346e1800b018e16646be88d91b92371c094902f183100860068dc30b3211b4235800f9bba00846ed400191ae003c0068dc30b3235f400080f11b9203d4374872d014e0dbc6e3818b0f7a1eb40b7807b01dd029e2cc8d7d01e237240df800b018e003c07a86e31f3a08041718829040600346e180a706c607fc0c88dc481eb03c46e485991afa00d4006800b018e355403240f1844e373a053c00d1b86002c06385991afa01ec0538dc502723dfa058c5991afa00dc00580c70b3235f4000882304120192007c8d7001a370c6e881970016031c2cc89731af9003600580df1bb237340068dcb04ce16646be800b018e02c40078dc702761cb409a80f4816316646be8dcd001a372c087872b001f003c6ea84e31bb637646e685991afa002c0638dc7026a063c2a481bb1b9e0dbc1b88dd105fa2672007cdcd001a372c133800f0dc63e3c7ce80b104f6080c00a83e88163166443c400f8b3235f400580c70002208c007811f024222a483c400f8b3235f46e6800d1b96002c06380b100022fa45f38695001e376c26e8dd907fe058c03490791b9200dc17481c70f1e374a007c26708d61e4400580c704f6003a006c0011046003447f811e801b002c05a8be917ce046c0068dd509be139c0e685a104210036090800b018e16646be800d0dc63064495400d8242002c06385991afa3e3c6e781370426372460c81150b0a0fac23680f08017003413a8dd50016044c3c88dda8227138c83a400b8016375c03e82751baa11cc0308823022e066c0894117822e233c6e5826712ce002c6eb807d0b3235f40a982751baa11cc1818585027637620cdc153022e233c6e582670b3235f44b380530002208c306841d000a0b8c1758f95040a370a005c2751baa09cc13a8dd50b0a0fc46ee82831ba209d46ea8153022e259c4678dcb04ce002c6e184df073211cc2cc8d7d17d22f9c3d982e9147e1cc40cd42e98002208c090811f05f2373a141c2751baa11cc03088231a8509ce2068cec82a7208c13a8dd500c2118c08b88cf1b96099c4b385991afa09cc0a9811284e709d46ea84e31bb611bc139427b8b1609ca13ac5991afa1ea408b88cf1b96099c2cc8d7d12ce1b24139c00d1bb908ae318862e844b104c22884a6841324cc6e342058242047a0ccc26b1fc5064e5e1837e822b04546e182ff0df9045637181931ba23e940cb86fd05c604520c9c2fb0df9058e01a80c700d1043e13389670002208c809901920f2043c0908d5505c6047a0a9cdc3032e236a09dc3ff080237547798dd28223158c2c1400d9b9e254c0068dcd1b9e371c4b386330c022f9402b82670462089c6be8dc9037e376409a8c190dc61bac7ce8753040627242c28dd1103a376c056861d1bad03be6bd8dc481d70e4420440db871e0fb2056c18f1dd5028606f873e8043371c6be8129014a02ac05680a100be00846e58dcd1b9e036c6e8837905c63dfa06dc0a50156017c83d8dca8143208c06d827906a100860108129014a02ac000882300be01846e58dd50f3e36ac232801905c637446eb90790f9a1ba41b780a106da1cb40758dc5066e24f42a380ee81b7371c6be8dcd0042118c41180c501b6372c09d811117aa1674310411185c6371c6be8021021a02ac231882317d22f9c2a281110d2a143425d80eb1b8a41dc0e6870d1eea054c19b824f0bc627ec17b8dce8277167437e411188c6208c2a2861b1bae11946ea85a70c42376409d8c99093e172c3ad40db804204a405280ab015a0004411879f1b56373c1718dd10f9a0db41b7837b066e036c0758dc501de151c5ea893d103a1cb407ac585147d03be05588390a1a04443d140db88c6208c062800117d22f9c1a080a11bae11946ea84db09c2168c3378ff50bbe401a050c18505d1008614182851b9636ac6e840019046008401480a11b8600046ea80f51b8a036c231846d08d6) (ReplayFast.packedGroup 6 0x37fc2e4410f821e1a0a0e4c5bd0f7904760e48311023a07260e489df18c1072610781c8860f0fcc2d4420f823a1f4481b8b7e823b0afc3498313041e0c1c18581a3022a250415f86930626083c1858681023a27bc32841c98b7a1ef447e864711de236c79e885d07920fd440683b1152225bc0e448ef89f60fd246dc85d11b50fd679e885d154a273c53e83f5158e236e46b83a9064a238c68983f310f1191e2de87bd1e7a191a0e4ca7f0392097a406c6870d32200c40688db0efa27944778ade91b71d9c3ea8fd511b5191e32388af89f622ba47ec5bd0f7a3cf436c86479e1e191c3438aab14fa25b454648fb83e20b8247acac9027d23ce1f9887e827f04fc3cb48ef851e23d41b948eb95563182471c3290f4522a66ff88a887970f2c26a48e189be14fc29e849d091602e414c87ce91bb08e401648db954a3b0c563456b8ad6286a46cc1a71a2509861308d1691af07c475e435f86be19ba454c8a909ee141447048cf853e0ea2464c1590059231e7168e971b523a6c7208e0711871444311416182c222d4292866d13f922d60b085269153238c27f8a728a2b12c428a489596a213fc48c488f96a213dc5bd41b98372289a442ca8309ee29da1e4c3c91519220617081f10f4521fe33682c5113921e60d381a309e10a7605a80b3016e0db414e486b85860b7a434c4fb075a2c1a06bc0d706da1f3a1e4cad707922ac242ec32913e1216628384fb11f9211e01687a9120920ee25f882290730a7c1c3482d8bf63bd2414c0b5018612a236ec67d0d4a158c36e48238d2a28d22ccc5650b31208624c84890189206e00d809a8feb055c0bf47e9899e01b23ebc1a70189011618e8044895f01d425747d186b20c6443043a9865e0e1a091c123075113ae27884eb07e633b23e7c6c307091f3658887bd9bfe29aa3ddc6c309cd07460e8824c8e3f19d47b046e786d219fc37345198e3e14621f2c4b307c91ed60cf817e85530aac154401980322e8a316c0190c590bd600c82f48bc700642f141ed803207b21a8c01906a10fb600c83ec833300640cc40458032011214ec0190539002e00c800a8f6700647d740a180320282120c01904811ea600c8c428553006415447a38032246a3cfc019144502e600c80b889ab006426a479780322252177c01905dd1e4600c898a8f1f00643fa44938032124a328c0190ca10efe00c83be8f1b006462847778032350a3abc01914891d4600c8bb68e93006440d473f80322082173c01905cd031600c80c489170064245402d803200b22bac0191d990c0e1b0830300450f66340819a81770ecc1ec86450c8e02ec2ba473b92ca312a398c4ff0e611cd626487588e6325947cc471d81b2129a389c5630cfa07fc31887e28e170f4c26b421d89060872260c01909822e24016435580320d52383c5f10d6d0f762e383dc8e070e2c55a4325864a04ea1c3c6c3070d1b9e0cd81b28d9f279c16f43278a1a054202dc5fb17f9006600c805b116a16f444241c98836257a02dca931186173c3678a9300b60064423832b063e21ac0e4904510fd072642e8019110219d4836882d03920c9a367ca930b8e1714423405d812a058a02dc6cf00ba016c0a0883a8d9f017402d8a028d07135c33682dc8cbf19d44a4464b865e0bda31ac9e71a05059e10a81668c5f17a413f8c588297052c609462d8d2a13bc83f86650cda0bd2314c6750cee2d1a17ac90505e9130e02c846d1fb9130626184c10059188e1258a290c1511f623e8aa08c270344029826b08da3e52308c0b3018212aa2bdc57b129d16662cc8f008c1f13ec27b89b88c1b07647c344f996b613e45c0460b8066033c09780648c13037c255460786263d1a2f1c66d096e12e432882de8bc3155c404430982360c7418445df810e3ec47f245a78ce6266a2d1c5610225167e0958d8482fb05f43bb897901fa28b207bc11d01ed16664b8907e8b2f3bec4d984ee8b2b25140818a7c809b01342c087e883db07840f6802c8523034c1488751037515ee2bd895a82f329740bc45938b2624ec07f80fd1455164e48088c90206237219ec34b067915ee1a589448a8b0adc543452f897614bc2904535921623ac0d688c68a5f12ec6178a9909d5139e29b855282cb06240b2427b806e09ea112c471044913962f58612804715cc011430f8ae60c3a270c46520b9076e06f81da89bf1b0c2a942098d820822007c0df001d13761948fc689b71a945e7449f819230fa222c03118c510e62388b4e885711f442c424b82e2092a02fc05f165510a62f58610883b06747b143e181b20f82208c6770f8d102607187d0824f0e644474125824e04921f8c3331865065e02a81971f850fb60cf8d4286fb0df435b43eb8a3a3c121f4c27f0bca2fca1f2c6730da63ccc39e88031e6219144cb43d9876613dc63b43cf8ce6206478787990c8a20220afc15f0d3d0a2e145860b0c510de6143862c86d317dc5fe43638da616cc39e864b0ae90d862fe8ff4857719f48244179820605e2106cb95173a180c5cd41dd80f2014c0648e2883b711dc4d140f9837e015c129803b00f21cdc0ee8ff70e2e1b2c10681db057603e43ac4357958e040c4ad4351923a10e4062854312410d062f4827f0c410846119828104210c1633b8f1e860717bc7fa41118bda044217ec2fd0e92151c3eb42fd89ea273a17dc67916f1))) (q (q (ReplayFast.packedGroup 6 0x18cc0f8424d8ada09fa0f8c4a308ee07c2107c61b09e507c641485bd0c41027e57d8b39117101be04f885d00dd027e7e3809e83c71f6c49c85330dfe0ec426887ab0f061cf44058c450d3102ae1e785a5168d027e04f85cb0b86027c1078495042202ac04f81f10b9a1f341ea862906ca0afc08e81e3127209341e78d3506490afe107809f040b1a0410241f18b6e027a0f1c11d12720afa04fc06f11f6027c0f181f30702238a0f1c06f041e027c0f880ab03c630cc108811d0c5208344f48b9d0c562b8a0f1c5bb042201bc04f81e3023a02ac3148939057e047417081d516322e6a150c5370a5d078e47d891b0ad20b840f18634813f31cc1078c33013e2e346ff8a8c849b075433a881916323c243cc82a11119027e04f80ab0af2173c17081d50cea20643cc8f090622343c322864d10623c3c12684c707661e8c7dc88311bfe29b23d1c9db10621a245374579841e30cc2e8809f8b7a02ac2dd87cd05c2075404f87a309f615e478447a394fa37fc5ad46ff927213ec126cdff14f9027e04f83cf1e11083e107903704990746336866703a10c9634082db0cda074633081d0841f083c0378f670d1a1acc44086a50d0200ac014801f0ada12f412383250c5e02fc06183991fb1083e055821105c207540f98629041e047449c82bf10321e646f08b9a841f083c03781f183e20b8215fcaaf15160af415f420f85c202ac10781f303aa1bfc2de8629171a20643cc8f091a1e20c2367cdff0d9d1bfe10786a38b7a228a107c2e103e6075405587cd041e1a8c3148b9b10322e343cc8dbb16b51a8e37f86a2841f1a8c2db80ab041d1bfe35283828d470b840f981d50dfe24f417086a300dd1bfe170806f023a1a8e25181f183e2078c48d86350ada1e8a31ac5ef0fe617a2126c2db058609322d2c3ad07622c8a1e7c3af07622c52107cbef041e3c3a191c32310321e645cd8fd517190c9614d843b11c50afe7838aae813f0f3c4808b1680df0b840f8806f10660b72037c8d113e23f1c03782dd0cc2027c0e3c6bb0d45027e10882e103e60b740f887970566199c0f1806f0d02027c0e385a514060afc19245a585ba0b14330866d06ca278c2d282bf113a04744ff8939118d027e0f9809e86473c1c55141738d4a1f8a07ac939041a3a72055c9e705b901be7e3806e813f174433088f280df27c431a82e105ba08a410886ff03e21e5c16286610cda084403786a3064621fc0308399015603d404f817286470c8c50146ff8b9601be3ad806e82e70d9422c8173119518d617082dd0d0607c430ac66d0cc20b144f9879687071a0431b4325823a116447389150cea3c1a191c611023d0b0616081cd0f2d0c4633a8ff083a70fdc8058ced0186074a15fc56d05ba27c4330827f073221fa13fc5eb0c2a17a2111cdb507fa3aba108c311064608441c38325053214fc03a81410346088c37f421186220c5410883111286226429f85c70c6a173c4518b9d041a18a47b2421194320c4419182bf11320844191827f0d663d6a13fc1eb0622235c471802b04fe246c49d42118a7e0c4403a832304220a7c2de880c84233c5c18888d711c614fc03a832312560844330866d07de13a446c838292573c5c330866d0622235c471856d0d4a1a04359862f12360e6421d8437125524ee4148246925719843368597174e13a2108c9410a7e0c8c2de821086230c8c16e893b062207c4495414d829a0a04806494f89fe243a13fc56d04fd25161a1817e84ff17a413f8d78928716f429f44f989f2248a49ecb9b16322e3249dc32305b62dfc29f8661081a21fa499cbef1e6124ae419853e91a308a4170453f864624ac1c3822312560c8c1c38933053224ac19182db0dfe14fc0d188d092670c8c09d892b92560c8c49981f105ba1e5c50c81eb039924ce19182e09257226425142bf96fe0afc08d892a925b201c3ee84f092571a544bd492988ea129a493d0030681233646689cd09fa234a492c02907b51bfe5bf86ff06d92476811820304ce3a4248dc43311c51fce13f824684230b6c161821087831fcc25343818bf20f0c650421184220e0209fc3c1027d24360df80f90dd90e8633583a09217030c8074805900a412a480c3b106c719dc1b148ff8d4e0aea47ec7a911eb1e3c64648ef97263b144f048eb903231843cc8c44823b047447548e58c0218aa08ec11d11b716c4451cbef18c104764518c61023a2fba451cdff1e7a236c7cf89f514fa13242d346cf914629d21e5c4fb0e75079e26c83cb03ce1b3a09fc13f05b9236e49a8a8c821f043c17048a783521b9a1bcc37900b922365a58b130bc22bba419c66110fe0fbc3cb47d1854617dc3e8480d8dfa08ca3f3c68118d5178e2f184d68fa3098c37e87e68dcf255c0d88984827f19b409f45998ac21662364c6a90dcd02ee27b80ba8d271a9c3f146298ce618a2348c05314f50cd6018833484e703441394651832a2e5a208c3ad08210d4625d835084eb00dc13a4283831e0a0a13bc13304ed191e06989248c1f03445b7426f84de1b220c8c1911065049e346812687eb1afc5404191914e183c28089c6823b064426e811c811b17f4046888c87930a1c54243078d2219ac1838796852f0a5c131431380ba0a5e14b824e861719b447a4191823a06442de87bd1f3e3184283868711c902f605e8202823b16c42db811c841f) (ReplayFast.packedGroup 6 0x30424188428587189c225860115510b0679e82c0848f04442b182468583013c6308685132a292c5538b50857f1a144778ada84430c745058221197d0af61638308849b171c79e824c856712cc1e2882307a60f1447e424d9f3e268412688db063608bc51e424d9e7a3e7c34b85b511b63e7c12689a08543272c148c81b030909fe26f80df1251098608d8598849b0c6c1c34247878a0f4c47a40bd8ac604441e988db078a1e3c05e422b853e340206bcfe1016a035a111c4f7163d08662ca85a68423365c63041c3838621d2102c26906e20a420f9c4f7129d07ae35f8cd683cf13ec28d41e3885e0312024c04904c102be0578f9e83b72dc44c781ad15a9074606f84a4827f180c6f2412b8b5e0602094c2fd13ad045e33a87e081f3091c0618926817b1a946464081939a2c54040897681672a4c44a404f8c0e013a057cc610d0a1a1c442406f8d0e1cea030c8a9120d013e02785c3042201bc05e8061065624e43ed804f0b6e02ca030c0f9009e018435f8211017a0d94037832b171a02bc1ec85f503b62e6c599876b0ee22f2c7b6841b12be2daa057c0af0fcd03e60278061040a0472030c21100de0cac05e8061023a24e4194811701f22e0208bc21100de0cac030811d15c503e655b8923152a06c43b28ec281672fbc51c40618d4a0e0c027c06f065602cc08e8b9d00de0cac059811d1736013c1068b950aba01842ec404f8b62013a059c2110166013c2e385b1045601bc1d1832b065203e449c8b11156e2e544918ae3152a0af4344833b0ed21d9c3b087950ef20bcc1ba81290256101207cc8db009d02ce02781f318f901863f287f1022d013e027821100de0cac05e80f900c2079c5ce8939171a02cc4f440f9817a0844037832b0c52018455b8ae3152a1aac3b78ec280c3018445140bf91f2240c05d890e817b01bc1138c7c816714b457140618b7a013e037832b0ba201bc11880bf00c207ac037804f045a0174055cf3d07a9018602780bf00de0ca4113821f18fa0b7c79e83d501560b1433586610cda0f1c03085a90c3e047c27740ab858619ac31a84350165013e108806f0656013c0f58c7d0f9a0d9405f82df04a2178c2c282d1045a087c02e80bd023a02aa05ec1eb00de08b410f85f104c6023c3cb830707e610ac13f40ab927202ac6d88e571ce23a1464281bf04ce02f2027c04f00de1a041138c7d03a20b7a027c569017e01bc113821f05be1984027861708e616a2027c2df009e0b046598184809f013c048871c817f01bc10f8227045a078c108832b06523cf463e87cd06ca02fc07c83d5027e166c10c811d015638247568db10266248a10ccc7d0f9a02fc1b283d5027e0b7c10c85f106a63bec21d82a084330f541838587009d03e663e82df056603e43e680bf023a18a419140f98cd6198433687cd017e0d942c286810bde03e413180930f2e1854302859b027d03e62f783650f9a02fc2ea862f0f9a02fc314836501f222bc10c40f99ce63a1c72c8267037e080c07c84531bd9086646681f1123e358447641f189fa2d6a0f1c06f06561744037823103c502ce059804b0309078e2c2806f0656084436283290d0208b4113821f0946078c0f883610d8a1a044358173049202d406184aa83e31d6c37c86c50d020d943e681f102de3d540b9811d127239cc7438e591b6a0cd422e8dec83e30d9405f8e731d0e392c72c8db504ce06fc1018f9d0dc6182c70541e386160b7a0edc11d156e2b8c7618a94827f076c09f822283b73aac6d883ff1d5904fe20083fb1b6502fe2bd8533017e078a087c8bb08c102fe07f845880df27c416e806f1102007c330866d017e043c17081eb01670b140c282c102fe026c059816c821f257c29b8881073213a205fc9f1017d03d60618882817f220407a81db00de172c2db85c3043202fc08e810f03e20e8c09f8629171a25245ca41f181ea01bc10c821103b6173405f811d03e2170c2e587cd06ca1a043418b8d16b60ec469a8636821f01bc07a821903b6173405f811d03e2170c2e587cd0b6e09341ea82dd02fe0acc0a28b8d156e043c5a987d2849b04743418629171a0f3c4a48935171d02fe00f802900561814126843b017d08662db82da817f091c05a80bf013620fa0f8c2110b8617342e587cd0b6e24e43fb87db023a17ac2b685e907261a0c37f853304323d2a07ac0f500de00ac0ed8605039a07ac18940f5842207c408e81db06ca128c2e785bd01e909fe33683a083e3076c2b681f10bd217c4015893a83e301bc21b843b005210e425480b3107d076e03781db03e209fc4408391070109fe44081db03e200ac1cd82bf04fe0fbc1f99007100d09fe214827f05b707ac26e85cd0fa10afe0ed806f057e166c18042bf8736007c0f8848107e60afc1a085f101360612115c1f3022107c61cc888083b708441b281f1045601b40ed85f50695076e11581f100de0b6c0ed85bb0601076e2e2838111f604fc0ed85cf07b5076e0158397077a18d40f581db00b90e0653381cd11010b6e1088365045601b403781f10d021b140b98f5506020b6c22f818485b715ac440422b83e20b6c34082dd0cce08aa1a5c6311ea90b6e03788810866047421880290602187c1a585bb04220d9449c86c505b63d521a5c16d08ae060216dc6670baa08a416d4325955a2b441a58a88857f02d405b862083e3)) (q (ReplayFast.packedGroup 6 0x1bd4233807d0196298c0da81d715ee095209dc6ef0109005623a87d6800f19d40e6400588da162c0038051002a001425683e680eb0cbc1558299055a0b9c23a873f02763bfc254807505821d4210dc22f1b5e162c10d8da0858306940a042a786321d5a152c1c913490a7618c835906fe0c6410d8b3c852f069c3bb42958cfa211a148c31f10c107d67988685161107a60fa81e9005909fe07186d481db03b427940a1814213e2133c05900fa11947f1424389de13c425d8f1283571b9c0d588a7159d088e0e2804f03f102f635385ef017a2fac32b8ef88443156476a88890f710876301874284271b0c28942118cf2217a099c13310e904964de87c9042204940988d8a84231f242cf8d8681f32c1407c8ae88417006c4924209873e10f207bc67d07860f442be878f005a0bd40b480f682f719a40bd857481ef0b2c07b41f38d1e071a0f1cb9b172a074e2ae8de4839b19dc33c8a2483932734081892e821f043c25141a396660ecc5ad419381f215c2039c1d90cea01ca09cc2c9041503de25f80f682571a943834119811e0612089c04707b5043610c8c79009e084206bc0bd0cd2044a030c04f00c102fe18b84c0814307cc61d40739032291c188406f88b60612030cf3d043201bc039809503022f0c030407381ae043403985bd0db101ce039810d01421a7c40187d5017e3f540e4410d81ae02ba050c2c1149d022e122802c80e70434045806f0bde1a9410c86970ae6028432a8f250ade15a437e812b06f60df40398193046601d409c40738bde1954352812b06fa3c941bd856f032608cc09c841700e6046421780b88327330c0c2412b8ade15b400581848233118420c9016817b10d44ee40a1821a0864050815502fd028608680bd01ae0864197806f01423c9c155819281430464050837f08ee02e208cc5ef0bd22d140f141138d4a10d40ff8beb02ba058410e410d81ae018405e832f1ea6242c48386d900ea05040d18776817b035c34b80bc80c30184197837f065e035c48386d900ea050408c80d70db20a64249806e817b241c089878080c3035c030408b80de035c10c85ef0d823c9405e862506de05bc34b85730b9a0ab451985b70db213946958d11044e087c1188cd319ee2f6c01a833504ce03446078295011602443a790130a9a043405c8cb6821b17bc0e681d307b603be1098d5e81af08640378c7900de241c24787bd09f602fe5168577139d01be03789071e7a088c34b85b5095e02fc2828731168102ce122879e80df02cc470806f053e1f3c26f81a704fa0db2059cf3d00de233c05940bb8c3205fa059c9a11f3d01be10c86c3016615cc08685ff00de2ff4077866509ae090c06b818480df02ec47080bb043204ac03740bb816615cc08685ff0d8608245fe80ef109a02ec3f44209816609fc037410d821a2384059827f021a08644a287ce821b0864086820902570aac14c817f044204ac0d084de84431fd42454209821a1b0c3e7890b0aa6069c24e877680df0ea4037410d843202cc08682ab05320d4461b812b82fe0a440b6410d816602ec3e7406f80de0a5a05dc90b186e0f02059c0bb0cfe086405e86c1055a02cc095821104120da4267810d00d902ce15680bb0cfe02f436087cf01660da437d810d9a02242c2db899281670ab43e782df04320ab43e786c1053a242c27380b28177173415382191466088434b875b017602fc16e8687056a1a64400875f16ca0d24179810d0bee1b0449682f7044e0a92153c221054e1f3c16d82df86ba0d6c3c842db84320a9c3e7829d12160a9c16d87ce85bb29c43988a7c85b709f43da80c4844317342db8bef146608844d08c4a858b19d40ec825485671a5c51c86871f3e02bc2de85c884230acc10842c18aee2792159cdff0aee26ba0f3c3b103cd016e0278f3d00b60acc4c88b49154e2922159c3e5009e0acc15f82c1143e169c0818b16858324c44b585a709923e7a159c04f0566086415f85a70746136415f80f9099a05f2159c6731e660afc40183af059a16f450a4219857e0e8c26c821905650afe33988ea8433318434382188567013c6cb8a388543155c0ec83108447088c58b41b98b7a06e205dca41145a02ec50f426180ea098214bc8df145a1cc450f406f8aee01ba130c0dd094d0936014883a848f1a94389411397c6044a110c7d5048e0be41104247943e292c2f08a14844327844df85e11389084e1fe8d4e83371b3c7cf412b8d821b22089c803022501be46a89af138a273c27f806e82273cc42bb8d9681f30ecc1d78af4817b1b040cd40b382fe02e4150405b8b62171c05982c1049a1a5c2e186c5022602f418080f9042617ec02d88ff138601b4680901f0e0204aa109c8db049a0b040598113017a03e42e1830109b212cc34a83c50566269c0368d0111d2255207cc0f9036502f605e811381661b647cf40f994f20f4c11c84d481673cf47cf80b301f2133446d40f9849a170c07c82c111b608847cf8247134209840898b010425091e33986d318c21b6c15f42138bf619f408d8213080e0a5c047862c8443236c7cf8221134103e635288db048e0b042e1811111b603e416085630b8604442f6823d05b503e62b185ed0dba0b142098b0101f2257c6588184858b08ec1df82c485b740cc4938b8303090b1679085630bda06140bf808f19620f5c62f8341072a) (ReplayFast.packedGroup 6 0x20c6718ce508ea3f9c22d8415013704dc77c84a4801301947318271031a39ac01e8e6900fa381409883a3099202646d0809b0012016473381231bd2032426c840f10f9048e2248e50813700f4734807d1cd60194731818d04e202646d08e0501360fec73380c91bd2032c224817520d103261fc8e6d202e138c674409b807a39a403e8e6b00ca398c0c682710132368404d80a581a602aa04dc03d1cd201f40c68271013236841c68e05099200fc0988fe317761e1439383b7088e11246f48043105e05bc17e8ebb1cbd02660298401019e3d7417040659cda020c0d384750eed016e3d386470e9501262bf80d4807b03246f4803d0086012402d8e6508aa102c194405b80b605bc024839908f2026c71580a51cda065470280e5019237a473581310ffa1c140e081510a1a114c21e405b819237a401e80430106016a024c0c91bd200f402180830092016e2298098809302947368e6b1cce381404d8e2b01ca03246f4813102de0b9c1898e64807b0294736809b1c5603246f48e6b0836020c6718ce51b4201940688e5f08e2114c11280491cce0ffc01e816f05ee18e4242403d9c0a04c41f0805b1cca132401e8b2c814b03246f484531c0a0294732847b013638ac0648de91cd6048c00f8043087a3684286840102ca38e2091c0a51cca03246f48083013205bc71c8e051cd6026c71580e502621ff438481eb034a0c02052c0c9062637a204dc0c91bd2106c0418453013639b4052816f105e368403280cf1c710296091851f010603246f4809b1cda114c73580a5124220bc1f08e391b4209ec73240a581061ecc04180c91bd2026c736845308e239ac20d8e39014a10fc0a98da1019e01920a9c23701a902962a48e0502620e241c983991cca399c26483fb0149048e04180c91bd2026c736845308e239ac7028131200a3bec21e8e651cce0e2471c84c907f60ba204dc4530a3a068414c81530052007c0b6823d013503267358e0500fe00e471c80cb02ee032473681891c5614747768e6509920a1470a81230a8e186a142c1851615062671c80c91cda38140bb8e6b01ca062418081a503d61c240b583071cca1ca47768f75064d07ae39582848193106c0648e05007239ac098808319c6032c0c781770a92207c0db844706121cac7328fdb165a399c20781ea81933684064806483d70e6423c8efb03d6129a112c08319c610342298efb073211e403881eb894a414c0f541ff9b4202ae1178e5e80cb39a47358e051b4200cc098808308e2019405584a507f2019c3718f8f0826020c7358e65165a0ac473340ab9c0a00cc098844708a611446f48e6508020cec0ff40658a8e39ac7028da1006604c403286e90e5e02ac69c8e64815702ac041822485273814019813108e211cc7348d591ccd02ae6d080ab1caa04c404186250c7a12543198e5f1cde03441358c670dd61d4c7f28293210237a2055c581082602ac702844708b637a419b833b82ee38e219bc0c91c0a00cc0988d48866b0cac1fc8e5504a6397c7028039026218f411784a31b42111c0648d48865701fc209818512d10ca61c987331df50c8e271813c863716dc67643139e7a0c4c025845507260f72189cf3d1961073670a80c783163814071805502ee032c01c807d0262020c6708a69018e1c347d68f110a8e3fdc7bb872b190204240838447089213147328047082a0f5c3ee83891cda0734368431194d23852185c60b1c090c1e702817101ca04c473583070ffa36841848e64850b020c23882850f1a397a142ce0501ca062438d81510a1a020c3d982851cde04c406981b71cd63bb47328e0501ca04c418087fd0a921c147368f8f09c6399c2369024850b04c413c82851cbe0bf473143098726011c20a87d8860f381418080cf163a09dc7368e6509c63bb4733850d07fe0592180c1891c0a039470a83011b42033c20482770e3639940a8850d1dd90c0609e8e151c0a039409881af1cca1ff43f6870485fb034c3fc42f79c0a039423581310ca214347768e6505cf2cb43c487fc833f020c3a48e6d1c0a04c423b8e3907da034c0c78e2b02e214440db8c09049503ae0758fa500b2397c702813101061bc41358e6f0e9239b42c48a571c2903ae041807d00f639a4715827d033e1eca001ce050262020c0108371040a37a40dd8251000603ac39341c78cc2071a170c03700d50aae1f08de8845739bc1358e5e83ff127c064893e838b0994062403d807a142a0a7c253038504c671c8e05026239aa075ce6900fa191a06fc4e31c29031e0bb887714d1020e06c80dd1bd236840ff808310e902d620083ff1cca03ac733408381b238e4041818d0312062c7318e2b1c2a061447b40838dd21cb43728ff70dc607040ff8e3901b237a406f8e5f018e02d470281770106298c0da8e5504a20dc46bc81c51cc60cdc68d814f1c5507fe06e8da11c7204d473541fba0fa13820f7c65503fd035e06b81b283c3078405f409181220f4423041ab835614d209fc55d027d04564248a50814f17ec33286a50cb6198c33386a70b62170c0f783010556045403680a704c608bc11681fa822b199c32d86a90456340408a83651f4608b481e42df8d52190c79c42dd88361f1a16dc6770d550b2e18c8d0a859319e46f2864d0eb10b0606787fe855b14a42338810855719f42c186af0cdd0a6628e8b98839b)))) (q (q (q (ReplayFast.packedGroup 6 0x9635385f5003600147aa85c30066009401383eb005f1adc32c87a4804f006c2e180050d4e17d47aa803317fa007a012c6a70bea3d540128ee30a41007e2fa849112ea3fbc23040058d4e17d400284350036007c35b80270cb2290c11f89fd1041009e3538714803f1a9c28e86b70d020092002c5f50d4e1adc2fa850d088e195c45a8521000a118424484991042017c3c6801904ca18942db8ef3003e32f468c8d0d19ba34240df81fb00a1007e00f8cf317ee33bc65c84e10dde021a00fc01f004e177c6034027837e009c39b874d00a23f9460a402799f23fdc27080871815007e66c8ccf199611b46a040058cae149c1a1852113ba22d400d89370912126407883e100be1e3400c801f005e32940028cb51946323c653850f192500163128ca5004e010c6828d19178a337468483fd025e0012021c0431a6e2f4c6b38d5b19de0634097807d08d209ca021c0d3008e010c5de8275199d011e5e88d571a9634cc675812f08da01f40c682728087034c0218d7104ea2f82021c0590a1e11b46798ce700fa016a013cc411862308461a850f1845006e02382a3003610c42fa81ed0092098a00dc043086210b4013801b059e09044fe84990eed010e02180468093024c46e404782c208d44104043847a013c012403f8cfa20b201ec14515f900ce015801f03f1000e0018e3880130d0c7df4003806600f473480031cca0024233818f00fa38146718ce51cd6132404c8da1007e38ac021850d008e01dc20e84d900920fec73380550c6e1c3a02ace6b0006399401e8e691c0a1324004803f1c56011c03e8467031e00cc04c8da100ee010c2868a01083a136402483fb1cce11cc0b785490262020c6718ce50eae18dc11784a71cbe299c06987ff112621c41478852809300247358549026223c45758a0b18661ef45794047807a39a403e80031cca0024233818f006602646d08e0509920e3409883f9081e0ba47334043800639940048e6b1c0a13242a48131008e1ec402183f90a11010e73580470f62381401e8e690012000c732807d08ce063c01980991b4213242a4838d0262020c6718ce5050614243e183fb19f2399c2128473088e11240214047807a39a400487c10505010e40384a7009237a201fc0e502e214440b58e53049500ce05180030066368401f8da11cca38140988e6b0286132420084d911e100fe70280031cca00fc004813107f2019c374872f1cd61524698403380663854055808304d20192019c0a904ca00f473480031cca0e34702803f0012119c0c7807d0262038c534880f0e1a33e40198da1018e37a402180471cbd010e02181bd007a39a412e8ebb0492111c2e98426808f002401e8e6904d209ac7318e6f033e152473540339e221ba418540039c0a000c70a8a691e221ba4019860b1b4100ce0018e151c0a29a47d6872b00aa04c402380a305d6151c01983f9007a39a404180c71bd2116c7f384a3094a0a8c23b822a808f00240018e151c0a038c01e8e6908ce063c03e81311a4e07f406781fe800701540018da1008e38ac0ce8e6b019e014c01e8e690012119c0c7807d0262020c2a48293038a0b02023cda11c0a00f473488c30011000e023803307f2000c73383911de63cf48414003801239ac2a48055007a39a4233818f00fa04c40418059045208bc72a8e5f01a6000c3ff80659cc609ac2c48e6e806739ac02a8009031e381409885490066368403280a5036d0196672806519c6116c7028009031e01542a480331b423f9c1288727035e00f47348467026208bc31b8e5f04c2034c10284731cc603ac73340659bd201541954033806601ac80a842280ab38140b781770555002601e8e691c0a39b4735800908ca11a47338e6f00ca01546d0803300d61b8c7d284e306210156736803d1cd200242328e67081e015473284e300ef381473584c9007a39a40988e15027a038c80b81231bd10196735808307f202d46d0882509c6007c09e807680ab0c8c0d74009801239bc7358055016a3684736808300ca39940d7813d034a0062032c0091cde39ac02a80b51b4239b401e8e6907f6399c0648de909c6073202ac0091cde0194731818d1cd639b401e8e6900fa381404180551b4200cc067806b02a21b9437482691fee1cb472f8019013606846f48e2b04ba05c413b8fe71cc901560328e63014a015404b82690155015673680591cce015406f40979cda0024737848300ca398c0c6803d1cd201f4702808320d23f0c3788ff70ea61c9c04d8de9008604dc0b78171012e38ac12881a1018a09e412d8e5e826f063401e8e6900fa1bc4393813105fa02aa04dc18d1c0a04c40bb8a6305fa06d41288e5f06de003a004c0651cc606347358e6d007a39a403e8e050262180413880091cca026c6f48039019605dc09b81511b4206bc09e84e31cce01641c784c31776086c39382fd1cbd05460298150826f381404d8de9019601947318271031a39ac736803d1cd201f409b8da100a60ffc7f18e670812037a09bc3f9013637a470281770196002473280651cc609c40c68e6d007a39a403e81310106011c03b813d09c6399c02c90690ffe3fdc2a38229066a298a04dc0091cca39b40418ce319ca04dc1fc84751fce116c04d413780ca398c138818d1cd600f4734807d1c0a04dc6d080530066033c0a8cf5d00d504de0048e651cda) (ReplayFast.packedGroup 6 0x182c374872d036e151c3728ff71902111c58e8817007210840ee8289002603247414013845a3a42008c60b0dca3fdc0c7817701961ba439681b71902205c01c8421001e006403c8547088e2c747bb86e300a6118c2338411021601f41fc81d11d21003e0048079031e05dc065860b0dd21cb43728ff719022c7438b8f770dc63e7440b80390842003c083810b0026004407180e901ce19dc16d8cdf0b66260c36f87630892077c047807b0512176c804846b00ae0bcc17886890405015e7ce820100ad023e52d825480af015c2c886450b1d015e2af8f9f0d163b72007c18f02ee032c30586e90e5a003c00c80790dca3fdc6408b1d1eee1c6437188170072108402986790da61d1403e807b011e19e4162825503ae015a047c44b015a09b474882171cf5015e02b801301f60eea02bc00900ae042203ec0090cf21b4c3a28819055e032c0bb803904a60a2403e82d3015a03ec15c844b00af0e9c36340198012063c0bb80cb0c161ba439681b70dca3fdc6408447163a3ddc371881700721084029807f00ae094c4b18289201202b4235852b0c4601f416d8cdf08221d743a2844b074e0064083869105720b4a00cc25101c2006472c83e91d6500660478e33003238d2047c1851af501f6084810b01ce1eba02bc00f007205dc0c784210c161b947bb807b045a00240bb860b0dca3fdc64084470dd21cb458e818f01961b8c029807d04da015c056846b1d120064746407d82ee182c374872d163a1b8c7d2808f08d629a403e8e88811f063c0bb860b0dd21cb458e86e31f4a3e3c40b8251007210840ee834f04fe01f47448e611c321f2c17f85e50dfa3a342c280da80fb398470c81cb05fe31ba03cc009031e05dc30586e51eee00e4210901300a611bc04e807d03b9003e0c78177102e00e4210800f00f101f6138807b86e61df416a82db0215003e128860b02ee1ba43968b1d05120dbc6948e811dd2003c1388ea880f300240c781770196182c374872d0dca3fdc6408447163a1b8c01c8053201202b4237846b1d423a947548019873211f2004c0090032200c7988685116e1a7c79e889b09f616f4443406d8bde10bc23b85e880331b5c004c04f003201b479e800880db048c00c804f14ba216a00cc01900fa215a00cc09300f200640368c250e8e1c8c5ee88aa80db013c4628153118a006403680930cf232ea036c5cb11490066462806d0032023c03d89d5105501ee462806d0032023c03d80e4811f0c842e2886d116601ee03c834c803301b404988c500f206a407e801904b20542004c009024601ec03c884510b6307c439407d811e2314004812300f601f403c8095113e213c43d88ab1e7a226c5e384b10f7e146439281a9183e20f4433832d038e33f204ac009109e048c047807b00fa01e444f887b035a14642588f3d1135023e036808f0126048c43d80bf012a22aa05fcbdd0e420abc54f8c991135023e0498679011e2314091886f10f621b405f86b90d7622fc4558bdd035a1c8c3bd8375069208f414888bd027e22da05fc12310f6024c168807b012a22ac0d6811902f2226a04ac2d1118a002409c813681270024427408f8012023c02780eb1081023e64c807b00f2226c047876d0e46307c036408f976601b6027886680132314091806d009e21ec00485cb00f2215c43388bf0cf2095a00cc079027900260c2800910a2006435c85f706d2219403d807d113e04c444d4019812a03c400484391ead002600486b3012603cc0ab815b0032057404a80c311150066044808f06aa17a411d8019017d03ce04a80f180f601f403c888b1e7a227c44d844d17f22f1a049c0950c36024c07889ff0c36147c45840938126186c04781e10012186c04a80f30d5a186c20e8efb0cf61a3441384f3041203043c940f38476023c0ac81270059024e049823d0012024c07986a1087610741cc839d041d03ce00480930d5a023c33d823b0bce00b476980f31b7903c60938442818722f403e8079089a1e8439c8ffd00f617744a3886e812702540478093088606640ae807b10de304c43340938c36049a004c67b0256002407886b680db058426d815f001301f403c86a90d4e214400480931819002642889bb0d4e1aa404a8009049e01b4061844082c3057c815885082bf013c09b41538b96218a0a8c5cb0b8a22b209ecc250e820e92049c69d012504e60b48850826f1f141a24131993a2f1a091c30d118904663e2884c81e3013c3e240eb80f6304a072c5c51069037e25c84b70476046401640d78aee0afc1d184d9009e1a5c6308f9f0d0a06e450640cf8cfe1d6c69540c98c7a128a063ce7f1d2a0dc472240bd847206ca05ac3d507b6012c0b1405780ae314a055c4bb1da102a625f835e8087010c4c040a58202170204ec18f08de0272051cfd11f9d026e28184fd1681025e27d815e805f1aec01740938d4e0b7a006c0d90019020e18e813880ef06fc48e4067806a4022032c3f91199017e4648a4280ab2c142e28679162216c440a81f480a31b6c3a2873d10120ebc2aa82c2809319e43884047853e0d6418c837e8087040c5a04033875e0afa017c6bd0649009e46989a502022732012c9a5139a0a942e0401f8206170200dc5650b05001631d801b0bea001400f86a701ae057405e802e803f001435385f51eaa006c0128435048e088c01984b5003d)) (q (ReplayFast.packedGroup 6 0x1de00680030d62195c07188370ab601dc4ce811d00f212a203bc0550ca61ac432b832f0c9602e40a6823280e3003400a849d052e2882034c5850ca6195c032c81d09d1004600a840d0022194c32b805988ea13a2008c015081a104c001800d07f216f43fd8be100d2004200ac00d0006015433e86b10cf619c401c85d10b0a01645e28bdb177a01945e883fb17a611cc2d08bc1011a24345d580d904fa00542a94065977a2f6c02a8bc50cfa19fc35a83d508b6111c1318bab0042021c24384970de633ec80c80c50dee0a045e0405980061a6c33e867b000601542e8858500b216842cd800d00ca01c42a880170146309a038c039001a19f433d80030ba2161402c859b0b42019420080af19d61bdc7ce86e301250196239805300aa19c46888d7719ee03441358077121a406460780d900e235ac234807d030e1dda02cc03900aa19f433f8671012a019402c4069843e2f2201dc0551a121bdc677400d801a16f401d403587f2161402a8bdb1a22357c209803501a2353c034838b0dc63e3c7ce83e708da35dc2ce8cf7011f06fc80d403b811e00342c2800300aa19f433f86710072025401d8bdb00b334446af83fd1a9e0f5422d8c0f1a56243410f8cf6807700e400180550cfa19fc0328bc5179a2f4c134805907f62f441ea845108b6111c5eb8bab08ca00ec066825305ca06345dc40658072015433e867b0cfe1ad420083ff1a8e34241ea845b088e098c6038253038604840324095977a332c1ff8cd2811f000c34d800d0cfa103401c85a10b3611cc2c2867f0ce2023c04a84a707aa036404c80af80aa2f142008d04812b00e4006858500aa02545e28d1919ba10048118d051f3a116c3718bfb0266309a04ac00d0b0a025400b80a2813302642008bc1121a2eaa051c6711846243400040998ce233ac4868c04812b00e42a8809519d610045e040958b0a06fc3768f9d0dc616e4049c67b0cfe319c28381f0811f0154006840d0b3616842c2867117b6344469f8d7719ee03441349023121a40647b78c0f00e235ac2348095017e35d42718c5c811b015433884ab0946023406c80211a2233dc4868c0e804300e433f809319b500465e88bd3177a1c0c5e0400d80060044072867d0cf619c42e883f9081a039c04c800d091e008406880690dca1ba43758ff70e5a1d4c05180d1088e01543588385010e02bc0478ca3194e2fc42298275195502be6998d371802114c13a8d3a811f04d4068867d0cf619fc340818d06e2096c52d81bb158e05bc27b81db03b22812010c67b0cfa17442478447081a0fe400180e517a22ee45e68bd3177a034c134818d015e01641c58bab08a62f5c23282670012023c7ed878519f2311c1dc84cb084d0036001867d0cf6174420680e700420032051cccb198a323c0c687a7026a030c7b2409997b634fc6af8caf01a209a40c680a308da11946bb861d1ad5008600b8cd317b634fc657826906e200844b1812f0c1e303c0b782510b0d00360728c21186230d46168c1d175e30f4134818d06e204d404c860f08421194128825302de30e4006800081cf01546888017184d03960728bd100822ef2057c67f0cf619f42e883f900aa1ad403f8253010e098c3799013088a2f6c3c0812917920c7405740118cfa19ec20985d08007089c0018d1f179219fc209804d007234841ff8d2a800700445e482150006039c2068039080234aa073c05519fe0344697867d0caa194c33d81671a420fe4137401180222f2469083fd007216f430e8bc900aa33fc06882751a49004633e867b081a0042072c037006a3322071c67f0cf6028202ac22d002500e60738b09009e285402a804f142a19e401c8b0d01c61b4c2e5821d161d00e6074823d009e28540728b0501d22a6c15b865f074603ac63c803901f103ae0278a1512d22a5c26c8af481d3039458280e9054226fa074c04f1429032e08080ca81cf16ec07140e58b8a038e58887bd01922c42070c21f1a55037e159819a812713ec04940b592ea02d206dcf3d10b101d603a8c1a81af0aa41c24045808a24ca065c7590c9e0c1200dc3c50035029e11c817a807f029c01f40c99dca011679e8044812714045a040459e621a1432486450d3e01145a880cb09f62c2406485c717090116049869f0b7a01144d040cb809e0b32064c7350e3d024e153869f1e621a1434b85b50b7a223a02dc09307c50026004805a8133002404c40678012019a061c0090c2502fe0048196815b002413940a380122d0a04ec009093502560048d7e81270024365408f801241a203ec0091fc501ee00487ac8027004c695407983de1a4a02bc1d91331014627a89008073037c26b4019803200e457c85bd15262d8a01cc03900332dac00c85c516c100e67cf801916c200e42e28b6a807313ec01c4019803200e679e8b36803300e40288b6b00322c6c1d980970b9a2be2028c5cb00710066262869700a2013c00c405180a2035c63c89d080a3125401cc04f00722dac2628a37003215dc4e882bf076631e458d40398b9e00e40278a3680732da457c83b11e1207540ec89d100ae00e458d8a1116ce17c40288cde80af007c4be40398bfa19ec02e828701462d7c35d84db068a0c0c5b3904f028e097a00ccb3712fa28dc08185a716d5004e00b8c2a8023166c2e8400f825e004400783f9003201e40c781770196) (ReplayFast.packedGroup 6 0xaec36280f101e60604044807080c7018c0738061046a3fec07580ef018901fe2d880b480c7034411e85c30b0a02d403b855d18f20bb403f85d90fd6025c3ba903080c3039c0308063003219a41ce808681ab1b8424640878bf623740f481830b0501860738060808b0c6402240759f1201aa011c2d90eae0c64035804f05b2019c01189ea808b021c3ac402385b2009c011804f007f019c0818078804f3cf4047402389be05fc36181a1004e008c29e80d6804f0c641c3853d0551008e1a486c300ea05fc01f8185206a278c16c80cf00460354092402385b21b0c03a80cf009e00fc79e802702fe051402282130046004c03381d90202073c03e40f5933a03d4255411781ca017a08ac4b1044100e62028038821b0ff401c410b87fe00e2084c4010071041e27e803881ff0fec01c40fd89ea00e207dc50d02d90066291801881f3149c00c40f38a720062078c53b003103be2a0801881d7150c00c40e98a6e0062073c15d0031039625d8018812317e4048403d9b0600f479b40e381fe0c5406740e18746331c01c40df809e019a021c0431481021e15b82b5010d015649a807680431b042fb80550041036e2e1807706ee004a069c5c316fa004a068c5b10191029605282bd019d004e0098b8c8103004c04040cf8026248a013c013004d00960098024819b004c08a40c980262e52061c01303c502fe00981a28177004c0e440b98026164a05ac013041902be009879a815b004c46040a980262b82053c0131439028e0098aba8143004c597409f802628aa04ec0131399026e0098ae28133004c5ce409780262cca04ac013156d024e0098b80811f004c5ad408d802626c2043c01314b101f60098aa280f7004c4a640798026267a03bc0131735008e009802310962e32038c235018901ae0098a9480d3004c4f4406780262952032c3430c81018e18b801880270324351801280c3149400c405f8a420062028c051007101661d6803880ab015435682311a15015614f86ad0d9a3d441c2403f807e3cf436182cb009e233c02a8061151a2d2448b8a490d0e0cfc3dd801880ab20e419888cf12460a7c02a87cf0176049202ac231107100361d8800c80a70b1c35480a71211000e00180a8809b000c0954045800605ca01dc00307e900de001862c806b000c17a4033800627e2018c003120900a60018ef48043000c35b4013802619cc2d888150089004e0278012802f064c01c40138042005c01c8013043204740148c7902fe051401886871e62200c3b3833d00660f2c11e8a9c8067047411e8aa4806329f41d88096805300c453e810d09f621a40148f988063086408680330d0e3cc4401879d0ece00c40f38019206600d476189f6806b0be44e24031942e0be44e0402993da0be44d440139e7a00e400b8013158e13ec014810d0e762af2014c68714bd00861f280179e7a00e451d84fb1691004e00980610072036c03085ad002d004e79e806114662a345c586870026037a00bc53f00c2292200ac5030071004e19783c9070d004633a88191652045a007c3b1002100261d88038800b158c70f85650ace0f4c02f4003800608c40094003800a173400140058012003c2718004801f003c0108003092a0052002c00500720084200867d0cfe003c001849507aa31540048ca3031602bc3198d5704d604b4068847f0ca614dc2cb8d4b08d202740338ceb042a3322007c653000a19fc33d8657001200e401083ff005213bc00b867d013e1a04506875b080200c4158814101b2100c00781908063001401c80210ca619fc32b800907fe00a42778475002e100402a8c31184e116c3f7804d166a1614051869a8053005c2718c34804316e4002400f80aa1ad4820400597b60154688800500060c6c0048005000618cc6bb8d6b08d2138c62e826b1a56089c669807b195d001601c867d0cfe00140074015807219f433f800f87aa003a002c039001e357c33e867f0416111c004800300aa194c32b8d11092a114422d80d11ad6303c01884ef174e1434002829b09c205bc09d40098ca6195c00484e8801f33c407740098d62154c02c8003002a128400786330076018c6a78037006a11cc0108399055a00a432980530c4a195c276821f19ee019480e8d3f001232ba032c121015a063c65740638072100400b8c30804316dc1fb400f806a128400a80550cfa19fc1ea845b072225d405a869b0042303c61e800f195d01662508039002a000c02a867d0cfe34441ff80af1a120f541c8804d00c6125405a8020806b35d402a8d15094200e400a80030cfa19fc20083ff1aa6358c1ea845b009a111c24a8c11006a335201dc4a10d6219ec2a98143019d00d604d814e802b16e45ed40118b9a00e2006c5bd0071000e3298657000611cc02c4003802a0fe400680030022334c209840d1a9e00d401d80e119ed00ee6af86530cae1c0c0328d768023004400a800300d201c420980e500f20fe403586e31f1e3e7403b83f900aa00ec6848cdd1a0a0e2c047403b87f21bdc01d889719d501e60018015002201a4038841301ca0fe410f806b0dc63e3c69088971a3d01ae02a806b0a9a325a03bc3f91996225c6644071881a0052034c015081a01c400680690ca6195c27488790b0a01dc00b800d0cf601e41068c4080f320dc358867b0cfe195c03c8829095202842ad864b06d5))) (q (q (ReplayFast.packedGroup 6 0x2994000404d999a0002025c68d0001012600f8acc808f007c5634045803e281a020c01f15a500fe00f8ad8807b007c4da403b803e2b5a01cc333000100d605980bc806730cc0004015820e00545a0402d9e7a00042e28b4116e6002400085bb0cbe2dea00cc01900462d2200cc04f000200645a08c33063e00645a08a2d14fa00041f8802c80630c7c0004019803e00040188ac7035a19d40278a2d0b9e16ec5a88149051e273c09f8b55047a2a9479f814b0a520062018c0010b962d62016c2b502fa1d62014c0091009009e00485be804b03ec25f80ec8047171400040218b9e000200fc30d0001006e5ba84a28027004c00d8db302123aba00dc0ff021a36d2009cead1b62042c755401181562bfa007c0c701fe145a006c5bb000100162e580019e7a037c0078095001a0b4401f86790d561d740028001008e01d2007c00d05a200fc3aa400d801a01840128094801b0014011800f0cf200442d8800d0c4a00ca008c013056e004433c87110f161dcc007816f000a0dbc049808f006203f42a281050036152c2a781d5031e108408883a30071006e7c3801380360252008c5c7001f016400f8012801b001404c8021001e003400d80df00220274013807c8023037c0148099000a0404052400d809e001400680110053013c0338099000a008400080450019004619780b8801f008c002400d81323134002c005011e003406f86770d561d7403c84d301290036007800d0001001604d8011011e00140348cdf0db63b12002c005012a013c0128066803f076403440118132003e0078011011e024c2e685c301fa0d8c0094011811e013c033800f0022007c03c802582fe051460940118b86004c0078011011200a4012808c8053170c00986bf009a0152012c5c300510046007804f003e004403d81d9000a0092014c5ab0025009e2e1802c801f023c2e1800f00250066072801900be2a64275401b803601840d94005801a00ec11e80db009e024c002808f0136018403c8027002619d401e80e3007d003611e8f3d0132009c03b80130cea0034064821d0da500360278027002619d403088190f6e0abc033808f007e0034517402781be00a426285c3004d00a603080790b8608f403b8029011e19e479988130e72026440c82af0fe21f7c1718103152e224400f820718ae193432481d500820e8c2d1809b015a032405a83cd0b1a0a2c1c6805a80530b44002c005011d009e047804f00ce08f404c807705a20f7c013877100a62f640644027804e0016030806700f2040c02440018002006c0d98005009602242f985f91e7a00d402780a70052294a025c0e501d2039c00c40358002006c0d9867900ee022400285f90d663cf404780970aa6204c29480e91e5a1452018c67910320abc16b81d50b8e038408840018002037c1688f3d006202ec06980cc806301a400080df0132170c018400180d601a403282c701be19e4168807100e6037c108806900ca0b1c06f86a91e7a07540ec82450026158c0888035074603dc02585c101020002039c06b00d20194163862501be0b4433c807710320abc038894b002601fc16440719e7a02e4057811b063a26ac6b0406b853a019606f867910320abc03a80df1e7a0b4401fc03f011d016617d8012809327ac0354033816a030a018c073002500b63068012805301dc20f809f096218fc40986d316ae1ce43a28145079a03242d880870025006e04485ed000b00a4044801b00e20014047867702fe051464a841b18be18047b28098803700a400d8071000a023c2588677011201dc035804f00ce0ad47de80d08053170c044401b800a023c33b82c700360d1c1a480851142026c6b080988037006c16386a9006200a200dc159028a0b1c002808f00c201c404485550ac2158c3d48077006607dc05a801b0bae106c048402982b205540a28005011e19dc03880890d5200a428985c3053a1b1464a841b012200b411f82ee805305640a282c700e2001404786770112021401485c301160a740fb86d3192a1b6c20d8c5f00ca18040248ae500b2294a024c0890836317c3008005011e19dc2e1829d0da61b6c31380a880530514027801b80c200cc35481b3005201dc0388005011e12c433b808516ae028c0538049014100160bf804f00ce018404480b103aa006c002858307a6056404580770b8619e42d880c9016a074a002c66b000902c6027808900c202c40bf86a9005206cc0ac84b30e160d0c0458c17003502c604485c3010a019c04d80990cf22b72052ca33019d0226027806700262df4042408787662c84227408580c201a202cc2c700e219dc030816f068e051402c801303b2004416288130da602c410883b3076a0eac1468f2d067213245e38855061e119c04285d30efd016603880490b860b1c1a3814500e219dc4098f2d178e106c0ac86a90b8e02941d1805903ca0284048829480930b1c33b8049051e35843c38349068e05145e382c50836004c2d880c9027e01dc4728c5e80e3039c0bf406d86aa01b2031ceb71d721444718406198f2025c03080130cea018c03880e51e7a03e405f82dc80e331e411e8077012e107c0308013012e19d43e38f3d017d018e11e80e7028a31e4030801300ee3cf404b808f017e0452030c5b100c2170c0278067047a01dc63c80c9016a035404b40618b86018c35480e700c2) (ReplayFast.packedGroup 4 0x9451e801182360f1c3878036800f002c011804f1e7a001c002800100ca003402a86b3129200b479e83a30012006c029811b120600541b3400f80460034002800100aa1acc03280fd1c8e06c4007801b1d3e014c004811b1225003e2518ef308b6014c08d818500c1002e79e80470002019400284a30046013c016803b008a03f400480291d3e01bc02f400180460034002804f00023cf401980470946000c016803b008a03f4014805f054231e401e4003809201440204001800a0004019802e8003008c00680051e7a012c019861100023bcc1058053023e000c2748eff01ba050a001cf3d004612f408981428003013435686b3000a00cc251861100963cf4011800d0036003c05b847108ea043c08b865d09d2000c50d800b01f60004009822f00b50006000801f00c5002e3368011003a002a007c0050c12003c01a401b88e633b400d40538096090c77f84f0806b3a4c73e83711c8500ae004865e803b00ac00e80348003000407e8058804b008c01284ab01b20612012c475004a014c251402588ea11c423984870a6200740368a67036603040258117004a05fa02dc00f1d25007e02c800900b5004600f8010805f007c07a4001805e0002032c1f30001018600f81aa80bf007c1ab405b803e1f6a02cc01f0a6501567f5800080a7)) (q (ReplayFast.packedGroup 3 0x8c5a4800b00020084001cf3d0006273c02e80170cbd002679e8021000e008c46f8a49145a041c0048f3d06c628b2000c22d0001002e1138000800f00e4000400580620002001c01912f10006010800100ca008c0068f3d000e00140018046800b002c003800100ca3cf4011804f000a128c006800f14822d045b68b7d00122f8c78489d30b821fc40ea83790085003e0038f3d001a2d44003800100ca0014011800d094603f472381ad036201444888989147a020c008400b800e3cf40008065001a00145bb803f001e2d32003c00700020194016800b001a093479e80050046128c5a480fd1c8e06b40d88991122e) (q (ReplayFast.packedGroup 2 0x8c00680030002002a001c005000e00240008b85151e000c48c400b9e7a2d42001c101020e0ad40134001801e002c00080210012000c79e800900462d240658012800700140158f3d0aae0044001400f8042002400781070056004e0118007122d003e79e8023000a2d242ab800f0023015c53e400f9e7a) (ReplayFast.packedGroup 0 0x21009e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28934 : (runProg 6 (evenMask 217) (s28934,get4 s28934 0) p28934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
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
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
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
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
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
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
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
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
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
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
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
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [57] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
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
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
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
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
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
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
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
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s28934 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z938 u20 20),(R (R Z5339 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1833,Z6066,Z1833,Z1833⟩,⟨Z2825,(R (R Z7075 u74 74) u80 80),Z2825,Z2825⟩⟩,⟨⟨Z267,Z4490,Z267,Z267⟩,⟨(R u71 Z1172 71),Z5488,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2022 71),Z6268,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7693 u28 28) u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z456,Z4866,Z456,Z456⟩,⟨Z1384,(R (R Z5692 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2259,(R Z6496 u28 28),Z2259,Z2259⟩,Z3388⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5037,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R Z1654 u94 94),(R (R Z5852 u63 63) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 Z2602 116),Z6723,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5374,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1885,(R Z6114 u74 74),Z1885,Z1885⟩,⟨(R Z2876 u127 127),Z7275,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z304 7),Z4650,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1220 84),Z5547,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u104 Z2076 104),(R Z6316 u80 80),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u116 Z3102 116),(R (R Z7750 u28 28) u108 108),(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨Z546,(R (R Z4902 u63 63) u127 127),Z546,Z546⟩,⟨Z1430,Z5739,Z1430,Z1430⟩,⟨(R Z2342 u110 110),(R Z6542 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3454⟩,⟨⟨(R u71 Z746 71),Z5198,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1706,Z5902,Z1706,Z1706⟩,⟨(R u116 Z2649 116),(R Z6808 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4059,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1062 85),(R (R Z5402 u63 63) u127 127),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R Z1921 u69 69),(R Z6166 u74 74),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u57 Z2935 57),(R (R Z7444 u28 28) u80 80),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4729 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1268 121),Z5612,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2126 121),(R Z6362 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3305 126)⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4961,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1485,(R (R Z5773 u63 63) u127 127),Z1485,Z1485⟩,⟨(R u107 Z2438 107),(R Z6588 u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3528⟩,⟨⟨(R u1 Z825 1),Z5258,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1743,Z5978,Z1743,Z1743⟩,⟨(R u116 Z2704 116),(R Z6870 u108 108),(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4286,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,Z5444,Z1114,Z1114⟩,⟨(R Z1975 u110 110),Z6224,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2957 121),(R Z7584 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,Z4803,Z387,Z387⟩,⟨(R (R Z1340 u74 74) u94 94),Z5650,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R u107 Z2232 107),(R Z6409 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3341⟩,⟨⟨Z641,Z4995,Z641,Z641⟩,⟨Z1591,(R (R Z5827 u63 63) u127 127),Z1591,Z1591⟩,⟨(R u121 Z2535 121),(R Z6640 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3575⟩,⟨⟨(R u84 Z891 84),(R (R Z5306 u63 63) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1765,Z6026,Z1765,Z1765⟩,⟨Z2757,Z6923,Z2757,Z2757⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3862,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z943,Z5353,Z943,Z943⟩,⟨(R u116 Z1847 116),Z6076,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2831,(R Z7137 u74 74),Z2831,Z2831⟩⟩,⟨⟨Z287,Z4539,Z287,Z287⟩,⟨Z1184,(R (R Z5493 u63 63) u127 127),Z1184,Z1184⟩,⟨(R u104 Z2059 104),Z6284,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u57 Z3033 57),(R Z7714 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z462,Z4885,Z462,Z462⟩,⟨Z1390,(R (R Z5701 u63 63) u127 127),Z1390,Z1390⟩,⟨(R Z2264 u43 43),Z6506,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3415⟩,⟨⟨(R u7 Z707 7),Z5042,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1659,(R (R Z5859 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2631,(R (R Z6744 u74 74) u108 108),Z2631,Z2631⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3974,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5378,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1895,(R Z6128 u74 74),Z1895,Z1895⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7300 u80 80),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4670 u63 63) u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1224,(R (R Z5565 u63 63) u127 127),Z1224,Z1224⟩,⟨(R u104 Z2080 104),(R Z6324 u80 80),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7765 u28 28) u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z551,Z4931,Z551,Z551⟩,⟨(R u84 Z1434 84),(R (R Z5746 u63 63) u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2401,(R (R Z6553 u28 28) u108 108),Z2401,Z2401⟩,Z3470⟩,⟨⟨Z770,Z5211,Z770,Z770⟩,⟨Z1718,Z5942,Z1718,Z1718⟩,⟨Z2665,(R Z6839 u28 28),Z2665,Z2665⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4098,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 (R Z1072 u69 69) 85),(R (R Z5407 u63 63) u127 127),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨Z1931,Z6180,Z1931,Z1931⟩,⟨(R u57 Z2941 57),(R Z7454 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4749,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),Z5630,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2151,Z6370,Z2151,Z2151⟩,Z3318⟩,⟨⟨Z606,Z4973,Z606,Z606⟩,⟨Z1553,(R (R Z5778 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2461,Z6604,Z2461,Z2461⟩,Z3534⟩,⟨⟨(R u65 Z847 65),Z5271,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1750,(R Z5990 u28 28),Z1750,Z1750⟩,⟨(R u116 Z2709 116),(R Z6887 u74 74),(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3759⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4319,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1137 7),Z5452,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),Z6238,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),(R Z7591 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4825 u63 63) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1355,(R (R Z5662 u63 63) u127 127),Z1355,Z1355⟩,⟨(R (R u107 Z2236 107) u108 108),Z6416,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3355⟩,⟨⟨(R Z649 u69 69),(R (R Z5001 u63 63) u127 127),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1603 u127 127),(R (R Z5836 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2544 121),Z6652,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3593⟩,⟨⟨Z897,(R (R Z5312 u63 63) u127 127),Z897,Z897⟩,⟨(R Z1789 u43 43),(R Z6032 u74 74),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2766,(R Z6961 u28 28),Z2766,Z2766⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z969,Z5359,Z969,Z969⟩,⟨(R u116 Z1854 116),Z6090,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2852,(R (R Z7198 u80 80) u108 108),Z2852,Z2852⟩⟩,⟨⟨Z291,Z4574,Z291,Z291⟩,⟨(R Z1203 u20 20),(R (R Z5505 u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u104 Z2068 104),(R Z6296 u80 80),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7729 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4889,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1421,(R (R Z5707 u63 63) u127 127),Z1421,Z1421⟩,⟨Z2310,(R Z6518 u108 108),Z2310,Z2310⟩,Z3427⟩,⟨⟨(R u7 Z716 7),(R (R Z5046 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),(R (R Z5865 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2638 u52 52),Z6757,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4010,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5392,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1902,(R Z6138 u74 74),Z1902,Z1902⟩,⟨(R u116 Z2909 116),(R Z7373 u108 108),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4690 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1232,(R (R Z5576 u63 63) u127 127),Z1232,Z1232⟩,⟨(R u57 Z2089 57),(R (R Z6336 u80 80) u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3200 126),Z7779,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z559,Z4941,Z559,Z559⟩,⟨(R u84 Z1438 84),(R (R Z5751 u63 63) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2425 u63 63),(R Z6568 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3489⟩,⟨⟨Z777,Z5233,Z777,Z777⟩,⟨Z1726,Z5962,Z1726,Z1726⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6848,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3725⟩⟩,⟨⟨⟨Z88,Z4211,Z88,Z88⟩,⟨Z1076,Z5415,Z1076,Z1076⟩,⟨(R u104 Z1951 104),(R Z6196 u28 28),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7470 u80 80) u108 108),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z4777,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1288,(R (R Z5637 u63 63) u127 127),Z1288,Z1288⟩,⟨(R Z2162 u46 46),Z6380,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3323⟩,⟨⟨Z621,Z4983,Z621,Z621⟩,⟨Z1564,(R (R Z5782 u63 63) u127 127),Z1564,Z1564⟩,⟨(R u104 Z2488 104),(R Z6616 u108 108),(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3548⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R (R Z5291 u63 63) u127 127),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1757,Z5998,Z1757,Z1757⟩,⟨(R u116 Z2713 116),(R Z6892 u74 74),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3765⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4429,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u7 Z1149 7),(R (R Z5463 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6250,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2965,Z7597,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z428 65),Z4839,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1362 u28 28),Z5669,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R u107 Z2240 107) u108 108),Z6424,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3373⟩,⟨⟨Z653,(R (R Z5011 u63 63) u127 127),Z653,Z653⟩,⟨Z1614,Z5841,Z1614,Z1614⟩,⟨Z2556,Z6670,Z2556,Z2556⟩,Z3610⟩,⟨⟨(R u84 Z904 84),Z5319,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u107 Z1799 107),(R Z6042 u80 80),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u126 Z2807 126),(R Z7018 u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1002 84),Z5365,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u116 (R u104 Z1863 104) 116),(R Z6104 u74 74),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R Z2872 u127 127),(R Z7244 u108 108),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4586 u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z1213 84),(R (R Z5520 u63 63) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u104 Z2072 104),(R Z6308 u80 80),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z7737 u28 28) u108 108),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4897 u63 63) u127 127),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u84 Z1425 84),Z5730,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6530,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3443⟩,⟨⟨(R u7 Z723 7),(R (R Z5053 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),(R (R Z5870 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2644 116),(R (R Z6783 u28 28) u80 80),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4042,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 Z1054 85),Z5397,(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨Z1911,(R Z6146 u74 74),Z1911,Z1911⟩,⟨(R u104 Z2920 104),(R (R Z7413 u28 28) u80 80),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u71 Z327 71),Z4714,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1244 57),Z5588,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2119 121),Z6350,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3301 126),(R Z7812 u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z593 u74 74) u80 80),Z4948,(R (R Z593 u74 74) u80 80),(R (R Z593 u74 74) u80 80)⟩,⟨Z1459,Z5768,Z1459,Z1459⟩,⟨Z2429,Z6576,Z2429,Z2429⟩,Z3501⟩,⟨⟨Z782,Z5251,Z782,Z782⟩,⟨Z1735,(R Z5970 u80 80),Z1735,Z1735⟩,⟨(R u116 Z2700 116),Z6857,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4262,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1101 u21 21) u30 30) u54 54),Z5429,(R (R (R Z1101 u21 21) u30 30) u54 54),(R (R (R Z1101 u21 21) u30 30) u54 54)⟩,⟨(R u104 Z1962 104),Z6208,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2953 121),(R Z7535 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4793,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5644,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R (R Z2188 u74 74) u108 108) u110 110),Z6398,(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z2188 u74 74) u108 108) u110 110)⟩,Z3333⟩,⟨⟨Z631,Z4989,Z631,Z631⟩,⟨Z1580,(R (R Z5787 u63 63) u127 127),Z1580,Z1580⟩,⟨(R u57 Z2512 57),Z6628,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3566⟩,⟨⟨Z882,(R (R Z5297 u63 63) u127 127),Z882,Z882⟩,⟨Z1761,Z6008,Z1761,Z1761⟩,⟨(R (R (R Z2741 u21 21) u54 54) u61 61),(R (R Z6897 u74 74) u108 108),(R (R (R Z2741 u21 21) u54 54) u61 61),(R (R (R Z2741 u21 21) u54 54) u61 61)⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4466 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),Z5469,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2016 71),Z6260,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7627 u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z446,(R (R Z4858 u63 63) u127 127),Z446,Z446⟩,⟨Z1370,(R (R Z5686 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2255,(R Z6436 u108 108),Z2255,Z2255⟩,Z3382⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5020 u63 63) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1637,Z5845,Z1637,Z1637⟩,⟨(R Z2585 u54 54),(R Z6700 u108 108),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3615⟩,⟨⟨Z915,Z5330,Z915,Z915⟩,⟨Z1818,Z6052,Z1818,Z1818⟩,⟨(R u126 Z2815 126),(R (R Z7049 u74 74) u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z940 u20 20),Z5348,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1839 u40 40) u52 52),Z6068,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2826,(R (R (R Z7078 u74 74) u80 80) u108 108),Z2826,Z2826⟩⟩,⟨⟨Z268,Z4506,Z268,Z268⟩,⟨(R u71 Z1174 71),Z5489,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2023 71),Z6270,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,(R Z7696 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z459,(R (R Z4867 u63 63) u127 127),Z459,Z459⟩,⟨Z1386,Z5696,Z1386,Z1386⟩,⟨Z2260,Z6500,Z2260,Z2260⟩,Z3390⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z5038,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5855,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2611,(R Z6727 u108 108),Z2611,Z2611⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3895,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5375,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1888,(R Z6118 u74 74),Z1888,Z1888⟩,⟨(R Z2877 u127 127),(R Z7287 u108 108),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z305 7),Z4658,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1221 84),Z5549,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u104 Z2077 104),(R Z6318 u80 80),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R Z3120 u108 108),(R Z7751 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z547,(R (R Z4903 u63 63) u127 127),Z547,Z547⟩,⟨(R u84 Z1431 84),Z5741,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2344 u110 110),(R Z6544 u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3456⟩,⟨⟨(R u71 Z748 71),Z5204,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,Z5910,Z1712,Z1712⟩,⟨Z2651,Z6810,Z2651,Z2651⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4069,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1064 85),Z5403,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R Z1922 u69 69),(R Z6168 u74 74),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z2936 57),(R (R Z7445 u28 28) u80 80),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4730 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1270 121),Z5613,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),(R Z6364 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3306 126)⟩,⟨⟨(R (R (R Z598 u74 74) u80 80) u108 108),Z4962,(R (R (R Z598 u74 74) u80 80) u108 108),(R (R (R Z598 u74 74) u80 80) u108 108)⟩,⟨(R u85 Z1487 85),Z5774,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u107 Z2440 107),Z6592,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3530⟩,⟨⟨(R u1 Z827 1),Z5264,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1744,Z5980,Z1744,Z1744⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6884 u74 74),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3752⟩⟩,⟨⟨⟨Z141,Z4303,Z141,Z141⟩,⟨(R Z1128 u94 94),Z5446,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1977,Z6232,Z1977,Z1977⟩,⟨(R u121 Z2958 121),(R Z7588 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4806,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,(R (R Z5652 u63 63) u127 127),Z1341,Z1341⟩,⟨(R u107 Z2233 107),(R Z6410 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3351⟩,⟨⟨Z644,Z4996,Z644,Z644⟩,⟨Z1600,(R (R Z5831 u63 63) u127 127),Z1600,Z1600⟩,⟨(R u121 Z2538 121),Z6642,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3579⟩,⟨⟨(R u84 Z892 84),Z5308,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1771,Z6028,Z1771,Z1771⟩,⟨(R u85 Z2758 85),Z6925,(R u85 Z2758 85),(R u85 Z2758 85)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3863,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z945 84),Z5355,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1848,Z6078,Z1848,Z1848⟩,⟨Z2832,(R (R Z7141 u74 74) u108 108),Z2832,Z2832⟩⟩,⟨⟨Z288,(R (R Z4551 u63 63) u127 127),Z288,Z288⟩,⟨Z1191,Z5497,Z1191,Z1191⟩,⟨(R u104 Z2061 104),Z6290,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R (R Z3043 u43 43) u63 63),Z7715,(R (R Z3043 u43 43) u63 63),(R (R Z3043 u43 43) u63 63)⟩⟩,⟨⟨Z466,Z4886,Z466,Z466⟩,⟨Z1391,Z5703,Z1391,Z1391⟩,⟨(R Z2266 u43 43),Z6508,(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3422⟩,⟨⟨(R u7 Z710 7),Z5043,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),(R (R Z5861 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,(R Z6749 u80 80),Z2632,Z2632⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3991,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1013 84),Z5380,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1897,(R (R Z6130 u28 28) u74 74),Z1897,Z1897⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R Z7322 u28 28),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4671 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1225 84),Z5568,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u104 Z2081 104),(R Z6326 u80 80),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7769,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z553,Z4932,Z553,Z553⟩,⟨(R u84 Z1435 84),Z5748,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2403,(R (R Z6554 u28 28) u108 108),Z2403,Z2403⟩,Z3471⟩,⟨⟨Z771,Z5212,Z771,Z771⟩,⟨Z1720,Z5954,Z1720,Z1720⟩,⟨(R u116 Z2693 116),(R Z6840 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4106,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 (R Z1073 u69 69) 85),(R (R Z5411 u63 63) u127 127),(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6184,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2945 57),(R (R Z7457 u80 80) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4750 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),(R (R Z5631 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2157 u46 46),Z6374,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3319⟩,⟨⟨Z609,Z4975,Z609,Z609⟩,⟨Z1554,Z5779,Z1554,Z1554⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6606,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3545⟩,⟨⟨(R u85 (R u65 Z849 65) 85),Z5273,(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1753,(R Z5992 u28 28),Z1753,Z1753⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6888 u74 74),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3760⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4322,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1139 7),(R (R Z5453 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1995 7),Z6240,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),(R (R Z7593 u28 28) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4835,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,Z5665,Z1358,Z1358⟩,⟨(R (R u107 Z2237 107) u108 108),Z6418,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3357⟩,⟨⟨(R Z650 u69 69),Z5002,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1604 u127 127),(R (R Z5837 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2547 121),(R Z6658 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3594⟩,⟨⟨(R u84 Z901 84),Z5315,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1790 u43 43),Z6036,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u126 Z2800 126),(R (R Z6997 u28 28) u108 108),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3873,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z998 84),Z5361,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u116 (R u104 Z1856 104) 116),Z6092,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨Z2854,(R Z7211 u108 108),Z2854,Z2854⟩⟩,⟨⟨Z292,Z4577,Z292,Z292⟩,⟨(R Z1205 u20 20),(R (R Z5507 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u104 Z2069 104),(R Z6298 u80 80),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u121 Z3059 121),(R Z7733 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z517 u43 43),Z4891,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u84 Z1422 84),Z5713,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2313,(R Z6520 u108 108),Z2313,Z2313⟩,Z3428⟩,⟨⟨(R u7 Z719 7),Z5047,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),(R (R Z5867 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2640 116),(R Z6760 u108 108),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4022,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1017 84),Z5393,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1903,(R Z6141 u74 74),Z1903,Z1903⟩,⟨(R u116 (R u104 Z2910 104) 116),(R Z7379 u108 108),(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4691 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1235,(R (R Z5580 u63 63) u127 127),Z1235,Z1235⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6340 u80 80),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3201 126),(R Z7783 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z561,Z4942,Z561,Z561⟩,⟨(R u84 Z1440 84),(R (R Z5752 u63 63) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6570,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3491⟩,⟨⟨Z778,Z5245,Z778,Z778⟩,⟨Z1729,Z5964,Z1729,Z1729⟩,⟨(R u116 Z2697 116),Z6849,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3727⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4213,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R (R Z5416 u63 63) u127 127),Z1088,Z1088⟩,⟨(R u104 Z1954 104),Z6200,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2949 121),(R (R Z7483 u80 80) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4782,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5638,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6386 u108 108),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3325⟩,⟨⟨Z625,Z4985,Z625,Z625⟩,⟨Z1574,Z5784,Z1574,Z1574⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),Z6618,(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,Z3550⟩,⟨⟨(R u85 (R u65 Z856 65) 85),Z5293,(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1758,Z6002,Z1758,Z1758⟩,⟨Z2719,(R Z6893 u74 74),Z2719,Z2719⟩,Z3775⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4431,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u85 (R u71 Z1158 71) 85),Z5466,(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6252,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7601 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4842,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1364 u28 28),Z5670,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2241 107),Z6426,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3375⟩,⟨⟨Z654,Z5015,Z654,Z654⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5842 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2560,Z6672,Z2560,Z2560⟩,Z3611⟩,⟨⟨(R u84 Z905 84),Z5323,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u107 Z1805 107),(R Z6044 u80 80),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u126 Z2809 126),(R Z7031 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5369,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1871,(R Z6108 u74 74),Z1871,Z1871⟩,⟨(R Z2873 u127 127),(R (R Z7253 u28 28) u108 108),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4587 u63 63) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1215 84),(R (R Z5531 u63 63) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u104 Z2073 104),(R (R Z6310 u28 28) u80 80),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7738 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u107 Z529 107),Z4899,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1426,(R (R Z5731 u63 63) u127 127),Z1426,Z1426⟩,⟨Z2334,Z6532,Z2334,Z2334⟩,Z3445⟩,⟨⟨(R u7 Z725 7),Z5054,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),(R (R Z5871 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2645 116),(R Z6785 u80 80),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4046 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1056 85),Z5398,(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨Z1914,(R Z6148 u74 74),Z1914,Z1914⟩,⟨(R u116 (R u104 Z2921 104) 116),(R Z7416 u80 80),(R u116 (R u104 Z2921 104) 116),(R u116 (R u104 Z2921 104) 116)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4718 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1245 57),Z5606,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6352,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3302 126),(R Z7837 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R (R Z594 u74 74) u80 80) u108 108),Z4950,(R (R (R Z594 u74 74) u80 80) u108 108),(R (R (R Z594 u74 74) u80 80) u108 108)⟩,⟨(R (R (R Z1469 u21 21) u30 30) u61 61),Z5769,(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R (R Z1469 u21 21) u30 30) u61 61)⟩,⟨Z2431,Z6578,Z2431,Z2431⟩,Z3503⟩,⟨⟨Z783,Z5254,Z783,Z783⟩,⟨Z1736,(R Z5972 u80 80),Z1736,Z1736⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6859 u108 108),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3738⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4263,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u85 Z1103 85),(R (R Z5430 u63 63) u127 127),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u104 Z1963 104),Z6212,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2954 121),(R Z7548 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4794,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1336 u94 94),(R (R Z5646 u63 63) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u107 Z2226 107),Z6400,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3335⟩,⟨⟨Z632,(R (R Z4990 u63 63) u127 127),Z632,Z632⟩,⟨Z1581,(R (R Z5788 u63 63) u127 127),Z1581,Z1581⟩,⟨(R u57 Z2515 57),Z6630,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3568⟩,⟨⟨(R Z885 u20 20),Z5299,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1762,(R Z6014 u108 108),Z1762,Z1762⟩,⟨(R (R (R Z2743 u21 21) u54 54) u61 61),(R Z6898 u74 74),(R (R (R Z2743 u21 21) u54 54) u61 61),(R (R (R Z2743 u21 21) u54 54) u61 61)⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4467 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u85 (R u71 Z1167 71) 85),Z5471,(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u71 Z2018 71),Z6262,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7629 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z450,Z4861,Z450,Z450⟩,⟨Z1372,Z5687,Z1372,Z1372⟩,⟨Z2256,Z6440,Z2256,Z2256⟩,Z3384⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5032,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1639,(R (R Z5846 u63 63) u127 127),Z1639,Z1639⟩,⟨(R (R Z2586 u52 52) u54 54),Z6708,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3618⟩,⟨⟨Z917,Z5333,Z917,Z917⟩,⟨Z1820,Z6058,Z1820,Z1820⟩,⟨(R u126 Z2816 126),(R Z7059 u74 74),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z941 u20 20),Z5350,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1844 u40 40) u52 52),Z6070,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2828,(R (R Z7097 u28 28) u74 74),Z2828,Z2828⟩⟩,⟨⟨Z269,(R (R Z4510 u63 63) u127 127),Z269,Z269⟩,⟨(R u71 Z1175 71),Z5490,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 Z2057 104),Z6272,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u57 Z3020 57),Z7697,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z460,Z4881,Z460,Z460⟩,⟨Z1388,(R (R Z5697 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2261,Z6502,Z2261,Z2261⟩,Z3412⟩,⟨⟨(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),Z5039,(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5856 u63 63) u127 127),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2613,(R Z6731 u74 74),Z2613,Z2613⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3931,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1010 84),Z5376,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1893,(R Z6120 u74 74),Z1893,Z1893⟩,⟨Z2878,(R Z7289 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z306 7),Z4663,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1222,(R (R Z5550 u63 63) u127 127),Z1222,Z1222⟩,⟨(R u104 Z2078 104),(R Z6321 u80 80),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z7755 u28 28) u108 108),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z548,Z4925,Z548,Z548⟩,⟨Z1432,(R (R Z5742 u63 63) u127 127),Z1432,Z1432⟩,⟨(R Z2345 u110 110),(R Z6546 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3458⟩,⟨⟨(R u71 Z749 71),Z5206,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1714,Z5926,Z1714,Z1714⟩,⟨Z2656,(R Z6814 u108 108),Z2656,Z2656⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4071,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1067 85),Z5404,(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨(R Z1923 u69 69),Z6172,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u57 Z2939 57),(R (R Z7446 u28 28) u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4731 u63 63) u127 127),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u121 Z1271 121),Z5615,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2136,Z6366,Z2136,Z2136⟩,(R Z3315 u127 127)⟩,⟨⟨Z599,(R (R Z4965 u63 63) u127 127),Z599,Z599⟩,⟨(R u85 Z1490 85),Z5775,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R Z2451 u127 127),Z6600,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3531⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R (R Z5267 u63 63) u127 127),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1746,Z5986,Z1746,Z1746⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6885 u74 74),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3754⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4310 u63 63) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1129,Z5447,Z1129,Z1129⟩,⟨(R u7 Z1990 7),(R Z6234 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2959 121),(R Z7589 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4812 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1352,Z5659,Z1352,Z1352⟩,⟨(R u107 Z2234 107),(R Z6412 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3352⟩,⟨⟨(R Z646 u69 69),Z4998,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1601 u127 127),Z5833,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u121 Z2541 121),Z6644,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3589⟩,⟨⟨(R u84 Z894 84),(R (R Z5309 u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1787 u43 43),(R Z6029 u74 74),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u85 Z2761 85),(R Z6937 u80 80),(R u85 Z2761 85),(R u85 Z2761 85)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3864,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z948 84),Z5356,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u116 (R u104 Z1850 104) 116),Z6080,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨Z2837,(R (R Z7192 u28 28) u80 80),Z2837,Z2837⟩⟩,⟨⟨Z289,Z4562,Z289,Z289⟩,⟨Z1196,(R (R Z5498 u63 63) u127 127),Z1196,Z1196⟩,⟨(R u104 Z2064 104),Z6292,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7719 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z493,Z4887,Z493,Z493⟩,⟨Z1392,(R (R Z5704 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2295,Z6510,Z2295,Z2295⟩,Z3424⟩,⟨⟨(R u7 Z713 7),Z5044,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),(R (R Z5862 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2635 u52 52),(R Z6754 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3647⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4002,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5381 u63 63) u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1899,(R Z6134 u74 74),Z1899,Z1899⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R Z7353 u28 28),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4683,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1226 84),(R (R Z5571 u63 63) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u104 Z2082 104),(R Z6328 u80 80),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u126 Z3195 126),(R Z7772 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z555,Z4933,Z555,Z555⟩,⟨Z1436,(R (R Z5749 u63 63) u127 127),Z1436,Z1436⟩,⟨Z2405,(R Z6560 u28 28),Z2405,Z2405⟩,Z3472⟩,⟨⟨Z774,Z5218,Z774,Z774⟩,⟨Z1723,Z5956,Z1723,Z1723⟩,⟨(R u116 Z2694 116),(R (R Z6844 u28 28) u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4118 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 (R Z1074 u69 69) 85),Z5413,(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6192,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2946 57),(R Z7461 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4772,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),Z5633,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2159 u46 46),Z6376,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3321⟩,⟨⟨Z615,Z4977,Z615,Z615⟩,⟨Z1555,Z5780,Z1555,Z1555⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6608,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3546⟩,⟨⟨(R u65 Z851 65),Z5275,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1754,Z5994,Z1754,Z1754⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6890 u74 74),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,Z3762⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4367 u63 63) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1146 7),Z5459,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),Z6242,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),(R Z7594 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4836,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1359,Z5666,Z1359,Z1359⟩,⟨(R (R u107 Z2238 107) u108 108),Z6420,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3359⟩,⟨⟨(R Z651 u69 69),Z5006,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1605 u127 127),Z5838,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2550 121),(R Z6660 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3595⟩,⟨⟨(R u84 Z902 84),Z5316,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1791 u43 43),Z6038,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 Z2803 126),(R Z7005 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3874,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5362 u63 63) u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u104 Z1857 104),Z6098,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2855,(R Z7217 u28 28),Z2855,Z2855⟩⟩,⟨⟨Z293,Z4578,Z293,Z293⟩,⟨(R Z1207 u20 20),(R (R Z5508 u63 63) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u104 Z2070 104),(R Z6300 u80 80),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7734 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4892,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1423,Z5715,Z1423,Z1423⟩,⟨(R (R Z2316 u46 46) u61 61),Z6522,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3430⟩,⟨⟨(R u7 Z720 7),(R (R Z5050 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),(R (R Z5868 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2642 116),Z6771,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4027,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1051 85),Z5395,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1905,(R Z6142 u74 74),Z1905,Z1905⟩,⟨(R u104 Z2914 104),(R Z7384 u108 108),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4706 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1239 57),(R (R Z5583 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2115 121),(R Z6346 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3204 126),(R Z7799 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z564,Z4946,Z564,Z564⟩,⟨Z1443,Z5764,Z1443,Z1443⟩,⟨(R (R Z2427 u43 43) u63 63),Z6572,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3498⟩,⟨⟨Z779,(R (R Z5246 u63 63) u127 127),Z779,Z779⟩,⟨Z1732,Z5966,Z1732,Z1732⟩,⟨(R u116 Z2698 116),(R Z6852 u108 108),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4239,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1098 u21 21) u30 30) u54 54),(R (R Z5417 u63 63) u127 127),(R (R (R Z1098 u21 21) u30 30) u54 54),(R (R (R Z1098 u21 21) u30 30) u54 54)⟩,⟨Z1957,Z6202,Z1957,Z1957⟩,⟨(R u121 Z2951 121),(R Z7491 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4783 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5641,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),Z6390,(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,Z3326⟩,⟨⟨Z628,Z4987,Z628,Z628⟩,⟨(R Z1577 u63 63),(R (R Z5785 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2507,Z6620,Z2507,Z2507⟩,Z3563⟩,⟨⟨Z864,Z5294,Z864,Z864⟩,⟨Z1759,Z6004,Z1759,Z1759⟩,⟨Z2731,(R Z6894 u74 74),Z2731,Z2731⟩,Z3776⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4437,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u71 Z1161 71),Z5467,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6254 u28 28),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7614 u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4847,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1366 u28 28),(R (R Z5671 u63 63) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2253,Z6428,Z2253,Z2253⟩,Z3376⟩,⟨⟨Z657,Z5017,Z657,Z657⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5843,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6690 u108 108),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3613⟩,⟨⟨Z909,(R (R Z5326 u63 63) u127 127),Z909,Z909⟩,⟨(R u107 Z1808 107),Z6048,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u126 Z2812 126),(R (R Z7038 u74 74) u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1004 84),Z5371,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1876,(R (R Z6110 u74 74) u80 80),Z1876,Z1876⟩,⟨Z2874,(R Z7268 u108 108),Z2874,Z2874⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4646 u63 63) u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1217,(R (R Z5541 u63 63) u127 127),Z1217,Z1217⟩,⟨(R u104 Z2074 104),(R (R Z6312 u28 28) u80 80),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7740 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4900 u63 63) u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u84 Z1428 84),Z5734,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2336,(R Z6536 u28 28),Z2336,Z2336⟩,Z3446⟩,⟨⟨(R u71 Z742 71),(R (R Z5055 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),(R (R Z5872 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2646 116),(R Z6786 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4047 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 Z1058 85),Z5399,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R Z1919 u69 69),(R (R Z6154 u74 74) u108 108),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u116 (R u104 Z2923 104) 116),(R (R Z7434 u28 28) u80 80),(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4719 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),(R (R Z5607 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6358,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3303 126),(R Z7839 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R (R Z595 u74 74) u80 80) u108 108),(R (R Z4951 u63 63) u127 127),(R (R (R Z595 u74 74) u80 80) u108 108),(R (R (R Z595 u74 74) u80 80) u108 108)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5770,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u107 Z2432 107),Z6580,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3505⟩,⟨⟨Z811,Z5256,Z811,Z811⟩,⟨Z1739,Z5974,Z1739,Z1739⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6862,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4266,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u85 Z1105 85),Z5437,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u104 Z1966 104),(R Z6218 u108 108),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2955 121),(R Z7561 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4797,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1337 u74 74) u94 94),Z5648,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R u107 Z2228 107),Z6406,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3337⟩,⟨⟨Z635,Z4992,Z635,Z635⟩,⟨Z1582,Z5821,Z1582,Z1582⟩,⟨(R u57 Z2518 57),Z6632,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3570⟩,⟨⟨(R Z887 u20 20),Z5301,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1763,(R Z6016 u108 108),Z1763,Z1763⟩,⟨(R (R (R Z2744 u21 21) u54 54) u61 61),(R Z6900 u74 74),(R (R (R Z2744 u21 21) u54 54) u61 61),(R (R (R Z2744 u21 21) u54 54) u61 61)⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4473,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R (R Z5472 u63 63) u127 127),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u71 Z2019 71),Z6264,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7689 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z452,Z4862,Z452,Z452⟩,⟨Z1373,Z5689,Z1373,Z1373⟩,⟨Z2257,Z6448,Z2257,Z2257⟩,Z3385⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5035 u63 63) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1641,Z5848,Z1641,Z1641⟩,⟨(R u116 Z2589 116),(R Z6713 u74 74),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3619⟩,⟨⟨Z928,Z5334,Z928,Z928⟩,⟨Z1822,Z6060,Z1822,Z1822⟩,⟨(R u126 Z2818 126),(R (R (R Z7072 u28 28) u74 74) u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z942 u20 20),(R (R Z5351 u63 63) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 Z1845 104),Z6074,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2829,(R (R Z7128 u28 28) u74 74),Z2829,Z2829⟩⟩,⟨⟨Z270,(R (R Z4511 u63 63) u127 127),Z270,Z270⟩,⟨Z1182,Z5492,Z1182,Z1182⟩,⟨(R u104 Z2058 104),(R Z6280 u108 108),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u57 Z3022 57),(R Z7701 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z461,(R (R Z4882 u63 63) u127 127),Z461,Z461⟩,⟨Z1389,Z5700,Z1389,Z1389⟩,⟨Z2262,Z6504,Z2262,Z2262⟩,Z3413⟩,⟨⟨Z705,(R (R Z5041 u63 63) u127 127),Z705,Z705⟩,⟨(R (R Z1658 u80 80) u94 94),Z5858,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2626,(R (R Z6733 u74 74) u80 80),Z2626,Z2626⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3971 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5377,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1894,(R Z6126 u74 74),Z1894,Z1894⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R Z7298 u80 80),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),Z4666,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1223,Z5562,Z1223,Z1223⟩,⟨(R u104 Z2079 104),(R Z6322 u80 80),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7763 u28 28) u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z550,Z4927,Z550,Z550⟩,⟨Z1433,Z5745,Z1433,Z1433⟩,⟨(R Z2346 u110 110),(R Z6548 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3469⟩,⟨⟨(R u71 Z751 71),(R (R Z5207 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1717,Z5930,Z1717,Z1717⟩,⟨Z2658,(R Z6835 u108 108),Z2658,Z2658⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4094,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 (R Z1070 u69 69) 85),Z5406,(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨Z1924,(R Z6176 u80 80),Z1924,Z1924⟩,⟨(R u57 Z2940 57),(R (R (R Z7449 u28 28) u80 80) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z334,Z4748,Z334,Z334⟩,⟨(R u121 Z1274 121),(R (R Z5616 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2138,Z6368,Z2138,Z2138⟩,Z3317⟩,⟨⟨Z603,Z4972,Z603,Z603⟩,⟨(R Z1496 u94 94),Z5777,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2454,Z6602,Z2454,Z2454⟩,Z3533⟩,⟨⟨(R u65 Z845 65),Z5270,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1749,Z5988,Z1749,Z1749⟩,⟨(R u116 (R u84 Z2708 84) 116),(R (R Z6886 u74 74) u80 80),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,Z3756⟩⟩,⟨⟨⟨Z163,(R (R Z4311 u63 63) u127 127),Z163,Z163⟩,⟨(R u7 Z1135 7),Z5450,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),(R Z6236 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2960 121),(R Z7590 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4824,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1353,Z5661,Z1353,Z1353⟩,⟨(R u107 Z2235 107),Z6414,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3353⟩,⟨⟨(R Z647 u69 69),Z5000,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1602 u127 127),(R (R Z5834 u63 63) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u121 Z2542 121),Z6650,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3591⟩,⟨⟨Z895,(R (R Z5311 u63 63) u127 127),Z895,Z895⟩,⟨Z1788,(R Z6030 u74 74),Z1788,Z1788⟩,⟨(R u85 Z2764 85),(R Z6939 u80 80),(R u85 Z2764 85),(R u85 Z2764 85)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3866,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z952 84),Z5357,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z1851 104),(R Z6086 u108 108),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2851 u63 63),(R Z7195 u80 80),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z290,Z4566,Z290,Z290⟩,⟨Z1197,(R (R Z5502 u63 63) u127 127),Z1197,Z1197⟩,⟨(R u104 Z2067 104),(R Z6294 u80 80),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 Z3048 121),(R Z7727 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z514,(R (R Z4888 u63 63) u127 127),Z514,Z514⟩,⟨Z1393,(R (R Z5706 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2308,Z6512,Z2308,Z2308⟩,Z3425⟩,⟨⟨(R u7 Z714 7),Z5045,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),Z5864,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2636 u52 52),Z6756,(R Z2636 u52 52),(R Z2636 u52 52)⟩,Z3649⟩⟩,⟨⟨⟨Z35,Z4006,Z35,Z35⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5391,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1900,(R Z6136 u74 74),Z1900,Z1900⟩,⟨(R u116 Z2905 116),Z7370,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4689 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1228,Z5575,Z1228,Z1228⟩,⟨Z2083,(R (R Z6334 u80 80) u108 108),Z2083,Z2083⟩,⟨(R u126 Z3197 126),(R Z7778 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z557,Z4935,Z557,Z557⟩,⟨(R u84 Z1437 84),Z5750,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2423 u43 43),(R Z6566 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3488⟩,⟨⟨Z775,(R (R Z5221 u63 63) u127 127),Z775,Z775⟩,⟨Z1724,(R Z5958 u74 74),Z1724,Z1724⟩,⟨(R u116 Z2695 116),(R Z6847 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3715⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z4119 u63 63) u127 127),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z5414 u63 63) u127 127),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6194 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),(R Z7468 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4774,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1280 121),Z5635,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2161 u46 46),Z6378,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3322⟩,⟨⟨Z620,(R (R Z4978 u63 63) u127 127),Z620,Z620⟩,⟨Z1558,Z5781,Z1558,Z1558⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6614 u108 108),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3547⟩,⟨⟨(R u65 Z853 65),(R (R Z5276 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1756,Z5996,Z1756,Z1756⟩,⟨(R u116 (R u84 Z2712 84) 116),(R (R Z6891 u28 28) u74 74),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4419 u63 63) u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u7 Z1148 7),Z5462,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),Z6244,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2964 121),(R Z7596 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4837 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1360,Z5668,Z1360,Z1360⟩,⟨(R (R u107 Z2239 107) u108 108),Z6422,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3372⟩,⟨⟨Z652,Z5008,Z652,Z652⟩,⟨Z1606,Z5839,Z1606,Z1606⟩,⟨(R u121 Z2551 121),Z6664,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3596⟩,⟨⟨(R u84 Z903 84),Z5317,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u107 Z1793 107),Z6040,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u126 Z2806 126),Z7009,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1001 84),Z5363,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u116 Z1860 116),Z6100,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2863,(R Z7223 u108 108),Z2863,Z2863⟩⟩,⟨⟨(R Z294 u69 69),Z4582,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z1209 84),Z5517,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u104 Z2071 104),(R Z6306 u80 80),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3071,(R Z7735 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4893 u63 63) u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1424,(R (R Z5716 u63 63) u127 127),Z1424,Z1424⟩,⟨(R (R Z2318 u46 46) u61 61),Z6524,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3441⟩,⟨⟨(R u7 Z722 7),Z5052,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),Z5869,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2643 116),Z6772,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4030,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1053 85),(R (R Z5396 u63 63) u127 127),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨Z1909,(R Z6144 u74 74),Z1909,Z1909⟩,⟨(R u116 (R u104 Z2916 104) 116),(R Z7404 u80 80),(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4707 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1242 57),(R (R Z5586 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),(R Z6348 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7804 u108 108),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z580,Z4947,Z580,Z580⟩,⟨Z1447,(R (R Z5767 u63 63) u127 127),Z1447,Z1447⟩,⟨(R u107 Z2428 107),Z6574,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3500⟩,⟨⟨Z780,Z5248,Z780,Z780⟩,⟨Z1734,Z5968,Z1734,Z1734⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6856,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4251 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1100 u21 21) u30 30) u54 54),Z5427,(R (R (R Z1100 u21 21) u30 30) u54 54),(R (R (R Z1100 u21 21) u30 30) u54 54)⟩,⟨Z1960,Z6206,Z1960,Z1960⟩,⟨(R u121 Z2952 121),Z7531,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4787,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1312 u28 28),(R (R Z5642 u63 63) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2187 u74 74) u110 110),Z6392,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,Z3331⟩,⟨⟨Z629,Z4988,Z629,Z629⟩,⟨(R Z1579 u63 63),Z5786,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2509 57),Z6626,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3564⟩,⟨⟨Z869,Z5296,Z869,Z869⟩,⟨Z1760,Z6006,Z1760,Z1760⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6895 u74 74),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3778⟩⟩,⟨⟨⟨Z189,(R (R Z4465 u63 63) u127 127),Z189,Z189⟩,⟨(R u71 Z1163 71),Z5468,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6256 u28 28),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7615,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4848 u63 63) u127 127),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1369,Z5685,Z1369,Z1369⟩,⟨Z2254,(R Z6434 u108 108),Z2254,Z2254⟩,Z3378⟩,⟨⟨Z663,Z5019,Z663,Z663⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5844,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6698 u108 108),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3614⟩,⟨⟨Z910,Z5329,Z910,Z910⟩,⟨Z1814,Z6050,Z1814,Z1814⟩,⟨(R u126 Z2813 126),(R (R Z7043 u28 28) u74 74),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5372 u63 63) u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1879,(R (R Z6112 u74 74) u80 80),Z1879,Z1879⟩,⟨(R Z2875 u127 127),(R Z7274 u108 108),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4647 u63 63) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z1219 84),Z5544,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u104 Z2075 104),(R Z6314 u80 80),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z7744 u28 28) u108 108),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z540,Z4901,Z540,Z540⟩,⟨(R u84 Z1429 84),(R (R Z5737 u63 63) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2339,(R Z6538 u28 28),Z2339,Z2339⟩,Z3451⟩,⟨⟨(R u71 Z745 71),(R (R Z5056 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),Z5886,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2647 116),(R (R Z6789 u80 80) u108 108),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4058,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1060 85),Z5401,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R Z1920 u69 69),(R Z6158 u74 74),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u104 Z2924 104),(R Z7437 u80 80),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4727 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1265 121),Z5611,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6360,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u126 Z3304 126)⟩,⟨⟨(R (R Z596 u74 74) u108 108),Z4958,(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨(R (R (R Z1472 u21 21) u30 30) u61 61),Z5772,(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R (R Z1472 u21 21) u30 30) u61 61)⟩,⟨(R u107 Z2434 107),(R Z6586 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3506⟩,⟨⟨(R u1 Z814 1),(R (R Z5257 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1741,Z5976,Z1741,Z1741⟩,⟨(R u116 Z2703 116),(R Z6865 u108 108),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3741⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4274,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u85 Z1108 85),(R (R Z5442 u63 63) u127 127),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1969,(R Z6220 u108 108),Z1969,Z1969⟩,⟨(R u121 Z2956 121),(R Z7578 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4798 u63 63) u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R Z5649 u63 63) u127 127),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R u107 Z2230 107),Z6408,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3339⟩,⟨⟨Z638,Z4994,Z638,Z638⟩,⟨Z1590,(R (R Z5822 u63 63) u127 127),Z1590,Z1590⟩,⟨Z2530,(R Z6638 u108 108),Z2530,Z2530⟩,Z3572⟩,⟨⟨(R Z888 u20 20),(R (R Z5302 u63 63) u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1764,Z6020,Z1764,Z1764⟩,⟨Z2746,(R Z6913 u108 108),Z2746,Z2746⟩,Z3786⟩⟩,⟨⟨⟨Z247,Z4474,Z247,Z247⟩,⟨(R u85 (R u71 Z1171 71) 85),(R (R Z5487 u63 63) u127 127),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u71 Z2021 71),Z6266,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7690 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z453,Z4863,Z453,Z453⟩,⟨Z1375,Z5691,Z1375,Z1375⟩,⟨Z2258,(R Z6494 u28 28),Z2258,Z2258⟩,Z3386⟩,⟨⟨(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),Z5036,(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5849 u63 63) u127 127),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u116 Z2598 116),(R Z6721 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3620⟩,⟨⟨Z935,Z5336,Z935,Z935⟩,⟨Z1827,(R Z6062 u28 28),Z1827,Z1827⟩,⟨Z2821,(R (R Z7073 u74 74) u80 80),Z2821,Z2821⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28934 ok28934)
