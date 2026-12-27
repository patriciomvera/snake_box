import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s42471 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293443) (lf 909828289731313684) (lf 57349)) (node (lf 11476983971) (lf 1035951066443415563) (lf 11476983971) (lf 11476983971)) (node (lf 106115691372703) (lf 8633941017687197483062) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826911) (lf 1130514566540247052) (lf 1826911) (lf 1826911))) (node (node (lf 614411) (lf 3178801) (lf 7453250308979743342630) (lf 614411)) (node (lf 828759099600830600) (lf 8855301930079440338968) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 126458200129730) (lf 8265105220901695832128) (lf 126458200129730) (lf 126458200129730)) (node (lf 9003074083391570215076) (lf 1130494776941264932) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 12013723795) (lf 3391845) (lf 7969876249829001691198) (lf 12013723795)) (node (lf 62126769446957) (lf 8412535047308448284716) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449731147) (lf 1008923970718318676) (lf 7449731147) (lf 7449731147)) (node (lf 1941733) (lf 1130525564072607792) (lf 1941733) (lf 1941733))) (node (node (lf 14564139161) (lf 864790088797028363) (lf 14564139161) (lf 14564139161)) (node (lf 105015777091735) (lf 8855256909476329340980) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577667287) (lf 8855464099248444571744) (lf 16577667287) (lf 16577667287)) (node (lf 9224480056518695862450) (lf 909828288926007304) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1597573) (lf 3178765) (lf 7453250300183650320406) (lf 1597573)) (node (lf 12148056227) (lf 1117021358502264843) (lf 12148056227) (lf 12148056227)) (node (lf 12953575601) (lf 1035927976699134006) (lf 12953575601) (lf 12953575601)) (node (lf 122610245099679) (lf 138001058529300) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1417357) (lf 3440955) (lf 7010555475006696325162) (lf 1417357)) (node (lf 26941055131685) (lf 1053925882802634776) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399305) (lf 9150593972437638709312) (lf 14027399305) (lf 14027399305)) (node (lf 16040911015) (lf 1130525563267301412) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268876933) (lf 3309935) (lf 10268876933) (lf 10268876933)) (node (lf 11879686289) (lf 7896107278036934131756) (lf 11879686289) (lf 11879686289)) (node (lf 12396716465226540187664) (lf 1117015860944044116) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7449927727) (lf 1130511271360757822) (lf 7449927727) (lf 7449927727))) (node (node (lf 1548437) (lf 100061195714571) (lf 1548437) (lf 1548437)) (node (lf 12416639157) (lf 8412616116499787612212) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348761) (lf 9150666050922397696102) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712130775) (lf 6272559594774731063308) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 2483200005) (lf 3326229) (lf 7453232287984164061210) (lf 2483200005)) (node (lf 1368103) (lf 9150359763266782461976) (lf 1368103) (lf 1368103)) (node (lf 15235326147) (lf 8412724203990356328502) (lf 15235326147) (lf 15235326147)) (node (lf 17248821471) (lf 1130500273559961622) (lf 17248821471) (lf 17248821471))) (node (node (lf 1433739) (lf 3424585) (lf 8191327239711350259754) (lf 1433739)) (node (lf 8707709976289488486564) (lf 8412724187497681911832) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12175256455500754599946) (lf 1053952271081701448) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1876169) (lf 1130517866820010022) (lf 1876169) (lf 1876169))) (node (node (lf 84023517546408279781031942) (lf 3473785) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 417827) (lf 8265105209906579554348) (lf 417827) (lf 417827)) (node (lf 8855446076609906933904) (lf 8412724221582542372950) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 202317723713616) (lf 1130517869235929162) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14966579355) (lf 1053947875249963072) (lf 14966579355) (lf 14966579355)) (node (lf 16711622809) (lf 8486466143189543338036) (lf 16711622809) (lf 16711622809)) (node (lf 103972048106303450790821912) (lf 134702523547656) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2056427) (lf 828752500785184780) (lf 2056427) (lf 2056427)))) (node (node (node (lf 319495) (lf 3309861) (lf 7453250307880231714852) (lf 319495)) (node (lf 1368229) (lf 7896026202248525037592) (lf 1368229) (lf 1368229)) (node (lf 15369543875) (lf 7896107289032050409536) (lf 15369543875) (lf 15369543875)) (node (lf 15369789635) (lf 1103473178505953306) (lf 15369789635) (lf 15369789635))) (node (node (lf 14026940557) (lf 3490133) (lf 972881985465417790) (lf 14026940557)) (node (lf 11879702699) (lf 7084360466799689891884) (lf 11879702699) (lf 11879702699)) (node (lf 13624713357) (lf 8412724213885960978504) (lf 13624713357) (lf 13624713357)) (node (lf 131407411962059) (lf 1130522265135022122) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10330573011789929414664) (lf 900803493189845003) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101716973625493) (lf 9150593961442522431532) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704933397) (lf 8486511200076538052698) (lf 5704933397) (lf 5704933397)) (node (lf 1666396739890462770) (lf 5682227753418909384712) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 15100747921) (lf 128649974677515) (lf 15100747921) (lf 15100747921)) (node (lf 1564735) (lf 8634103146174271488052) (lf 1564735) (lf 1564735)) (node (lf 6376087579) (lf 1130484879725854732) (lf 6376087579) (lf 6376087579)) (node (lf 210014103650366) (lf 7969849200743446724620) (lf 210014103650366) (lf 210014103650366))))) (node (node (node (node (lf 548869) (lf 3416479) (lf 7453340371076686266388) (lf 548869)) (node (lf 15235113123) (lf 1117015860944044043) (lf 15235113123) (lf 15235113123)) (node (lf 105565935485086) (lf 7896107283534492270646) (lf 105565935485086) (lf 105565935485086)) (node (lf 6510338079) (lf 1130525561656688652) (lf 6510338079) (lf 6510338079))) (node (node (lf 1663115) (lf 3309873) (lf 882806693175001126) (lf 1663115)) (node (lf 7181033515) (lf 8043681219631762702360) (lf 7181033515) (lf 7181033515)) (node (lf 48933703852101) (lf 8855401031261475225664) (lf 48933703852101) (lf 48933703852101)) (node (lf 1612353545167495266) (lf 1130500274499485732) (lf 1612353545167495266) (lf 1612353545167495266))) (node (node (lf 7748434236364146507923) (lf 3539301) (lf 7969930293024530235454) (lf 7748434236364146507923)) (node (lf 11216124835161333678124) (lf 9150404810258172526636) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14966989007) (lf 1080981565829988436) (lf 14966989007) (lf 14966989007)) (node (lf 62129856929895) (lf 138001461477438) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 6107127827) (lf 981883680853491723) (lf 6107127827) (lf 6107127827)) (node (lf 105015642841255) (lf 7896071253637961613364) (lf 105015642841255) (lf 105015642841255)) (node (lf 16577716439) (lf 9150621011627589025888) (lf 16577716439) (lf 16577716439)) (node (lf 2023543) (lf 7453340364479616499720) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335443) (lf 3293453) (lf 936849887629803542) (lf 1335443)) (node (lf 125906229436579) (lf 6641602569237720039448) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953526449) (lf 8265105215404137693238) (lf 12953526449) (lf 12953526449)) (node (lf 1008928926708908190) (lf 1130514567077117972) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 647185) (lf 3375425) (lf 909828291207708714) (lf 647185)) (node (lf 1351106279510458404) (lf 8265105198911463276568) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 119311039013061) (lf 9150611986836148224064) (lf 119311039013061) (lf 119311039013061)) (node (lf 15504023753) (lf 1130496976098770982) (lf 15504023753) (lf 15504023753))) (node (node (lf 810731505810817156) (lf 3457393) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 132503030833297) (lf 8486403088396713525292) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027448521) (lf 1117018059967332436) (lf 14027448521) (lf 14027448521)) (node (lf 132507192090799) (lf 1103500668712976446) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 2080595991) (lf 1080963973643681799) (lf 2080595991) (lf 2080595991)) (node (lf 106115288719513) (lf 9150485879449511854132) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287332425) (lf 1103463281693196296) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577650871) (lf 7231790286609372577804) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 10000343173) (lf 3277079) (lf 882806692369694746) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 810731501447970840) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14161633475) (lf 9150593966940080570422) (lf 14161633475) (lf 14161633475)) (node (lf 17248821457) (lf 1103489670912180246) (lf 17248821457) (lf 17248821457))) (node (node (lf 1695919) (lf 3244363) (lf 972878686393663536) (lf 1695919)) (node (lf 8707709976289488437388) (lf 9150593950447406153752) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893198019) (lf 8265105225299742343240) (lf 13893198019) (lf 13893198019)) (node (lf 2040009) (lf 1130525563401519142) (lf 2040009) (lf 2040009))) (node (node (lf 118209782145171) (lf 3219847) (lf 118209782145171) (lf 118209782145171)) (node (lf 12148170899) (lf 8855401020266358947884) (lf 12148170899) (lf 12148170899)) (node (lf 5704933443) (lf 9150593984532266614870) (lf 5704933443) (lf 5704933443)) (node (lf 16175194289) (lf 1130534361910591562) (lf 16175194289) (lf 16175194289))) (node (node (lf 1302681) (lf 963880277192015879) (lf 1302681) (lf 1302681)) (node (lf 3422904347) (lf 8265123228703135580212) (lf 3422904347) (lf 3422904347)) (node (lf 119311441666201) (lf 1103489669972656136) (lf 119311441666201) (lf 119311441666201)) (node (lf 2056381) (lf 7453232280287582666764) (lf 2056381) (lf 2056381)))) (node (node (node (lf 79791760533807327459983364) (lf 3260711) (lf 7969786163542802956324) (lf 79791760533807327459983364)) (node (lf 1515687) (lf 8486322012608304431128) (lf 1515687) (lf 1515687)) (node (lf 1026930679425286276) (lf 8486403099391829803072) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15504007331) (lf 1130500273828397082) (lf 15504007331) (lf 15504007331))) (node (node (lf 1712273) (lf 3490135) (lf 936856486981271620) (lf 1712273)) (node (lf 11745452199) (lf 8043591158634331406380) (lf 11745452199) (lf 11745452199)) (node (lf 15906513037) (lf 9150593976835685220424) (lf 15906513037) (lf 15906513037)) (node (lf 9224444023324234498250) (lf 138001058758704) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 101715094462613) (lf 1035911486507892760) (lf 101715094462613) (lf 101715094462613)) (node (lf 9002857884217955877012) (lf 8855473077860397006892) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5704818709) (lf 8486529214475047567450) (lf 5704818709) (lf 5704818709)) (node (lf 2007251) (lf 7453151213295266594824) (lf 2007251) (lf 2007251))) (node (node (lf 1335331) (lf 136347495596043) (lf 1335331) (lf 1335331)) (node (lf 35738356211759) (lf 8855473082258443518004) (lf 35738356211759) (lf 35738356211759)) (node (lf 52232909905947) (lf 1103472078054785036) (lf 52232909905947) (lf 52232909905947)) (node (lf 17248952545) (lf 8191327223218675843084) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 286731) (lf 3547567) (lf 7969903248337021779988) (lf 286731)) (node (lf 55528357404707) (lf 1117018059967332359) (lf 55528357404707) (lf 55528357404707)) (node (lf 175926223028272) (lf 8486403093894271664182) (lf 175926223028272) (lf 175926223028272)) (node (lf 6376054863) (lf 1130485979774369812) (lf 6376054863) (lf 6376054863))) (node (node (lf 9887652990688889487364) (lf 3473717) (lf 999900283486847014) (lf 9887652990688889487364)) (node (lf 129204227498147) (lf 8633977029991542095896) (lf 129204227498147) (lf 129204227498147)) (node (lf 1477229061188648968) (lf 8486484164185122619456) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 1892579) (lf 1130507971080994852) (lf 1892579) (lf 1892579))) (node (node (lf 46732801155093) (lf 3457383) (lf 8781650096957661364312) (lf 46732801155093)) (node (lf 11216124835161333661712) (lf 8043645201829859950636) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16040714443) (lf 1035947767908483156) (lf 16040714443) (lf 16040714443)) (node (lf 62129856897103) (lf 134704134553680) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 120407194820755) (lf 1053941275965161479) (lf 120407194820755) (lf 120407194820755)) (node (lf 135802505322647) (lf 8486367063997741006900) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061571222) (lf 8634112179761805312100) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147447) (lf 7674755336560062316552) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1089541) (lf 3244303) (lf 7969849206241004863510) (lf 1089541)) (node (lf 12148056197) (lf 774702704428941336) (lf 12148056197) (lf 12148056197)) (node (lf 1597507) (lf 8855401025763917086774) (lf 1597507) (lf 1597507)) (node (lf 6510338137) (lf 1103512760522489876) (lf 6510338137) (lf 6510338137))) (node (node (lf 647199) (lf 3522881) (lf 7453340383171314171946) (lf 647199)) (node (lf 97318390292621) (lf 8855401009271242670104) (lf 97318390292621) (lf 97318390292621)) (node (lf 119310502109321) (lf 8855491103254022799424) (lf 119310502109321) (lf 119310502109321)) (node (lf 1974503) (lf 138001058676774) (lf 1974503) (lf 1974503))) (node (node (lf 30238650343447) (lf 3391859) (lf 30238650343447) (lf 30238650343447)) (node (lf 132504104607889) (lf 963864884029325356) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101206729) (lf 1080992560946430036) (lf 15101206729) (lf 15101206729)) (node (lf 1080995317913796814) (lf 1130534361105285182) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 6375596055) (lf 105558753935367) (lf 6375596055) (lf 6375596055)) (node (lf 136901614297241) (lf 1026919677798547508) (lf 136901614297241) (lf 136901614297241)) (node (lf 48933972287513) (lf 1130488177992351752) (lf 48933972287513) (lf 48933972287513)) (node (lf 25233924214) (lf 8191020978444014092300) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 11074117765) (lf 3195163) (lf 7453340374375221149722) (lf 11074117765)) (node (lf 12282290339) (lf 8412526029114077249560) (lf 12282290339) (lf 12282290339)) (node (lf 55530236715075) (lf 9150611981338590085174) (lf 55530236715075) (lf 55530236715075)) (node (lf 7181475939) (lf 1130517865746268182) (lf 7181475939) (lf 7181475939))) (node (node (lf 3288473613) (lf 3178833) (lf 8781505959779352690736) (lf 3288473613)) (node (lf 4228259887) (lf 9150611964845915668504) (lf 4228259887) (lf 4228259887)) (node (lf 15772246211) (lf 8855401035659521736776) (lf 15772246211) (lf 15772246211)) (node (lf 1630363545429098570) (lf 1130500274902138922) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 963870386017198226) (lf 3408255) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1482805) (lf 8486484153190006341676) (lf 1482805) (lf 1482805)) (node (lf 102157552558725185994768402) (lf 9150611998930776129622) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17248952529) (lf 1130534362313244752) (lf 17248952529) (lf 17248952529))) (node (node (lf 15100797081) (lf 117657073008724) (lf 15100797081) (lf 15100797081)) (node (lf 172626681348122) (lf 8855419039062914973748) (lf 172626681348122) (lf 172626681348122)) (node (lf 1117015867454570696) (lf 1130517864806744072) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2007277) (lf 828759097855049740) (lf 2007277) (lf 2007277)))) (node (node (node (lf 10268778629) (lf 3195179) (lf 972878685588357156) (lf 10268778629)) (node (lf 1450149) (lf 7379562404179991855128) (lf 1450149) (lf 1450149)) (node (lf 14430101705) (lf 963875879145603136) (lf 14430101705) (lf 14430101705)) (node (lf 1876069) (lf 1130511268944838682) (lf 1876069) (lf 1876069))) (node (node (lf 1812111379) (lf 3342681) (lf 972888582535184458) (lf 1812111379)) (node (lf 16040452263) (lf 8855247897879028072492) (lf 16040452263) (lf 16040452263)) (node (lf 129756332376204) (lf 9150611991234194735176) (lf 129756332376204) (lf 129756332376204)) (node (lf 9224444022773874507946) (lf 1130511270421233712) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 119307280507017) (lf 810742494416699403) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638307581975) (lf 9150666019036560490540) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641470487) (lf 8634112174264247173210) (lf 52232641470487) (lf 52232641470487)) (node (lf 2023635) (lf 828747002958528520) (lf 2023635) (lf 2023635))) (node (node (lf 2886000675) (lf 1035945571368353878) (lf 2886000675) (lf 2886000675)) (node (lf 4228309039) (lf 9150666023434607001652) (lf 4228309039) (lf 4228309039)) (node (lf 120410684874907) (lf 1130496974353940492) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162371) (lf 7453178241490100633620) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227913) (lf 7453178242589612261398) (lf 77978150488493595035746308)) (node (lf 55528357404677) (lf 1053968763756265483) (lf 55528357404677) (lf 55528357404677)) (node (lf 21475369008) (lf 963870381587464246) (lf 21475369008) (lf 21475369008)) (node (lf 123710025195727) (lf 1130496974890811412) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 11611021453) (lf 3424567) (lf 8781505954281794551846) (lf 11611021453)) (node (lf 1053937981860438154) (lf 981868287690965016) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1646789) (lf 8412724209487914467392) (lf 1646789) (lf 1646789)) (node (lf 1892519) (lf 1103496268921569316) (lf 1892519) (lf 1892519))) (node (node (lf 83418980840614172431630340) (lf 3457387) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953460911) (lf 8633941012189639344172) (lf 12953460911) (lf 12953460911)) (node (lf 1712209) (lf 1026943867054456916) (lf 1712209) (lf 1712209)) (node (lf 61030076833871) (lf 134705074077790) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1548443) (lf 1080962874132037643) (lf 1548443) (lf 1548443)) (node (lf 9076626847213796245654) (lf 900818887158333492) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882133) (lf 9150639028225121796196) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798679) (lf 5534689831825006821388) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 4630585349) (lf 3178773) (lf 7969903249436533407766) (lf 4630585349)) (node (lf 125906229502117) (lf 8412490000317058220056) (lf 125906229502117) (lf 125906229502117)) (node (lf 6644392003) (lf 8486484158687564480566) (lf 6644392003) (lf 6644392003)) (node (lf 123710025179345) (lf 1130493676490096662) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1302673) (lf 3227973) (lf 7674755355251759988778) (lf 1302673)) (node (lf 97318390243469) (lf 8486484142194890063896) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399305) (lf 981894675970031688) (lf 14027399305) (lf 14027399305)) (node (lf 16712081637) (lf 1130511269750145062) (lf 16712081637) (lf 16712081637))) (node (node (lf 84022336846697872777953286) (lf 3375481) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 434227) (lf 1035922479140995116) (lf 434227) (lf 434227)) (node (lf 15101206673) (lf 8486484176279750525014) (lf 15101206673) (lf 15101206673)) (node (lf 1080995317645164718) (lf 1103503967650562116) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1564831) (lf 1008911878976176192) (lf 1564831) (lf 1564831)) (node (lf 12416622745) (lf 1116991671688134708) (lf 12416622745) (lf 12416622745)) (node (lf 66526963769369) (lf 1103475376321282056) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712130745) (lf 7453178237092054122508) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 13221798021) (lf 3326235) (lf 8191264180520473935898) (lf 13221798021)) (node (lf 1035927981531652258) (lf 9150395792063801491480) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 55531042021381) (lf 8855491097756464660534) (lf 55531042021381) (lf 55531042021381)) (node (lf 6913024067) (lf 1103512760656707606) (lf 6913024067) (lf 6913024067))) (node (node (lf 5436219409) (lf 3195219) (lf 8191327243009885143088) (lf 5436219409)) (node (lf 7449468971) (lf 8855491081263790243864) (lf 7449468971) (lf 7449468971)) (node (lf 8634058124478159274122) (lf 8486484168583169130568) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13355938164155175485482) (lf 1130511270018580522) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 13745439023113) (lf 3539327) (lf 13745439023113) (lf 13745439023113)) (node (lf 1387137825643986964) (lf 8412724198492798189612) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698569923) (lf 8855491115348650704982) (lf 14698569923) (lf 14698569923)) (node (lf 974899) (lf 1130534362850115672) (lf 974899) (lf 974899))) (node (node (lf 1843353) (lf 125353654517844) (lf 1843353) (lf 1843353)) (node (lf 1581245) (lf 8634085131775761973300) (lf 1581245) (lf 1581245)) (node (lf 9150593986187843141784) (lf 1130525561388253192) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 7449862207) (lf 909828289194442764) (lf 7449862207) (lf 7449862207)))) (node (node (node (lf 1138699) (lf 3375405) (lf 7453367401470543560740) (lf 1138699)) (node (lf 12416589961) (lf 8265006119719660945432) (lf 12416589961) (lf 12416589961)) (node (lf 15503909059) (lf 1035933474257272896) (lf 15503909059) (lf 15503909059)) (node (lf 1603336999258325028) (lf 1130522264061280282) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 10403094675) (lf 3318163) (lf 1071971072872398928) (lf 10403094675)) (node (lf 35737416622125) (lf 819749695819005996) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436465227) (lf 8855491107652069310536) (lf 5436465227) (lf 5436465227)) (node (lf 15906726061) (lf 1130517867491098672) (lf 15906726061) (lf 15906726061))) (node (node (lf 14563877013) (lf 1035922481624170540) (lf 14563877013) (lf 14563877013)) (node (lf 11437512780695877238806) (lf 7896026217641687826484) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564384979) (lf 9150639022727563657306) (lf 14564384979) (lf 14564384979)) (node (lf 2056371) (lf 7453232278088559411208) (lf 2056371) (lf 2056371))) (node (node (lf 11208532131) (lf 1053962168901124186) (lf 11208532131) (lf 11208532131)) (node (lf 516127) (lf 8043645207327418089526) (lf 516127) (lf 516127)) (node (lf 1126020317460381850) (lf 138001058463756) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3227907) (lf 7453250299084138692628) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 936849887495585812) (lf 90117)) (node (lf 12013854883) (lf 1035951068926492768) (lf 12013854883) (lf 12013854883)) (node (lf 864796144030826654) (lf 8855301946572114755638) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690034775) (lf 1103496267310956556) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1155211) (lf 3211569) (lf 828759099599880230) (lf 1155211)) (node (lf 1400875) (lf 9150449835259330035736) (lf 1400875) (lf 1400875)) (node (lf 126458200178888) (lf 8412679173491640680512) (lf 126458200178888) (lf 126458200178888)) (node (lf 1892455) (lf 1103475378200330276) (lf 1892455) (lf 1892455))) (node (node (lf 14161207443) (lf 3424613) (lf 8781532989073698357310) (lf 14161207443)) (node (lf 62125695672337) (lf 8486322023603420708908) (lf 62125695672337) (lf 62125695672337)) (node (lf 7449862223) (lf 1026938369496236116) (lf 7449862223) (lf 7449862223)) (node (lf 15906676909) (lf 1103512762401538096) (lf 15906676909) (lf 15906676909))) (node (node (lf 7969822186296669536392) (lf 900818886352863243) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717107859607) (lf 9150404814656219037748) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384919) (lf 9150612004428334268512) (lf 14564384919) (lf 14564384919)) (node (lf 2040053) (lf 936849886690279432) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1204363) (lf 3195149) (lf 7453277321781414592534) (lf 1204363)) (node (lf 15369281699) (lf 1117021359777448042) (lf 15369281699) (lf 15369281699)) (node (lf 17248559295) (lf 1053942375477051446) (lf 17248559295) (lf 17248559295)) (node (lf 1008928926708973774) (lf 1103486372243030036) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 139275) (lf 3473723) (lf 7453277332776530870314) (lf 139275)) (node (lf 26941055131661) (lf 1080947480969510936) (lf 26941055131661) (lf 26941055131661)) (node (lf 1777865) (lf 8486529200181396406336) (lf 1777865) (lf 1777865)) (node (lf 16577781927) (lf 1103512761596231716) (lf 16577781927) (lf 16577781927))) (node (node (lf 12147957909) (lf 3375473) (lf 12147957909) (lf 12147957909)) (node (lf 16174686381) (lf 8043681230626878980140) (lf 16174686381) (lf 16174686381)) (node (lf 12396716473473078771728) (lf 1035953265466703956) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 110620845065368920025317422) (lf 1103492972131467326) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1548429) (lf 100064886947894) (lf 1548429) (lf 1548429)) (node (lf 101717107974297) (lf 8486403092794760036404) (lf 101717107974297) (lf 101717107974297)) (node (lf 66526426882121) (lf 9150666053121420951658) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130743) (lf 6493920523659648335884) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4630683653) (lf 3162391) (lf 7453250302382673575962) (lf 4630683653)) (node (lf 56628540137507) (lf 6715425574329711493144) (lf 56628540137507) (lf 56628540137507)) (node (lf 1663171) (lf 8486511180285328752694) (lf 1663171) (lf 1663171)) (node (lf 141302345441489) (lf 134702523662358) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1695883) (lf 3457353) (lf 855785096081817648) (lf 1695883)) (node (lf 8707655931444491223180) (lf 8486511163792654336024) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12175328513094792527882) (lf 1080973869248577608) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16712081609) (lf 1103500667102363686) (lf 16712081609) (lf 16712081609))) (node (node (lf 118207768879251) (lf 3506553) (lf 118207768879251) (lf 118207768879251)) (node (lf 417811) (lf 8412679162496524402732) (lf 417811) (lf 417811)) (node (lf 1728595) (lf 8486511197877514797142) (lf 1728595) (lf 1728595)) (node (lf 202317723713584) (lf 1103500669518282826) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 12819095703) (lf 1116998268757737479) (lf 12819095703) (lf 12819095703)) (node (lf 9150449853405433594008) (lf 8634040095779488186420) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 123709622509769) (lf 138001058430984) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056411) (lf 7453223273088327909388) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1122313) (lf 3162407) (lf 7969759141945038684196) (lf 1122313)) (node (lf 12416589991) (lf 8043600154838469885976) (lf 12416589991) (lf 12416589991)) (node (lf 15369576645) (lf 8043681241621995257920) (lf 15369576645) (lf 15369576645)) (node (lf 15369789603) (lf 1130494776270176282) (lf 15369789603) (lf 15369789603))) (node (node (lf 1187977) (lf 3539285) (lf 999903583229689918) (lf 1187977)) (node (lf 11879702695) (lf 7379508371979579588652) (lf 11879702695) (lf 11879702695)) (node (lf 15906463885) (lf 8486511190180933402696) (lf 15906463885) (lf 15906463885)) (node (lf 131407411962027) (lf 1130525563669954602) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1261056275853246472) (lf 981868290979348504) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 9002857885867424759972) (lf 8855464070661142249516) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973385285) (lf 8634085152666482901082) (lf 5973385285) (lf 5973385285)) (node (lf 2023669) (lf 7453115184498247565320) (lf 2023669) (lf 2023669))) (node (node (lf 15101075609) (lf 131948912214027) (lf 15101075609) (lf 15101075609)) (node (lf 4362592311) (lf 8855464075059188760628) (lf 4362592311) (lf 4362592311)) (node (lf 6107586635) (lf 1103464381473275916) (lf 6107586635) (lf 6107586635)) (node (lf 17249018097) (lf 7674755338759085572108) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 286727) (lf 3449251) (lf 7969849205141493235732) (lf 286727)) (node (lf 8338730055520019054755) (lf 1035953265466703883) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 864796144030826654) (lf 8043681236124437119030) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6376087639) (lf 1103512759985618956) (lf 6376087639) (lf 6376087639))) (node (node (lf 1155085) (lf 3375413) (lf 909828290939273254) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 8265042148516679974936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120437257) (lf 9150548936441364922432) (lf 44535120437257) (lf 44535120437257)) (node (lf 13208400242012121219110) (lf 134702523777060) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1220629) (lf 3359079) (lf 8191327250706466537534) (lf 1220629)) (node (lf 11216124826914795126800) (lf 7379562415175108132908) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040730831) (lf 1117010363385823316) (lf 16040730831) (lf 16040730831)) (node (lf 7584211051) (lf 134703329247300) (lf 7584211051) (lf 7584211051))) (node (node (lf 10404368998033136959498) (lf 1008905279020367883) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105015642841239) (lf 8043645206227906461748) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967038103) (lf 8855491120846208843872) (lf 14967038103) (lf 14967038103)) (node (lf 991351) (lf 7969849198544423469064) (lf 991351) (lf 991351)))) (node (node (node (lf 1597587) (lf 3326221) (lf 972878684648833046) (lf 1597587)) (node (lf 12148121765) (lf 6715389545532692463640) (lf 12148121765) (lf 12148121765)) (node (lf 17248559289) (lf 8412679167994082541622) (lf 17248559289) (lf 17248559289)) (node (lf 1008928926440472734) (lf 1103496267847827476) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 253963) (lf 3408193) (lf 936849888971980842) (lf 253963)) (node (lf 1351106279510458380) (lf 8412679151501408124952) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027399365) (lf 8634112159970596012096) (lf 14027399365) (lf 14027399365)) (node (lf 1892581) (lf 1103478676869480486) (lf 1892581) (lf 1892581))) (node (node (lf 1237015) (lf 3482023) (lf 1237015) (lf 1237015)) (node (lf 12953460881) (lf 8633977040986658373676) (lf 12953460881) (lf 12953460881)) (node (lf 15101206735) (lf 1053968763756265556) (lf 15101206735) (lf 15101206735)) (node (lf 132507192058031) (lf 1130522266477199422) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 4228112411) (lf 1080963973643681803) (lf 4228112411) (lf 4228112411)) (node (lf 136902151184567) (lf 963869282075836468) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769429) (lf 1130484879457419272) (lf 66526963769429) (lf 66526963769429)) (node (lf 1117028512710705334) (lf 7453151215494289850380) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 11074084997) (lf 3293463) (lf 909828290133966874) (lf 11074084997)) (node (lf 10847144912192639614982) (lf 7896017195049270280216) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15235375299) (lf 8486529194683838267446) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214564909264) (lf 1103492969447112726) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 927837191354318986) (lf 3260747) (lf 1071957878195994672) (lf 927837191354318986)) (node (lf 1433647) (lf 8486529178191163850776) (lf 1433647) (lf 1433647)) (node (lf 14698537163) (lf 8412679177889687191624) (lf 14698537163) (lf 14698537163)) (node (lf 1117024664420122824) (lf 1103512761730449446) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 118209782210711) (lf 3416479) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282388643) (lf 9150548925446248644652) (lf 12282388643) (lf 12282388643)) (node (lf 6107619411) (lf 8486529212276024311894) (lf 6107619411) (lf 6107619411)) (node (lf 141303419363537) (lf 1103500669920936016) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1581215) (lf 963880277192015883) (lf 1581215) (lf 1581215)) (node (lf 172627486720042) (lf 8412697181293080428596) (lf 172627486720042) (lf 172627486720042)) (node (lf 136903762043033) (lf 1103492968507588616) (lf 136903762043033) (lf 136903762043033)) (node (lf 2105589) (lf 828755799320117260) (lf 2105589) (lf 2105589)))) (node (node (node (lf 9740205138888510980100) (lf 3309863) (lf 855785095276511268) (lf 9740205138888510980100)) (node (lf 1368201) (lf 8633895965198249279512) (lf 1368201) (lf 1368201)) (node (lf 13893181635) (lf 8633977051981774651456) (lf 13893181635) (lf 13893181635)) (node (lf 15772442819) (lf 134702523695130) (lf 15772442819) (lf 15772442819))) (node (node (lf 14027202705) (lf 3178841) (lf 972885284000301124) (lf 14027202705)) (node (lf 12819226795) (lf 8264952087519248678956) (lf 12819226795) (lf 12819226795)) (node (lf 15906414733) (lf 8486529204579442917448) (lf 15906414733) (lf 15906414733)) (node (lf 9224444023324234498218) (lf 1103486374122078256) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 10268893321) (lf 1053925885017407512) (lf 10268893321) (lf 10268893321)) (node (lf 9002857885867424645268) (lf 9150620983040286703660) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544182333624451366932) (lf 8634103167064992415834) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007219) (lf 828744803935240200) (lf 2007219) (lf 2007219))) (node (node (lf 2617548835) (lf 136348770959444) (lf 2617548835) (lf 2617548835)) (node (lf 35738356211743) (lf 9150620987438333214772) (lf 35738356211743) (lf 35738356211743)) (node (lf 52232909840411) (lf 1130493675819008012) (lf 52232909840411) (lf 52232909840411)) (node (lf 17248952513) (lf 828744804740546580) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 286739) (lf 3383707) (lf 8191264177221939052564) (lf 286739)) (node (lf 55528894275619) (lf 1117018059967332363) (lf 55528894275619) (lf 55528894275619)) (node (lf 175926223028272) (lf 8633977046484216512566) (lf 175926223028272) (lf 175926223028272)) (node (lf 6376054815) (lf 1103472078591655956) (lf 6376054815) (lf 6376054815))) (node (node (lf 1206988890263601156) (lf 3522869) (lf 1071957877524906022) (lf 1206988890263601156)) (node (lf 129204361715875) (lf 8855337958876459368472) (lf 129204361715875) (lf 129204361715875)) (node (lf 1477229061658451976) (lf 8634058116775067467840) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1958119) (lf 1103489671851704356) (lf 1958119) (lf 1958119))) (node (node (lf 46732801122309) (lf 3359083) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879702701) (lf 8265006130714777223212) (lf 11879702701) (lf 11879702701)) (node (lf 1827023) (lf 1053962166686400596) (lf 1827023) (lf 1827023)) (node (lf 7584211023) (lf 138002669437008) (lf 7584211023) (lf 7584211023))) (node (node (lf 981871590588432522) (lf 1053941275965161483) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 7010591510958326464662) (lf 8633941016587685855284) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 8855473108646722584676) (lf 1777753) (lf 1777753)) (node (lf 974951) (lf 7969903241739952013320) (lf 974951) (lf 974951)))) (node (node (node (lf 872488965) (lf 3260687) (lf 8191210135125922136086) (lf 872488965)) (node (lf 15369412773) (lf 7895981166252251250712) (lf 15369412773) (lf 15369412773)) (node (lf 5033730115) (lf 9150548930943806783542) (lf 5033730115) (lf 5033730115)) (node (lf 6510338129) (lf 1130534358286712852) (lf 6510338129) (lf 6510338129))) (node (node (lf 647215) (lf 3547567) (lf 7969849217236121141290) (lf 647215)) (node (lf 130304007577771) (lf 9150548914451132366872) (lf 130304007577771) (lf 130304007577771)) (node (lf 13490495625) (lf 9150639008433912496192) (lf 13490495625) (lf 13490495625)) (node (lf 16711999689) (lf 1103486373450989606) (lf 16711999689) (lf 16711999689))) (node (node (lf 47830836387863) (lf 3424627) (lf 47830836387863) (lf 47830836387863)) (node (lf 8855301943827497320592) (lf 981879282807242796) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16174948553) (lf 1117021358502264916) (lf 16174948553) (lf 16174948553)) (node (lf 1080995317913796782) (lf 1130514570298343492) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 6375858207) (lf 105558753935371) (lf 6375858207) (lf 6375858207)) (node (lf 12953526453) (lf 1035926877187506228) (lf 12953526453) (lf 12953526453)) (node (lf 66526426865689) (lf 1103472077786349576) (lf 66526426865689) (lf 66526426865689)) (node (lf 206716307161176) (lf 8781316788803793485836) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 13221601413) (lf 3244315) (lf 8191210137324945391642) (lf 13221601413)) (node (lf 12282355879) (lf 8486313005409049673752) (lf 12282355879) (lf 12282355879)) (node (lf 55531042021443) (lf 8634112154473037873206) (lf 55531042021443) (lf 55531042021443)) (node (lf 6778806339) (lf 1103500666028621846) (lf 6778806339) (lf 6778806339))) (node (node (lf 5435957261) (lf 3211601) (lf 7674755358550294872112) (lf 5435957261)) (node (lf 7449485359) (lf 8634112137980363456536) (lf 7449485359) (lf 7449485359)) (node (lf 15772377291) (lf 9150548940839411433544) (lf 15772377291) (lf 15772377291)) (node (lf 1630363545429098538) (lf 134702523826218) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 963870386419859607) (lf 3441023) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 29140480991253) (lf 8634058105779951190060) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698602707) (lf 8634112172065223917654) (lf 14698602707) (lf 14698602707)) (node (lf 16174948529) (lf 1103503968992739416) (lf 16174948529) (lf 16174948529))) (node (node (lf 15101075615) (lf 119856096297044) (lf 15101075615) (lf 15101075615)) (node (lf 1414164371210584090) (lf 9150566944242804670516) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 1008925627905540248) (lf 1103500665089097736) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2007229) (lf 7453277316283856453644) (lf 2007229) (lf 2007229)))) (node (node (node (lf 10268844169) (lf 3244331) (lf 7453340379872779288612) (lf 10268844169)) (node (lf 12416491657) (lf 864774696976515096) (lf 12416491657) (lf 12416491657)) (node (lf 15503909065) (lf 981890277923520576) (lf 15503909065) (lf 15503909065)) (node (lf 55531981545509) (lf 1103492969715548186) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 5570207763) (lf 3211615) (lf 999910180299456586) (lf 5570207763)) (node (lf 16040583343) (lf 9150395803058917769260) (lf 16040583343) (lf 16040583343)) (node (lf 129755929673868) (lf 8634112164368642523208) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175177963) (lf 1103492971191943216) (lf 16175177963) (lf 16175177963))) (node (node (lf 119309428007063) (lf 94563637493771) (lf 119309428007063) (lf 119309428007063)) (node (lf 65424633159703) (lf 7084369478396991160372) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104422856315822162) (lf 8855473103149164445786) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 2023603) (lf 7453178234893030866952) (lf 2023603) (lf 2023603))) (node (node (lf 3422871587) (lf 1008926172627337306) (lf 3422871587) (lf 3422871587)) (node (lf 4228309023) (lf 7379562420672666271798) (lf 4228309023) (lf 4228309023)) (node (lf 1126021967331868874) (lf 1103478675124649996) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3187075) (lf 7453223277486374420500) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 3260681) (lf 8191048005539336503318) (lf 1138821)) (node (lf 10773132750418740527108) (lf 1080990361923141643) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953575613) (lf 981884780365381686) (lf 12953575613) (lf 12953575613)) (node (lf 123710025162959) (lf 1103478675661520916) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 11610988677) (lf 3522871) (lf 7674755353052736733222) (lf 11610988677)) (node (lf 1053936882281627786) (lf 1008889885857841176) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13490495625) (lf 8486511185782886891584) (lf 13490495625) (lf 13490495625)) (node (lf 16040911075) (lf 1130517866685792292) (lf 16040911075) (lf 16040911075))) (node (node (lf 10268876947) (lf 3539307) (lf 10268876947) (lf 10268876947)) (node (lf 16174686383) (lf 8855301941074556616748) (lf 16174686383) (lf 16174686383)) (node (lf 62127843434569) (lf 1035951066443415636) (lf 62127843434569) (lf 62127843434569)) (node (lf 61030076833839) (lf 138003608961118) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10403094669) (lf 1116991671687872523) (lf 10403094669) (lf 10403094669)) (node (lf 9076653869361651826838) (lf 7896107282434980642868) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603545) (lf 9150666049822886068324) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986798647) (lf 5682263784414951669772) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1409392645) (lf 3195157) (lf 8191264178321450680342) (lf 1409392645)) (node (lf 125905692565637) (lf 8486276976612030644248) (lf 125905692565637) (lf 125905692565637)) (node (lf 1614019) (lf 8634058111277509328950) (lf 1614019) (lf 1614019)) (node (lf 15101321433) (lf 1130494776001740822) (lf 15101321433) (lf 15101321433))) (node (node (lf 1433745) (lf 3260741) (lf 7969903260431649685546) (lf 1433745)) (node (lf 103915728511117) (lf 8634058094784834912280) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564270217) (lf 1008916274136907848) (lf 14564270217) (lf 14564270217)) (node (lf 16175112393) (lf 1103492970520854566) (lf 16175112393) (lf 16175112393))) (node (node (lf 84023517438318590189256710) (lf 3408249) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557187619) (lf 1053936877918912556) (lf 3557187619) (lf 3557187619)) (node (lf 16174948497) (lf 8634058128869695373398) (lf 16174948497) (lf 16174948497)) (node (lf 1076488969238724782) (lf 1130525565414785092) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1826975) (lf 1035933474257109003) (lf 1826975) (lf 1826975)) (node (lf 16711622837) (lf 8043744285419708792884) (lf 16711622837) (lf 16711622837)) (node (lf 66526426767385) (lf 1130496974085505032) (lf 66526426767385) (lf 66526426767385)) (node (lf 17249018073) (lf 7674539165976971395084) (lf 17249018073) (lf 17249018073)))) (node (node (node (lf 7231862348606289805445) (lf 3178789) (lf 828753601907441700) (lf 7231862348606289805445)) (node (lf 11879637157) (lf 7084369463003828371480) (lf 11879637157) (lf 11879637157)) (node (lf 11953868501719538221060) (lf 9150639002936354357302) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7181459523) (lf 1130534358420930582) (lf 7181459523) (lf 7181459523))) (node (node (lf 9731940489) (lf 3277139) (lf 8781623053369664536624) (lf 9731940489)) (node (lf 4228243495) (lf 9150638986443679940632) (lf 4228243495) (lf 4228243495)) (node (lf 14027415749) (lf 8634058121173113978952) (lf 14027415749) (lf 14027415749)) (node (lf 131407546245347) (lf 1130514568553513002) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 48929945346069) (lf 774702701744422923) (lf 48929945346069) (lf 48929945346069)) (node (lf 169328347742228) (lf 8486511174787770613804) (lf 169328347742228) (lf 169328347742228)) (node (lf 14698569875) (lf 9150639020528540401750) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 1103512765488545886) (lf 811091) (lf 811091))) (node (node (lf 1581201) (lf 126450682986503) (lf 1581201) (lf 1581201)) (node (lf 12685058221) (lf 8855446060660679245876) (lf 12685058221) (lf 12685058221)) (node (lf 1117015867454455960) (lf 1103512759717183496) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 210014640652382) (lf 936849886958714892) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 106507) (lf 3391789) (lf 7674755351953225105444) (lf 106507)) (node (lf 1515697) (lf 8412580072309605793816) (lf 1515697) (lf 1515697)) (node (lf 15503909071) (lf 1053947873035190336) (lf 15503909071) (lf 15503909071)) (node (lf 195719848296484) (lf 1130525562596212762) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 12013707411) (lf 3342687) (lf 999917876880851032) (lf 12013707411)) (node (lf 62125695688749) (lf 7896026213243641315372) (lf 62125695688749) (lf 62125695688749)) (node (lf 6376005711) (lf 9150639012831959007304) (lf 6376005711) (lf 6376005711)) (node (lf 16175177957) (lf 1103500667773452336) (lf 16175177957) (lf 16175177957))) (node (node (lf 119307280490633) (lf 1053936880133685292) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107957927) (lf 8264961099116549947444) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748119) (lf 9150666044325327929434) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859795) (lf 7453250292487068925960) (lf 1859795) (lf 1859795))) (node (node (lf 11476967587) (lf 1117012562409111563) (lf 11476967587) (lf 11476967587)) (node (lf 4228309039) (lf 8265006136212335362102) (lf 4228309039) (lf 4228309039)) (node (lf 794715) (lf 1103486371706159116) (lf 794715) (lf 794715)) (node (lf 3252619) (lf 7453277320681902964756) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3326211) (lf 972878684514615316) (lf 155653)) (node (lf 15235080355) (lf 1080987065200279648) (lf 15235080355) (lf 15235080355)) (node (lf 105565935550638) (lf 9150449851752004452406) (lf 105565935550638) (lf 105565935550638)) (node (lf 6510338139) (lf 1130517865075179532) (lf 6510338139) (lf 6510338139))) (node (node (lf 1269899) (lf 3244337) (lf 7453277330577507614758) (lf 1269899)) (node (lf 3154485291) (lf 900803493995544600) (lf 3154485291) (lf 3154485291)) (node (lf 126458200178882) (lf 8486466149786613104704) (lf 126458200178882) (lf 126458200178882)) (node (lf 61029808365607) (lf 1130496975964553252) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 12013756563) (lf 3457381) (lf 7969903271426765963326) (lf 12013756563)) (node (lf 62126769446929) (lf 8633895976193365557292) (lf 62126769446929) (lf 62126769446929)) (node (lf 14027448523) (lf 1035945568885194836) (lf 14027448523) (lf 14027448523)) (node (lf 1941677) (lf 1130534360165761072) (lf 1941677) (lf 1941677))) (node (node (lf 1269787) (lf 98961684070411) (lf 1269787) (lf 1269787)) (node (lf 135802102669479) (lf 7379562419573154644020) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967038163) (lf 8634112177562782056544) (lf 14967038163) (lf 14967038163)) (node (lf 2007269) (lf 972878683709308936) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1335435) (lf 3244301) (lf 855785094336987158) (lf 1335435)) (node (lf 99517413499043) (lf 1117024657037197323) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953559225) (lf 1080963973643927606) (lf 12953559225) (lf 12953559225)) (node (lf 8265145767599913156766) (lf 1130507970007253012) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 139271) (lf 3522875) (lf 7969786166841337839658) (lf 139271)) (node (lf 24741897609229) (lf 1116976278525345816) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564270217) (lf 8634103152771341254720) (lf 14564270217) (lf 14564270217)) (node (lf 16175128805) (lf 1130534359360454692) (lf 16175128805) (lf 16175128805))) (node (node (lf 99516071190661) (lf 3408241) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751766673) (lf 8265042159511796252716) (lf 106114751766673) (lf 106114751766673)) (node (lf 101553901350691461298454544) (lf 1053967664244621396) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507192090855) (lf 1130514569895690302) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 103364428988556) (lf 1008906381418037302) (lf 103364428988556) (lf 103364428988556)) (node (lf 136901614297269) (lf 8633977045384704884788) (lf 136901614297269) (lf 136901614297269)) (node (lf 48934106505241) (lf 1103458883646619656) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577781975) (lf 828743704692031500) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4630814725) (lf 3211543) (lf 7453277323980437848090) (lf 4630814725)) (node (lf 56628540203047) (lf 7084360455804573614104) (lf 56628540203047) (lf 56628540203047)) (node (lf 1728707) (lf 8634085132875273601078) (lf 1728707) (lf 1728707)) (node (lf 15101272273) (lf 138001058545686) (lf 15101272273) (lf 15101272273))) (node (node (lf 1433759) (lf 3162443) (lf 909828291610361904) (lf 1433759)) (node (lf 8707709976289488486540) (lf 8634085116382599184408) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12175328519692063694858) (lf 1117002666804412488) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2040049) (lf 1130522264866586662) (lf 2040049) (lf 2040049))) (node (node (lf 118208171548823) (lf 3539321) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282405043) (lf 8486466138791496826924) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 8634085150467459645526) (lf 5839167571) (lf 5839167571)) (node (lf 202317723467824) (lf 1130522267282505802) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14966579351) (lf 1116998268757737483) (lf 14966579351) (lf 14966579351)) (node (lf 4228276267) (lf 8855401024664405458996) (lf 4228276267) (lf 4228276267)) (node (lf 136904298930391) (lf 1103486371437723656) (lf 136904298930391) (lf 136904298930391)) (node (lf 2105595) (lf 7969732107153134878732) (lf 2105595) (lf 2105595)))) (node (node (node (lf 40133852274697) (lf 3211559) (lf 828759099465662500) (lf 40133852274697)) (node (lf 1450151) (lf 8264961083723387158552) (lf 1450151) (lf 1450151)) (node (lf 13490495621) (lf 8265042170506912530496) (lf 13490495621) (lf 13490495621)) (node (lf 15772475619) (lf 1130496975293464602) (lf 15772475619) (lf 15772475619))) (node (node (lf 14026940553) (lf 3359063) (lf 1071961177267748926) (lf 14026940553)) (node (lf 12819243183) (lf 810742496564248620) (lf 12819243183) (lf 12819243183)) (node (lf 15906513093) (lf 8634085142770878251080) (lf 15906513093) (lf 15906513093)) (node (lf 131407411765419) (lf 1130534359763107882) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10268893333) (lf 1026904284635267083) (lf 10268893333) (lf 10268893333)) (node (lf 9002857885867424759956) (lf 9150611975841031946284) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973385237) (lf 8855446081551400173658) (lf 5973385237) (lf 5973385237)) (node (lf 2056437) (lf 828743704423596040) (lf 2056437) (lf 2056437))) (node (node (lf 15101075601) (lf 131950724382804) (lf 15101075601) (lf 15101075601)) (node (lf 4362592287) (lf 9150611980239078457396) (lf 4362592287) (lf 4362592287)) (node (lf 6107586587) (lf 1130485979237498892) (lf 6107586587) (lf 6107586587)) (node (lf 17249018081) (lf 7969903243938975268876) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 548871) (lf 3482023) (lf 7453367392674450538516) (lf 548871)) (node (lf 1351717) (lf 1080989262411497483) (lf 1351717) (lf 1351717)) (node (lf 105015575691422) (lf 8265042165009354391606) (lf 105015575691422) (lf 105015575691422)) (node (lf 6376087631) (lf 1130534357749841932) (lf 6376087631) (lf 6376087631))) (node (node (lf 9887652990688889487364) (lf 3391797) (lf 936849888703545382) (lf 9887652990688889487364)) (node (lf 96218878664867) (lf 8412616101106624823320) (lf 96218878664867) (lf 96218878664867)) (node (lf 48933166948361) (lf 8265123235300205346880) (lf 48933166948361) (lf 48933166948361)) (node (lf 1612353544697692198) (lf 138001058660388) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 29138736029715) (lf 3408231) (lf 8781623061066245931070) (lf 29138736029715)) (node (lf 91882494649641645491191824) (lf 864785692092792876) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1695947) (lf 1008926169741606996) (lf 1695947) (lf 1695947)) (node (lf 62129856929871) (lf 134703731900490) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14698143899) (lf 1026919677798285323) (lf 14698143899) (lf 14698143899)) (node (lf 100617327796375) (lf 8265006135112823734324) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068439) (lf 9150639026026098540640) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147495) (lf 8781505937789120135176) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1597603) (lf 3162383) (lf 999900282413105174) (lf 1597603)) (node (lf 11611185285) (lf 7084324427007554584600) (lf 11611185285) (lf 11611185285)) (node (lf 17248559281) (lf 8486466144289054965814) (lf 17248559281) (lf 17248559281)) (node (lf 1004422578034032798) (lf 1130517865612050452) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 253959) (lf 3440961) (lf 972878685991010346) (lf 253959)) (node (lf 1351104630041640972) (lf 8486466127796380549144) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912455598217) (lf 8855473088855513284672) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712081639) (lf 1130500274633703462) (lf 16712081639) (lf 16712081639))) (node (node (lf 30238247673875) (lf 3539313) (lf 30238247673875) (lf 30238247673875)) (node (lf 16174817457) (lf 8855337969871575646252) (lf 16174817457) (lf 16174817457)) (node (lf 16174948559) (lf 1080990361923141716) (lf 16174948559) (lf 16174948559)) (node (lf 131407411994831) (lf 1130525565012131902) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 6375596059) (lf 1116992772475125814) (lf 6375596059) (lf 6375596059)) (node (lf 12416639129) (lf 981883680853753908) (lf 12416639129) (lf 12416639129)) (node (lf 53332287332377) (lf 1103464381204840456) (lf 53332287332377) (lf 53332287332377)) (node (lf 2039929) (lf 7674512144379207122956) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13221568645) (lf 3490073) (lf 936849887898239002) (lf 13221568645)) (node (lf 10847144912193109417990) (lf 8043591147639215128600) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1613893) (lf 8634103147273783115830) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 1130514567211335702) (lf 1859683) (lf 1859683))) (node (node (lf 1187857) (lf 3293515) (lf 7453340386469849055280) (lf 1187857)) (node (lf 3288719403) (lf 8634103130781108699160) (lf 3288719403) (lf 3288719403)) (node (lf 15772278987) (lf 8486466154184659615816) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 1130534359494672422) (lf 1925227) (lf 1925227))) (node (node (lf 819742003801809042) (lf 3359103) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12282388627) (lf 8265123224305089069100) (lf 12282388627) (lf 12282388627)) (node (lf 5839151171) (lf 8634103164865969160278) (lf 5839151171) (lf 5839151171)) (node (lf 132507191877809) (lf 1130525566220091472) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1843359) (lf 1026930675532202056) (lf 1843359) (lf 1843359)) (node (lf 172627486720026) (lf 8486484157588052852788) (lf 172627486720026) (lf 172627486720026)) (node (lf 136904298930377) (lf 1130514566271811592) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105581) (lf 7453250294686092181516) (lf 2105581) (lf 2105581)))) (node (node (node (lf 9740205143286557491204) (lf 3326247) (lf 909828290805055524) (lf 9740205143286557491204)) (node (lf 12416589989) (lf 8855256894083166552088) (lf 12416589989) (lf 12416589989)) (node (lf 14430052547) (lf 8855337980866691924032) (lf 14430052547) (lf 14430052547)) (node (lf 15772442787) (lf 138001058578458) (lf 15772442787) (lf 15772442787))) (node (node (lf 1204243) (lf 3211609) (lf 999906881764573252) (lf 1204243)) (node (lf 16040452267) (lf 8486313016404165951532) (lf 16040452267) (lf 16040452267)) (node (lf 129756332376260) (lf 8634103157169387765832) (lf 129756332376260) (lf 129756332376260)) (node (lf 9224444023324234301610) (lf 1130507971886301232) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12416393367) (lf 1080947480969019403) (lf 12416393367) (lf 12416393367)) (node (lf 1499191) (lf 8855491092258906521644) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 8855464095949909688410) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 7010438362724686807048) (lf 2056439) (lf 2056439))) (node (node (lf 2885984291) (lf 1008923973604081750) (lf 2885984291) (lf 2885984291)) (node (lf 4362592311) (lf 8855491096656953032756) (lf 4362592311) (lf 4362592311)) (node (lf 122610245066907) (lf 1103473177566429196) (lf 122610245066907) (lf 122610245066907)) (node (lf 17248821441) (lf 7010438369321756573716) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 548883) (lf 3178761) (lf 8781559987581718446100) (lf 548883)) (node (lf 29140078338053) (lf 1117018061242564708) (lf 29140078338053) (lf 29140078338053)) (node (lf 21475369022) (lf 8855337975369133785142) (lf 21475369022) (lf 21475369022)) (node (lf 105784551419033653416149022) (lf 1103473178103300116) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 11611021453) (lf 3359031) (lf 7453340380972290916390) (lf 11611021453)) (node (lf 783720904639398026) (lf 9150485864056349065240) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027399365) (lf 8855419045659984740416) (lf 14027399365) (lf 14027399365)) (node (lf 16040911015) (lf 1103492970386636836) (lf 16040911015) (lf 16040911015))) (node (node (lf 10182836929063844724740) (lf 3391851) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 106114751783085) (lf 8412580083304722071596) (lf 106114751783085) (lf 106114751783085)) (node (lf 1958095) (lf 1080983764853276756) (lf 1958095) (lf 1958095)) (node (lf 7584210991) (lf 134704671424600) (lf 7584210991) (lf 7584210991))) (node (node (lf 1269909) (lf 1053941278180196404) (lf 1269909) (lf 1269909)) (node (lf 9076653869361651925158) (lf 8855301945472603127860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 9150621013826612281444) (lf 53332287348821) (lf 53332287348821)) (node (lf 974935) (lf 8191264170624869285896) (lf 974935) (lf 974935)))) (node (node (node (lf 1409359877) (lf 3293455) (lf 7453367393773962166294) (lf 1409359877)) (node (lf 15369281669) (lf 8043555118842196099096) (lf 15369281669) (lf 15369281669)) (node (lf 5570601027) (lf 8265123229802647207990) (lf 5570601027) (lf 5570601027)) (node (lf 53332690018385) (lf 1130488178931875862) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 81605370723245044590002182) (lf 3178821) (lf 8781505956480817807402) (lf 81605370723245044590002182)) (node (lf 95119232770189) (lf 8265123213309972791320) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564335817) (lf 9150666030031676768320) (lf 14564335817) (lf 14564335817)) (node (lf 2040039) (lf 1130507971215212582) (lf 2040039) (lf 2040039))) (node (node (lf 47832447000599) (lf 3539315) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466419) (lf 1008900880974118956) (lf 1466419) (lf 1466419)) (node (lf 14027399313) (lf 1117024657037197396) (lf 14027399313) (lf 14027399313)) (node (lf 8855513644349823500462) (lf 1103496271069052996) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1302683) (lf 105562445086784) (lf 1302683) (lf 1302683)) (node (lf 106115288703129) (lf 1053941275965423668) (lf 106115288703129) (lf 106115288703129)) (node (lf 66526963769417) (lf 1103473177297993736) (lf 66526963769417) (lf 66526963769417)) (node (lf 25233924184) (lf 7453160222693544607756) (lf 25233924184) (lf 25233924184)))) (node (node (node (lf 11074183301) (lf 3277083) (lf 7674755346455666966554) (lf 11074183301)) (node (lf 15503581351) (lf 8633886957998994522136) (lf 15503581351) (lf 15503581351)) (node (lf 55531042054213) (lf 8855473083357955145782) (lf 55531042054213) (lf 55531042054213)) (node (lf 6778806307) (lf 1130522263792844822) (lf 6778806307) (lf 6778806307))) (node (node (lf 3288473609) (lf 3244369) (lf 8191264192615101841456) (lf 3288473609)) (node (lf 3154468903) (lf 8855473066865280729112) (lf 3154468903) (lf 3154468903)) (node (lf 129207314800843) (lf 8265123239698251857992) (lf 129207314800843) (lf 129207314800843)) (node (lf 1630363545428901930) (lf 138001058709546) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 963870386419851410) (lf 3473791) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 169328347856932) (lf 8855419034664868462636) (lf 169328347856932) (lf 169328347856932)) (node (lf 14430134467) (lf 8855473100950141190230) (lf 14430134467) (lf 14430134467)) (node (lf 9445818464107209818288) (lf 1130525566756962392) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1253521) (lf 123154631229524) (lf 1253521) (lf 1253521)) (node (lf 12953559221) (lf 8412724202890844700724) (lf 12953559221) (lf 12953559221)) (node (lf 1117015867454570648) (lf 1130522262853320712) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1941693) (lf 7969786150348663422988) (lf 1941693) (lf 1941693)))) (node (node (node (lf 13490135177) (lf 3260715) (lf 7969849213937586257956) (lf 13490135177)) (node (lf 1515685) (lf 7896071238244798824472) (lf 1515685) (lf 1515685)) (node (lf 14430101699) (lf 1008911876090396736) (lf 14430101699) (lf 14430101699)) (node (lf 195719848542276) (lf 1130514567479771162) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1812127763) (lf 3277151) (lf 972891881070067792) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 7084369473998944649260) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 129756332327052) (lf 8855473093253559795784) (lf 129756332327052) (lf 129756332327052)) (node (lf 15906726117) (lf 1130514568956166192) (lf 15906726117) (lf 15906726117))) (node (node (lf 10268876937) (lf 981879282806915079) (lf 10268876937) (lf 10268876937)) (node (lf 11437512784544503578662) (lf 7379517383576880857140) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12618104419557713788950) (lf 9150621008329054142554) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056419) (lf 7453223270889304653832) (lf 2056419) (lf 2056419))) (node (node (lf 6644097059) (lf 1035947767908483083) (lf 6644097059) (lf 6644097059)) (node (lf 516151) (lf 864791189650931766) (lf 516151) (lf 516151)) (node (lf 1126021967331868826) (lf 1130500272888872972) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3195139) (lf 828753600833699860) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3293449) (lf 828753600967917590) (lf 1204357)) (node (lf 10773348923200854310916) (lf 1117019159478976523) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691389105) (lf 1008906378532257846) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025162911) (lf 1130500273425743892) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1155205) (lf 3359035) (lf 7969903258232626429990) (lf 1155205)) (node (lf 1053937981793255562) (lf 1026904284635758616) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14564335817) (lf 8634085138372831739968) (lf 14564335817) (lf 14564335817)) (node (lf 15504007335) (lf 1103500666968145956) (lf 15504007335) (lf 15504007335))) (node (node (lf 99516071190675) (lf 3244399) (lf 99516071190675) (lf 99516071190675)) (node (lf 132504104607919) (lf 9150449846254446313516) (lf 132504104607919) (lf 132504104607919)) (node (lf 62128917192777) (lf 1053965465221333076) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449960527) (lf 134706147819630) (lf 7449960527) (lf 7449960527))) (node (node (lf 12684845197) (lf 1116991672963498036) (lf 12684845197) (lf 12684845197)) (node (lf 9076653868811560468630) (lf 8043681235024925491252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348809) (lf 8855491124144743727206) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986667575) (lf 6051198665889813790732) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 2483134469) (lf 3227925) (lf 7453223280784909303834) (lf 2483134469)) (node (lf 125906229436549) (lf 8633850929201975492632) (lf 125906229436549) (lf 125906229436549)) (node (lf 13624713411) (lf 8855419040162426601526) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490641) (lf 1130496975025029142) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1695889) (lf 3342661) (lf 8191264189316566958122) (lf 1695889)) (node (lf 130303739076749) (lf 8855419023669752184856) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 1026930672914825288) (lf 1663051) (lf 1663051)) (node (lf 1974501) (lf 1130514568285077542) (lf 1974501) (lf 1974501))) (node (node (lf 84023517546404981246148614) (lf 3424633) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 450611) (lf 1080958476085788716) (lf 450611) (lf 450611)) (node (lf 132506252353737) (lf 8855419057754612645974) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 1103512763743715396) (lf 1974385) (lf 1974385))) (node (node (lf 10671579287) (lf 1053947873035026439) (lf 10671579287) (lf 10671579287)) (node (lf 12953526425) (lf 8265105214304626065460) (lf 12953526425) (lf 12953526425)) (node (lf 103972048137830297584173128) (lf 1103478674856214536) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16711884985) (lf 7969687071156861091852) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 73735) (lf 3195173) (lf 7453232293481722200100) (lf 73735)) (node (lf 12416508069) (lf 7379517368183718068248) (lf 12416508069) (lf 12416508069)) (node (lf 11953940565910645915652) (lf 9150666024534118629430) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15504023779) (lf 1103472078994309146) (lf 15504023779) (lf 15504023779))) (node (node (lf 1187981) (lf 3391829) (lf 909831590682116158) (lf 1187981)) (node (lf 7449468967) (lf 9150666008041444212760) (lf 7449468967) (lf 7449468967)) (node (lf 15906513099) (lf 8855419050058031251528) (lf 15906513099) (lf 15906513099)) (node (lf 131407546245291) (lf 1130517867088445482) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 48929945346057) (lf 864774695634010123) (lf 48929945346057) (lf 48929945346057)) (node (lf 101716973740181) (lf 8634085127377715462188) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973385299) (lf 9150666042126304673878) (lf 5973385299) (lf 5973385299)) (node (lf 811059) (lf 1130534363252768862) (lf 811059) (lf 811059))) (node (node (lf 1843345) (lf 126450682986507) (lf 1843345) (lf 1843345)) (node (lf 1548469) (lf 9150593965840568942644) (lf 1548469) (lf 1548469)) (node (lf 1794139) (lf 1130534357481406472) (lf 1794139) (lf 1794139)) (node (lf 210014640652350) (lf 972878683977744396) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 221195) (lf 3457325) (lf 7969903257133114802212) (lf 221195)) (node (lf 1450121) (lf 8486367048604578218008) (lf 1450121) (lf 1450121)) (node (lf 117661570236610) (lf 1080969471202066496) (lf 117661570236610) (lf 117661570236610)) (node (lf 15369789637) (lf 1130534358689366042) (lf 15369789637) (lf 15369789637))) (node (node (lf 14161191059) (lf 3514795) (lf 1071975470918910040) (lf 14161191059)) (node (lf 62126769446959) (lf 8043600165833586163756) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449747535) (lf 9150666034429723279432) (lf 7449747535) (lf 7449747535)) (node (lf 1974509) (lf 1130522265537675312) (lf 1974509) (lf 1974509))) (node (node (lf 12416393353) (lf 1116987273641295883) (lf 12416393353) (lf 12416393353)) (node (lf 101717107957911) (lf 8412535051706494795828) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967054551) (lf 8486529217773582450784) (lf 14967054551) (lf 14967054551)) (node (lf 1859763) (lf 7453277314084833198088) (lf 1859763) (lf 1859763))) (node (node (lf 12013838499) (lf 1117012563684425818) (lf 12013838499) (lf 12013838499)) (node (lf 4228309023) (lf 8412580088802280210486) (lf 4228309023) (lf 4228309023)) (node (lf 745557) (lf 1130507969470382092) (lf 745557) (lf 745557)) (node (lf 3260675) (lf 7969786154746709934100) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 1071957876316946452) (lf 286725)) (node (lf 12013887651) (lf 1117015860944044039) (lf 12013887651) (lf 12013887651)) (node (lf 105565935550622) (lf 900819986669961270) (lf 105565935550622) (lf 105565935550622)) (node (lf 6510338135) (lf 1103500665357533196) (lf 6510338135) (lf 6510338135))) (node (node (lf 1400971) (lf 3260721) (lf 855785095410728998) (lf 1400971)) (node (lf 7181017131) (lf 7896107267041817853976) (lf 7181017131) (lf 7181017131)) (node (lf 1646665) (lf 8634040102376557953088) (lf 1646665) (lf 1646665)) (node (lf 65428391780391) (lf 1103478676735262756) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 14161240211) (lf 3506533) (lf 8191264200311683235902) (lf 14161240211)) (node (lf 11215908654132681342992) (lf 8855256905078282829868) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1712335) (lf 1053959967663112276) (lf 1712335) (lf 1712335)) (node (lf 1957999) (lf 134702926594110) (lf 1957999) (lf 1957999))) (node (node (lf 6107160603) (lf 963869282075574283) (lf 6107160603) (lf 6107160603)) (node (lf 135802102669463) (lf 864790090139303988) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430134423) (lf 8855473106447699329120) (lf 14430134423) (lf 14430134423)) (node (lf 2007221) (lf 999900281473581064) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1597579) (lf 3260685) (lf 909828289865531414) (lf 1597579)) (node (lf 125905692565667) (lf 1117024658312331376) (lf 125905692565667) (lf 125905692565667)) (node (lf 12953559217) (lf 1116992771199762486) (lf 12953559217) (lf 12953559217)) (node (lf 1008928926708973726) (lf 1103492969312894996) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 253969) (lf 3350935) (lf 855785095679164458) (lf 253969)) (node (lf 26941055082509) (lf 8043744270026546003992) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646729) (lf 8855464081656258527296) (lf 1646729) (lf 1646729)) (node (lf 16711999717) (lf 1103475378334548006) (lf 16711999717) (lf 16711999717))) (node (node (lf 12147925125) (lf 3441009) (lf 12147925125) (lf 12147925125)) (node (lf 132504104607917) (lf 8412616112101741101100) (lf 132504104607917) (lf 132504104607917)) (node (lf 12396716473473078722576) (lf 1080989262411497556) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507192090831) (lf 1130517868430622782) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1302559) (lf 1053942375476805643) (lf 1302559) (lf 1302559)) (node (lf 12953526455) (lf 8855337974269622157364) (lf 12953526455) (lf 12953526455)) (node (lf 66526426882073) (lf 1130480481410842632) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577781943) (lf 7010429357724455305228) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 9463472261) (lf 3227927) (lf 855785094605422618) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 7379508360984463310872) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1859779) (lf 8855446061760190873654) (lf 1859779) (lf 1859779)) (node (lf 17248821465) (lf 1130507970141470742) (lf 17248821465) (lf 17248821465))) (node (node (lf 1695903) (lf 3195211) (lf 936849889374634032) (lf 1695903)) (node (lf 8707709974640019669132) (lf 8855446045267516456984) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 99740291233317385788735498) (lf 8043744296414825070664) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974473) (lf 1103503965637296166) (lf 1974473) (lf 1974473))) (node (node (lf 118209782161559) (lf 3187075) (lf 118209782161559) (lf 118209782161559)) (node (lf 12148170915) (lf 8634040091381441675308) (lf 12148170915) (lf 12148170915)) (node (lf 6107603027) (lf 8855446079352376918102) (lf 6107603027) (lf 6107603027)) (node (lf 16175194321) (lf 1130525565817438282) (lf 16175194321) (lf 16175194321))) (node (node (lf 14966841503) (lf 1116998270033264704) (lf 14966841503) (lf 14966841503)) (node (lf 4228210715) (lf 9150548929844295155764) (lf 4228210715) (lf 4228210715)) (node (lf 123709622509721) (lf 1130507969201946632) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056429) (lf 828753600296828940) (lf 2056429) (lf 2056429)))) (node (node (node (lf 9739988966106397196292) (lf 3227943) (lf 7453277329477995986980) (lf 9739988966106397196292)) (node (lf 12416508041) (lf 8412535036313332006936) (lf 12416508041) (lf 12416508041)) (node (lf 15369543813) (lf 8412616123096857378880) (lf 15369543813) (lf 15369543813)) (node (lf 15504007363) (lf 1103478676064174106) (lf 15504007363) (lf 15504007363))) (node (node (lf 1450129) (lf 3424599) (lf 909834889216999492) (lf 1450129)) (node (lf 16040468655) (lf 7896017206044386557996) (lf 16040468655) (lf 16040468655)) (node (lf 14027366541) (lf 8855446071655795523656) (lf 14027366541) (lf 14027366541)) (node (lf 129207851638955) (lf 134702523875376) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 84122774184073) (lf 1026904287253135384) (lf 84122774184073) (lf 84122774184073)) (node (lf 9002839869819446395028) (lf 8634112148975479734316) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972254741) (lf 9150593986731289870426) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007267) (lf 7010429355525432049672) (lf 2007267) (lf 2007267))) (node (node (lf 1008911880251703440) (lf 136347495596039) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 532543) (lf 8634112153373526245428) (lf 532543) (lf 532543)) (node (lf 6107521051) (lf 1130488178260787212) (lf 6107521051) (lf 6107521051)) (node (lf 17249018049) (lf 8191264172823892541452) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 7674755343157132083220) (lf 155659)) (node (lf 29140078338083) (lf 1080989264223535204) (lf 29140078338083) (lf 29140078338083)) (node (lf 1581121) (lf 8412616117599299239990) (lf 1581121) (lf 1581121)) (node (lf 6376087583) (lf 1103464382010146836) (lf 6376087583) (lf 6376087583))) (node (node (lf 1206973497100812292) (lf 3424565) (lf 972878685722574886) (lf 1206973497100812292)) (node (lf 129204361732267) (lf 8486403077401597247512) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933703852041) (lf 8412697187890150195264) (lf 48933703852041) (lf 48933703852041)) (node (lf 1612353545167495206) (lf 1103486373316771876) (lf 1612353545167495206) (lf 1612353545167495206))) (node (node (lf 29138736029701) (lf 3424615) (lf 8191327257303536304202) (lf 29138736029701)) (node (lf 11216124835161333678096) (lf 7896071249239915102252) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14966972619) (lf 1026940568519524436) (lf 14966972619) (lf 14966972619)) (node (lf 7584211047) (lf 138002266783818) (lf 7584211047) (lf 7584211047))) (node (node (lf 14698111123) (lf 1035926877187244043) (lf 14698111123) (lf 14698111123)) (node (lf 105015642742935) (lf 8412580087702768582708) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577650839) (lf 9150666047623862812768) (lf 16577650839) (lf 16577650839)) (node (lf 8121147479) (lf 7453367386077380771848) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 873787397950750852) (lf 3211535) (lf 7453340372176197894166) (lf 873787397950750852)) (node (lf 15369347237) (lf 7379472332187444281368) (lf 15369347237) (lf 15369347237)) (node (lf 9445602264933595545776) (lf 8634040096878999814198) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1843297) (lf 1130525562193559572) (lf 1843297) (lf 1843297))) (node (node (lf 385055) (lf 3473729) (lf 1071957877793341482) (lf 385055)) (node (lf 97318390292645) (lf 8634040080386325397528) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564270277) (lf 9150620994035402981440) (lf 14564270277) (lf 14564270277)) (node (lf 16175128777) (lf 134702523793446) (lf 16175128777) (lf 16175128777))) (node (node (lf 47830433718291) (lf 3359091) (lf 47830433718291) (lf 47830433718291)) (node (lf 16174686353) (lf 9150485875051465343020) (lf 16174686353) (lf 16174686353)) (node (lf 123709085573321) (lf 1117019159478976596) (lf 123709085573321) (lf 123709085573321)) (node (lf 131407411994799) (lf 1103512763341062206) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 4228112407) (lf 900825483422728199) (lf 4228112407) (lf 4228112407)) (node (lf 16711622839) (lf 1008905279020630068) (lf 16711622839) (lf 16711622839)) (node (lf 66526426865737) (lf 1130485978969063432) (lf 66526426865737) (lf 66526426865737)) (node (lf 206716307161176) (lf 7969660049559096819724) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 10000375941) (lf 3162395) (lf 972878684917268506) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 8264952076524132401176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734143692867) (lf 8855464076158700388406) (lf 46734143692867) (lf 46734143692867)) (node (lf 6913040483) (lf 1103496267982045206) (lf 6913040483) (lf 6913040483))) (node (node (lf 1140957193) (lf 3342667) (lf 7969849220534656024624) (lf 1140957193)) (node (lf 3288719399) (lf 8855464059666025971736) (lf 3288719399) (lf 3288719399)) (node (lf 14698504387) (lf 8634040106774604464200) (lf 14698504387) (lf 14698504387)) (node (lf 61030076604459) (lf 1103478677137915946) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 963857191877664914) (lf 3383707) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 819754100241744018) (lf 8412697176895033917484) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 5839151123) (lf 8855464093750886432854) (lf 5839151123) (lf 5839151123)) (node (lf 16175177937) (lf 1103512764549021776) (lf 16175177937) (lf 16175177937))) (node (node (lf 12953313433) (lf 1053952273296474184) (lf 12953313433) (lf 12953313433)) (node (lf 172627486654490) (lf 8634058110177997701172) (lf 172627486654490) (lf 172627486654490)) (node (lf 136904298930329) (lf 1103496267042521096) (lf 136904298930329) (lf 136904298930329)) (node (lf 2105533) (lf 7969759128750899150860) (lf 2105533) (lf 2105533)))) (node (node (node (lf 9740205143287027277830) (lf 3162411) (lf 936849888569327652) (lf 9740205143287027277830)) (node (lf 11879620745) (lf 9150404799263056248856) (lf 11879620745) (lf 11879620745)) (node (lf 15503794371) (lf 9150485886046581620800) (lf 15503794371) (lf 15503794371)) (node (lf 8634112179769926238370) (lf 1130507970409906202) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1543675923) (lf 3277145) (lf 936859785516154954) (lf 1543675923)) (node (lf 12819226791) (lf 8633886968994110799916) (lf 12819226791) (lf 12819226791)) (node (lf 114362766885004) (lf 8855464086054305038408) (lf 114362766885004) (lf 114362766885004)) (node (lf 9224435015574619766954) (lf 1103489672657010736) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 14563877015) (lf 1080947482781679640) (lf 14563877015) (lf 14563877015)) (node (lf 30239992635415) (lf 9150638997438796218412) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232775720983) (lf 9150612001129799385178) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023651) (lf 7453160220494521352200) (lf 2023651) (lf 2023651))) (node (node (lf 3422855203) (lf 1026938372113596502) (lf 3422855203) (lf 3422855203)) (node (lf 4362592287) (lf 9150639001836842729524) (lf 4362592287) (lf 4362592287)) (node (lf 122610245001371) (lf 1130494775330652172) (lf 122610245001371) (lf 122610245001371)) (node (lf 1157561459784024256) (lf 7453160227091591118868) (lf 1157561459784024256) (lf 1157561459784024256))))) (node (node (node (node (lf 548899) (lf 3211529) (lf 7010456384819777716246) (lf 548899)) (node (lf 55528894341157) (lf 1053968763756265479) (lf 55528894341157) (lf 55528894341157)) (node (lf 175926223028272) (lf 9150485880549023481910) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025195735) (lf 1130494775867523092) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1187981) (lf 3408183) (lf 7969849215037097885734) (lf 1187981)) (node (lf 8633859947400709554314) (lf 963853888913047576) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14564270277) (lf 9150566950839874437184) (lf 14564270277) (lf 14564270277)) (node (lf 2023655) (lf 1130514568150859812) (lf 2023655) (lf 2023655))) (node (node (lf 10182981044251920580612) (lf 3441003) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 132503030849709) (lf 8486367059599694495788) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040845519) (lf 1117012562409111636) (lf 16040845519) (lf 16040845519)) (node (lf 7449960551) (lf 138003206307928) (lf 7449960551) (lf 7449960551))) (node (node (lf 1269901) (lf 1080962874132037639) (lf 1269901) (lf 1269901)) (node (lf 9076653869361651925142) (lf 9150449850652492824628) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603593) (lf 8855491123045232099428) (lf 48934106603593) (lf 48934106603593)) (node (lf 974903) (lf 8781559980984648679432) (lf 974903) (lf 974903)))) (node (node (node (lf 2483101701) (lf 3326223) (lf 7674755344256643710998) (lf 2483101701)) (node (lf 99517413499013) (lf 8264916047727113371672) (lf 99517413499013) (lf 99517413499013)) (node (lf 5570650179) (lf 8412697182392592056374) (lf 5570650179) (lf 5570650179)) (node (lf 6510288977) (lf 1103472078725873686) (lf 6510288977) (lf 6510288977))) (node (node (lf 1187979) (lf 3195205) (lf 7453367404769078444074) (lf 1187979)) (node (lf 103915460059277) (lf 8412697165899917639704) (lf 103915460059277) (lf 103915460059277)) (node (lf 119311039013001) (lf 963880277192114248) (lf 119311039013001) (lf 119311039013001)) (node (lf 1892553) (lf 1103489671985922086) (lf 1892553) (lf 1892553))) (node (node (lf 30238650327059) (lf 3252619) (lf 30238650327059) (lf 30238650327059)) (node (lf 3691421747) (lf 1026915279752036396) (lf 3691421747) (lf 3691421747)) (node (lf 16175079633) (lf 8412697199984778100822) (lf 16175079633) (lf 16175079633)) (node (lf 1080995317913600174) (lf 1103500669115629636) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1302679) (lf 981890277923356679) (lf 1302679) (lf 1302679)) (node (lf 136902151184565) (lf 1080962874132299828) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332287234073) (lf 1130494775062216712) (lf 53332287234073) (lf 53332287234073)) (node (lf 16712130777) (lf 6272586616372495335436) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 13221666949) (lf 3293467) (lf 7969903251635556663322) (lf 13221666949)) (node (lf 15503646887) (lf 8855247886883911794712) (lf 15503646887) (lf 15503646887)) (node (lf 55530236715013) (lf 9150620988537844842550) (lf 55530236715013) (lf 55530236715013)) (node (lf 7181492323) (lf 1130525562327777302) (lf 7181492323) (lf 7181492323))) (node (node (lf 5435957257) (lf 3342673) (lf 8781560002974881234992) (lf 5435957257)) (node (lf 4228243499) (lf 9150620972045170425880) (lf 4228243499) (lf 4228243499)) (node (lf 129207314768067) (lf 8412697192288196706376) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630361895557480490) (lf 1130507971483648042) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1253401) (lf 3506559) (lf 1253401) (lf 1253401)) (node (lf 169328347856916) (lf 9150566939844758159404) (lf 169328347856916) (lf 169328347856916)) (node (lf 14430134419) (lf 9150621006130030886998) (lf 14430134419) (lf 14430134419)) (node (lf 974947) (lf 1103512765085892696) (lf 974947) (lf 974947))) (node (node (lf 1581209) (lf 125351037141003) (lf 1581209) (lf 1581209)) (node (lf 12953559213) (lf 8486511179185817124916) (lf 12953559213) (lf 12953559213)) (node (lf 1117012018962432152) (lf 1103503963624030216) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1153058959936815292) (lf 855785093665898508) (lf 1153058959936815292) (lf 1153058959936815292)))) (node (node (node (lf 900803498022609028) (lf 3309867) (lf 8781505953182282924068) (lf 900803498022609028)) (node (lf 1351817) (lf 8043645190834743672856) (lf 1351817) (lf 1351817)) (node (lf 15503843523) (lf 1026926274868314176) (lf 15503843523) (lf 15503843523)) (node (lf 195719848542244) (lf 1130517866014703642) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 10134659219) (lf 3293535) (lf 999913478834339920) (lf 10134659219)) (node (lf 1450033) (lf 7379517379178834346028) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 9150620998433449492552) (lf 1695823) (lf 1695823)) (node (lf 1941739) (lf 1103496269726875696) (lf 1941739) (lf 1941739))) (node (node (lf 12416393365) (lf 1035922479140667403) (lf 12416393365) (lf 12416393365)) (node (lf 11437512784544503578646) (lf 819754093865517108) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12618104422856315822102) (lf 8855491117547673960538) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 2056403) (lf 828753600028393480) (lf 2056403) (lf 2056403))) (node (node (lf 3422904355) (lf 1053962166686400519) (lf 3422904355) (lf 3422904355)) (node (lf 516143) (lf 7896071254737473241142) (lf 516143) (lf 516143)) (node (lf 1126021967331803290) (lf 134702523580428) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3219847) (lf 7453232284685629177876) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3326217) (lf 7453232285785140805654) (lf 1335429)) (node (lf 11611185315) (lf 1080992560946429959) (lf 11611185315) (lf 11611185315)) (node (lf 12953575609) (lf 1026920777310175286) (lf 12953575609) (lf 12953575609)) (node (lf 122610245099727) (lf 134702523645972) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 11610988677) (lf 3391803) (lf 828759099868315690) (lf 11610988677)) (node (lf 1417261) (lf 1035911484024717336) (lf 1417261) (lf 1417261)) (node (lf 1712329) (lf 8855446067257749012544) (lf 1712329) (lf 1712329)) (node (lf 16577847527) (lf 1103503965503078436) (lf 16577847527) (lf 16577847527))) (node (node (lf 12147925139) (lf 3285391) (lf 12147925139) (lf 12147925139)) (node (lf 12953460909) (lf 900814489111822380) (lf 12953460909) (lf 12953460909)) (node (lf 12396644407632502259728) (lf 1080987063388209236) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7449927759) (lf 138004682702958) (lf 7449927759) (lf 7449927759))) (node (node (lf 1220749) (lf 100061195714567) (lf 1220749) (lf 1220749)) (node (lf 106115288719541) (lf 8265042163909842763828) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526963769431) (lf 9150639029324633423974) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130791) (lf 6124985642184786214924) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 4630618117) (lf 3277077) (lf 828753601236353050) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 8855211858086892765208) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161584323) (lf 9150566945342316298294) (lf 14161584323) (lf 14161584323)) (node (lf 15101321425) (lf 1103478675795738646) (lf 15101321425) (lf 15101321425))) (node (node (lf 1302667) (lf 3408201) (lf 8781559999676346351658) (lf 1302667)) (node (lf 6936768500368374268044) (lf 9150566928849641881624) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 58829979639883) (lf 1035937872303784008) (lf 58829979639883) (lf 58829979639883)) (node (lf 2040037) (lf 1103496269055787046) (lf 2040037) (lf 2040037))) (node (node (lf 84023517546408279848181766) (lf 3449251) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3691405347) (lf 1116987273641623596) (lf 3691405347) (lf 3691405347)) (node (lf 123709085524113) (lf 9150566962934502342742) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856716849) (lf 1130534361507938372) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12819095707) (lf 1053947873035026443) (lf 12819095707) (lf 12819095707)) (node (lf 16711688377) (lf 8412679166894570913844) (lf 16711688377) (lf 16711688377)) (node (lf 103971162662587912732344344) (lf 1130500272620437512) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 9445854497302812229816) (lf 8781343810401557757964) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 188423) (lf 3227941) (lf 828755800930730020) (lf 188423)) (node (lf 11208532105) (lf 819738700702728216) (lf 11208532105) (lf 11208532105)) (node (lf 13490495683) (lf 900825484228100160) (lf 13490495683) (lf 13490495683)) (node (lf 15772459235) (lf 1130493676758532122) (lf 15772459235) (lf 15772459235))) (node (node (lf 11879456909) (lf 3473749) (lf 936853188446388286) (lf 11879456909)) (node (lf 7449600047) (lf 6715425585324827770924) (lf 7449600047) (lf 7449600047)) (node (lf 14027415693) (lf 9150566955237920948296) (lf 14027415693) (lf 14027415693)) (node (lf 130307900137643) (lf 1103500667370799146) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 48929945329673) (lf 900803493189844999) (lf 48929945329673) (lf 48929945329673)) (node (lf 99517816152213) (lf 8855446056262632734764) (lf 99517816152213) (lf 99517816152213)) (node (lf 5704933445) (lf 8412724223781565628506) (lf 5704933445) (lf 5704933445)) (node (lf 679987) (lf 5460866824533992112136) (lf 679987) (lf 679987))) (node (node (lf 1843393) (lf 126453166162004) (lf 1843393) (lf 1843393)) (node (lf 1548461) (lf 8486529193584326639668) (lf 1548461) (lf 1548461)) (node (lf 6376087627) (lf 1103463281961631756) (lf 6376087627) (lf 6376087627)) (node (lf 210014640521278) (lf 7453340366678639755276) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 352267) (lf 3522861) (lf 828755801064947750) (lf 352267)) (node (lf 1515657) (lf 8633941001194523066392) (lf 1515657) (lf 1515657)) (node (lf 126457663258818) (lf 1116998268757901376) (lf 126457663258818) (lf 126457663258818)) (node (lf 15369543845) (lf 1103473179177041956) (lf 15369543845) (lf 15369543845))) (node (node (lf 10403111059) (lf 3375461) (lf 7453367415764194721854) (lf 10403111059)) (node (lf 35737416605713) (lf 8264961094718503436332) (lf 35737416605713) (lf 35737416605713)) (node (lf 6375989323) (lf 981902372551442516) (lf 6375989323) (lf 6375989323)) (node (lf 16175177901) (lf 1103503966308384816) (lf 16175177901) (lf 16175177901))) (node (node (lf 14563877001) (lf 1116987274916986924) (lf 14563877001) (lf 14563877001)) (node (lf 105015777091751) (lf 8633895980591412068404) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881943) (lf 8634103170363527299168) (lf 122610110881943) (lf 122610110881943)) (node (lf 1728691) (lf 855785093397463048) (lf 1728691) (lf 1728691))) (node (node (lf 15235063971) (lf 1026943869671735392) (lf 15235063971) (lf 15235063971)) (node (lf 106115691372719) (lf 8486367065097252634678) (lf 106115691372719) (lf 106115691372719)) (node (lf 794709) (lf 1103489670241091596) (lf 794709) (lf 794709)) (node (lf 3285391) (lf 855785094202769428) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p42471 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f1c17b82c105d6483478f5225859e018405a91d91062103c3fd840510ce0db412342b983720ae2911d1dd081e48761b68404a24f449c43151d18f8647448ec8f51239a479a8ffc1a902710ae6912836d243a02b415c8f052446377406a805d056a3b9416691ff08120bbc0cf8ecd1c66477401a88630fe620540338f1f02b20e0472d5225a3fe1012911c2731e3d4886183916b048d487e4a38862a43b02b490dd211242d48664a48850a42f1f243e387c1242b0b14164808705d607ec14e51f383721f0c31691f30c45484e0c580b510a2232e4a4882e801b062c42888550fee1ffc41788cb016a0034260521183720b942108408815b02b478f51f7a3ee20d2056c0ad2419483e3f9881500cd48360dc920b883e1022904c1bf238902b605691e2a40b03dc0a640ada3da3b9405682e51e0a0a8475282a31c1a0bbc766836d0702396c0cb819f2409481e424891f10d1481673e80f50352018471982731bba056401a80d523d704e403391c79086449e4a38814880f252441d40ada3fe101420387c323d606e48ff840905de101405691ed1dca1de43b683e11cb60e648e383af075a1e545ab8a350fba449c8915203894201da8ffc41f1e3d47ae8f691eb1dc947ee4a7892ea3db1f048f4c08723d147ae8f6840f23d606e405687c300fe47ec7ae91ff05960bbc1728ecd1e0a018490151ff80fe103c056840d06da0e3c766806103e20b5412388630fe622042108f0523fe0c1a8fdc07f23da103c8f581b9015a47348fd840d06da0e3c766806103e20b5412388670ff620c405a842123ff03342078f0523a2034406a8f511c1a3774041804702d601dc29480caa3f7473406082cb05de0b948ed8ecd1e0a39f403091d90bd6474406891fb1e9147b68f691eaa3f73d4426f8e0ca3d706e405687c31cb647ac7ae91ff08120324175862d1dca15b48e3d1fb01da03d48e351ffa3d63d7472d805f015a1f0c20791ff05960b941758f051dca01fc901d1d1240345047a851ff837248028f5ce5b00be06e405687c3239a182c8e580810bd639f4042819323d603b477291fb081e47fc900c40d074e3c7a8ffc0ad05960b9478291d901a247f60cb8e0ca3f7017c202840906da0b2c17781411d9a47e642581f123ef091c8fac80310d5472e3e187c1239547ce06481df081147c64a88915929624528f7c86b016a200c41a51ed880e10128edc7c323b547ae3e091e985d60a628f3d1411eb902b60568e7d0352396c78f91e58702478e20f8404815b02ac0538195032e38cc706803b011a208c3fb8883034e02bc05380ad0812103c21083071e09478604291daa3bb07c412340ad834e02bc05687c30182032417782eb23ba3b347728f5d03e218b4314856d03be10141b6824710d21ffc42491e11cfa064c07680ff01f2396c719813d02b618ec7ac51e18352101c72d51df83be18a28eec7c3036206b472d8e7d23b703fc0c951d9860e475e05a91d59102474e4a3882ca3a31f0c3e080d9060e22043f9882d016a13e48e551cf837210328e6c7c30f8213fc8e5d16f1e9124a64aa8743101b203449451c98f1646ac3ee51c79cfa47163e191c3810a064a894c78b2251101e1c08f1e880b101c0628404a3831f04179873b1137031c20448119022226a8c9d1931139081610182050f0146368c68b58a37f46748d5d1ab129946f60a38398a377025c27a51b9889a13d28dbc78d0f5d46d63c587dea317462c44e51b3867246c63d991af86ae46b649d888d929622328d1c7872345202e49e880b115a104a8d5c81312721eca8d4c2f70825469e1ee87d6a34b1e642b951a3868a0d921d5c7a30f061f9c1d587bea3431e2c3d9519f902622a28cec7970fbd466e40988a90829466620a8377232f22a444ac94f1129223e4478415101622b28cac94d2327253c4455191866e0d5a8c7c13506ed46362ff8b3692671f9c3c183bf0f7d21364998760901f203c426518b929e24e2472c94f11c90cc649f888e863b0cc418e80caa31300a4015866ea30f08241768296a30b1dd43b39132a3070bac14a5181860a10628bfc2e9052d45f622d8019116a251c3f8517b8dee134c27651798fb61d048bbc94d129e248a8bac79722e70fb41ba51718b161614084516f8112143422184d8a2db1e1c1d983d506c545ae4319169928e22028b3c3d70fad459623f87a508f9458e071817500ed458648f8848a2bf11fc8aec6910d2e1e020ffc0c3005d07f60fe81ff0f01456e3d2850d08fd4566286847ca2af1ef40c085daa2ab03a40bf84b700ed454e28b80caa2a31dbc3bd8590a29f14240dd86248963038c0bf84b100ed05e60bc85daa29b18fc8a5c5090a8145260738332a28f0b9c39c51458c921f5a31ec63d0fad450e28384950c4f10ec23f46238c4e031c311513b8a0e44ea8a0c1bb0c7e1424314513f81ca12b403b513d8a0e128423e513b89421502114c23d045200ba89cc5b90f6544de1ef87d6a26b1ddc3b4913387b21f5a898c201052944be3d88677225b24ec895c94b120114fe3bf8771075a095c1cc452f8a5e14fc06551298f621f74893c939224b253c4a651238f1e169c3d95121a242347c2cc8d46a243167c2d58d08a23f1e443d9511d8eb20d5288dc3010e89446619e83e30795445e10082e904b1445688a8c090b6a30a288ac59f0b463032889c3010551) (q (ReplayFast.packedGroup 6 0x1f043e1916f1db6140493346098386476c05680a305a607943e187c122de47cc30492551d523b8c7328edb0a0649c2778c0cd01b203540688edd1b763bc46f85271838647cc77185eb035a020403091db24e202d406680d901aa3b746dd84a124d149c60408061105e20c43fb87fb118e219c1249267802e130292ac7c1010e0bac14c9255094e27de90b804724cd18260e191f323b602b405182d303ca182490186cf24ba398c4fb8ec8a4bb01fc03081f10ffe490e14588652467252443849f7815a079405181c30c12480c3678501050601fc16987c90f8e1f0c3e081ad0bd627dc5a982c104ea09dc91980b510621fec75888670ffd48ce06a8dc2a40701fc0e191f30f821f0c8b791db1cea3af47a381ad03e2140c91280cd01b203540688f411b9a3bc47004a17808e480a304c07f23e61f043e1916f23b60b4c1518a170e7a1cfc18083030c1239d475e8f47035a01843ff850323dd3cee92188668c131f0c3e085010d9e3cec304806124e627da304c5010d9e3cec03f87c30f82497430487fb10ce1ffc7608e6301c2141c2f5849f24661502304c7c30f8220c405a86090c1e358c919c1df19253cee03f8e091d923d3403087ff09ce219479d87f7086648ca50bd1f323b60b4c93885010d9e1c8c48e87fb10ce285c7648a1f80c21ffa50bc7c30f82287c3588a1724ea35c250fc7c30f82287c6bb92758ffe49ce2f58e62a4e347cc3e087c322de0b4c75e8f4700c21ffc28188670ff624741438722a4bb01fc6f78de71c1249743ff526d816a023c935c82d128e208292ac7c1010e0bac14c9255242d499e06d9266a4d3498c933c16b00ed498e3e48047009206925b4c70b16d1497e05a8807106d497643381ad0ff6496e41880b4a4ab020c0e187c105d60a6420682b507020a0291cc8630ffd3a6e287862c92f307a414e47ff83e20922051c1e5015a25e474d80cd0ffe028c02392669de3011c0b5920281473ab40e192691da207c48ed8e690146020c16e80610f861f046df80d71df2450478092390fee219492e824906da1a0c20680c922de127c8a18ef509063bc436785eb0b06336c2468efca473496c46384df1dea48d636785eb09891ffe74d80a712f202b40f28ead05ba018472081b924d23b440f892391b7e065c91a8e69048e03d443487ff109204e40ac819f1c3948e613f8ee89d3706e44bc808303ca3ab4056926324d23b4493580c91d3648e492f4e9b83e2496c16e80610f861f048ed8e6924da0924341916f24aa3bd405a86cf105e1fdc4638e9b1e0217ac263870f086235dc937c6c708fd49b68ed8e6924b60b7403088670ff620c405a81ad1d363c02935c1e51d5a02b44bc92691da207c4041926324b60b7403087790eda102420683a706da03741cc82470196476c4338e690ff620c405a81ad0a263c02934c0830f821de43b682eb05320ad4204840d053a0e9c00f80dd07320a04933c16b24cb129c03b52638f8201f403f8e691da24714175926180520a7292fd25b05ba018405a88310ff6219c91a925d80c21f0412391dd03d23b44175829ca46b0db491a5239832e48e292ac7c323b639a40d68b6d1e0125e64bc9235880a107c774497983ca02b40dc92351df23ab490b91ed1da207c416e806106da091c43487ff1092219c3fd88311bea01ec92d87790eda25e405a80cf1b7e495413f8398a4b71f0c3e0850122de3bd292acdf500f61f0c8a08f010a0602d40678dbf23b61f240d280490942458a4bcc7c312f2476c73481ad22823c0291acead242e47b476881f105ba01841b6824710d21ffc42488670ff620c46fa807b01a613f405a81a712f2476c73481ad246a3c028edc08523b548d6030807b09fa0b7443387fb1062034c05a81a723e7144c74dc7c316db162c3164979834e0db475680610ef21db41cc8e4124720eb41d381b1238a102478080ed01f247cc05d8e1d0ada079c09e863b02b63bf20f2c0ad05de48d490b925b03ca069c204840d074e0e3c12b8ee9081e069c05382d900fe1f0c6fc82a312f20c1c44088830fe61fdc437882316da4504074924101960654282808d000e00ec14586cf1c512db63e387c50eaa2db439f826124aa3a6a5b6c7c116d21c5c5b641e5815a496c91a921723da0bbc0dc920d081210341c782571dd237e420787c3054648fc27b84fd0a0625e406580e903ca18a47a649798f8225ec38b8978a47f01fc15180d1247d496e91a921723da48b2904c0ed01ea48247325259a2de39d292bc067000a04e2444c0d909fa2222186c30d01694956068803d24a7023418392519046493e4a48882a49b0224925c5050195492649b8846a48f1f046588717195949164239243926e20c291ac2612469222605a873f061b20d4186880390062222920d2411cf606c471a5241835206b472b523f85a61f0c3e0830723b22204005805f0fe638f4437916f05161b3c726523d80fa01fc732523b81b203546e8523585de020c91480ad03721024206840f06fe0e3c06e80cb032e48d476a8e451dd239b416c81a900fa13dc02f91d901b2141c78952399cd206a472052379cca06a471e52359dd23a341508ed4a467231c2615231928e210a917c06723a702d48e98814a45b09a476a522b923e2152914c7c104020a72913c36d081e488215cd16b060d02b605692111e0902b615c80ad0f92) (ReplayFast.packedGroup 6 0x3ad49538dfd054a0a8c748825b1dd94a9e0cd81151c494a9601980351bfa066c71252a185064a6c94e92a1254706e420452a18f8239b494fc3a707662dfa94ed29b037e4a5c90592111dd14a6e17982e501454a660cb8df4a52f06fc8ed87790eda0bdc05182f3241610341cc819704c23a1294ac33d07ea0f328dac7c105e6142c3a38736929b253c4a691b4a52720ec4a48816a5230ce41e6928f913a253c49c87b0a51b39943678e748c1f13dc288850b0a2e183c8ec80d91e9a3d042f58e768c1f061c3078e7aa5170bdc051928985e61f0428a927ea50f1f0493f52858a16032a941c2f701460bcc3e081b9081a095c28a873aa42713fc9095281818e49fe39d86b10e6d49f60e1838102991fce19c87f2a407251c4374e859d0a480c6f8527b8f861f048b78edaa44b021c17587c105320a7414f81e9244949e6207830ea4ef24dc43352759c7a38646dd927382b204e292ac0d501a2369a904d2091d2d3a1615382a31d09493e49b8818a3f701848fd523f8f861f0428092128d0f017c05a92450281028e0f287c30f821a1c0519213a2de3af2051c7c30f8245bc05147f781b202d2051c0a30d0e3c3a051c27501451fce1aa919307990c264a7889c8147493c03087f70d0e0c2405680a305a61f0c3e0827f22de393474b8dcd03d6035401b9209242648fc18583070e12103c12488630fe62054033815d1e8a06e48eb523f80c222043f98863048e488e1b691e2a427035403082d31e821cfc18588810fe6218c38b8248a4130a7c15091ed1db5475e074864503cd3a0621e84f4923b01ec15380908fef1a1c18487c30f821fdc3fdd16f1c991fde0f280a306121a1c3fd891d0eda1de4202839906da02b43e187c100be45bc03f82d31d7a07c48ee88650fee21c414582a104ea3a5a48ec7c30f8245bc48e4deb818e103248ed1d71db51fee343841f100e3c3a343c687083e37ac740920903e202b4367868700c2140404080a305a61f04202836d075e477443288670fee1fec438891d05160a8417f8303196632c4391878b0d7a1a148978ca49bd702b490486cf24261a1c74085010102028c169923f0352488c15082a304ea397c0cb8deaa48f1f04655870f248d488e0f88061051621bc43887f30fee22044329223060d493e1de83ad080948fe03082d3016a20b441887f30ff6220443387ff24e6477291bd1ad0f61482605680a3061202042808e810d0e484c91f9275249e47b4904806105a606e4906841f019210141b69237032e37c41539254a46f02043e192371cca02d441788310fee1fec4288847031605042f5856d0c5a3b8a93ad1ed019a036406a80d11dba36ec6f881b9083e05f402380770a62079a927d1ed24ea493c91b5275a44a07ac92ac2751d09493e8f681bf238a03e470c806105a6107c0cb84051be20db401d808d1042208c3f987f710c6220c126870f061548fe34387c90f8e48fc13a82c0a47f0c240f291d6a4271a1c74080ad0612028c0f2921323ae38f2909c08105a61b3c0f8827f04ea36bc71c80d505424974145870f23bf21c4927830a8d0f0c2472281e506123bc406481b90eda1de41cc84050d0e06c43e191df1e351a1e0f283091de20bac3b68779073210142078e81015a140404080a305a61f0c3e087771daa1b3c91f8df9032e39b407a868722823c6c2f5921301aa370c02391551e2e164469dc56f1a75484e03092128d0f02b40f283091de20bac76a86cf1d02140404080a305a61f1c3e287551e26036439f8686a4070a846f551638092458a740c1e51d023ac28fdc03500cd3a0605681e501460c248eb8ea90d9e38ec3e487c70f82107c20283ad075e0e8413f82751b6e0b0474082a116de28f4577878b02b20ce48d7d1af0f61475e1758ef18ef21db40dc920d07321032184c1e524aa0c2275cc949104522fe8eb830a900f1f043e1916e861302b40f283091de2028c3e187c122de480c1508e9704ea3c3a343c0610f861f046bb9271030e1fcc05a888110620c3c3fd840f10ce1014304c36d23b90c2677881c323b648f430486830146079405687c70f8a1f0c3e085010d9e1a1c731806123e639ec18482a11cbe09dc6d880d50e1e201c3aa8d770c1618146ac8d8b0b06192a403c49f0a0e450c23f84831ce210c42c180391cf2130c24688cf00d6201c40f430983e201841844687815a3bc40e1860903ca1a1c36788bf23e63b2245fc6830f8e1f143e187c10bd61c3c6bb87550d7a1b1c6b58cdb22863ae422a8d128d0f02b477886cf0386476c91e860901460f843428687117e0a842f391faa4e320b40c380b4a3f71f0c3e0870f1aee1b1435e8d791ad619dc8da89f7a24a23fa480d1f31e9922fe0f880610d9e0c26169828b10de21c43f987f7110221948ee836d080a103c3878308902719dc404c76123f623fa343c609015a1a143438ef10d9e14040e191db247a028c3e487c70f8a1f0c3e081ad0bd61c3c1e48d770eaa1b1435e86c70a3235e46b58cdb24e203544048b53058227dc13a8dc290131f0c3e082a10cee23fc4808813101224bc45f876109261574689527183e24894150912e9de3070c8ed923d0c1202b405182d303ca1f0c3e08ea91cca01848b791f31de23b6c7718501035a17ac05a882d105e20c43f987f70ff62204463886724e2091c939c36d080a103c387830ea4e3))) (q (ReplayFast.packedGroup 6 0xf1c77652c7810e482a962d25f08310abe3e08087055e0a6a961c05d019e023403492c1a49e209295fc0f502714af60df92bb85ca102295cc15f02ba384295bc3e708254ad6170829ca4171f0490552b392a2227e4a5889e90eb247c43a52af8516023443b92a991f220a2941d2111cd1497e49e88aca487497c46b520b84020ba414e519b91f22002748c74d0e6d22768cd889c927b24fc49e4e89906a02d24bdce6f23b6391a4abd1db1cd923a647488fd12ad23764a588dc8c1f0ce41ab425b84b63a24905897b0c1d269e13f8dc692f725ec4d391db1c8e017c77687c30f8206d40c98197005200ac07c8dfd1c4a01ec068803b011a208c4108949128e20bc441886f1d220a7406482cb05da13641858f311e4a1cfc2808f27016a45040d88f2c9d2337f403d8eed1dae0b3414581f103da3ad4748825d1e1148a614e8ed6934f476c3e487c50f8e269c95492a1085e065c8b4c2750591269e4bd87c90ef21db43e3839d072e094c914825d074e0b04941460fa41639bc921860f081e4a82307c25b241639bc92192a91d1239a416887c90f8a1f1c950842f0c1e399491e92b30582398c13981f11b620a2c06a888990de45a4183460f9d12482c73792430c1e39a412d82e905da398c73e806105a21f0c3e083f507f21f644d38e7b1112450473b52438c1e3a24734920b1cde0b4412d87790eda0db41298e63072a01841d3924305da39f473482d10f861f041f383f90fb239ec8a08e77137e2222941c7c107ce2c62921c0611cca48f44e0c1f124864772307d20b1cde3a2412d87c90f8a4abc73189c10c1e10bc1d39282a55f39bc4bd87c90f8a1f0491492b3255e0f9c58c83a7085d4abe3e487c7255d4ace73787c90f8e4aa4957c2c104ba39b2954c7c12551183e12d8e8912f6482c3e487c504822704207842f074e183a4bdc7c90f8e1f040438083058a25ea941c7c30f8206dc0dd81d31c6a39ec1b88c3b0c0a3112307c0611d1239a49058e6f05a2096c3e187c12506269c61d897910c6251c4408307019a03640658e770c1e450473e929f8fb239ea941d20b07ea39ba934c0a10591270694f920b2506398c7448e691cde096c3bc876d25420e541d689c1019a035406c80d103ce36c473b8de724d2020c29749c1a5420db416883e7138125e603087c112f1270603087c113820c1c442893710ce25e68ee824712f2399294fd20b036e4a0e73787790eda0e74950520b9d12482c9458e68a4174a6c3bc876d23b64a7c0df920b07324a0c77452ad883a39b2744c25b24221de43b68e891cde4abc18f92a104f64ab2958c27b07294abe7448e6f0ef21db43e083e707ea2c6458283a725594aa61fa8b04a5430fd43e083e718013a2613d8e88a53330ec2fe8c22a52f104c8cfd19f11393a268ed87790eda1f041cb8e89063e4a5c5824e898ef21db41cb87c11d12300494bc3f51e113a261f38f08878b46b41aa42858a6e1d52136c30f0e7a1cc212dc29f0ef21db412d91ed04da0a148ed929f252e0e6413292991da20a941308e88850b09b4736426f8f2a181c3ef426d84b64a6c906425b878a096c776827b078a3c2212dc26d078a39bc8ed8e47053e233476b828504de22744a7888b05420a8c6fe819b1c4a03bc12d8e7186720d52136c3c504de22744a7888b053e0db419e8e71253e233476b826d1d6a3c2412e82631d220a84776426d86da4a7c14f88cd1dae09b415292a0a54f3c942808f30919b02143e088cc84db3c24042829f0f823a441aa827304da371c77692a71bfa0a8c76b81fb05354a9e06a92a523b6391c0cd8e2501de05648fd9293254d4a7e94d916d837e1032738c36d078a39bc94d91ce878b0fd41e248cd85360a6401480c523890f161e283e104de22744a78939053e1f243bc876d0f8a1f041f38e71119a02148ed8397180210bc18c82991da9233614f87c11cca2334043913983d20a6a738c7c11ce20e9c1d78341196539c63e08c01077e316c1a0c78b0f6109be3bc876d0f8209bc1f083c507a20d0419e8339119a476c1f38e712272097494f839d180144e68ed80850f921d943e187790eda1f041cb8b7f06ca06d407c81929ce31de43b687c11ce24a7c8b6839716fd39c63e487650ef21f045c98c0107420d8a466c29f0f861f04732808705360a6401681fb0402032416582e105da136472f8e631cd239f473a82a700c2091c04085011bce21ac47c8835119a130c2198e7109ce39dc06c83f901690f161e292a922714ab61328394a55309d473651399cbe0a84734827b1cd90f161fa91db078a0f843bc876d0f820f9c954820d255a09741ce8c01253e0efc1de8c5b14d60d543c5889303be22cc622894522714ab68ed87c30ef21db43e092aca553476c3e187790eda1f0495492ad872e30ec60081df0bf63112954c7790f824aa41d0916d18014aa68ed87c125522dfc60083bf077a316c535878b255a0a84152827b25314ab63e08355112622cc4a287b3255716cc61152a98ef21db4134839ca53b193c897426f879a0f3c1a1833d06720a1412dc28304b609bc94e8db11cda09e41398e690542397a137ce6f1b8e09bc950c1971bf909be15282a31d2209bc776425b8f864a84737808523b6391c0da8193032e03e46fe8e25019e056412d51db837a476a12dd2a500ba019c40a8817128e2524431883b23ba) (q (ReplayFast.packedGroup 6 0xdc983430d8f82031406381b5246a035406780d7061a39a46f38e7709be3a44982430d837206ec923830d078e3cb2186d247018a031c18692e72626201c0dd81b9036e1f0c3b687c10eee0f1c7238f311e4a1b3c1b985911a763caa1b9c1b9018e0c3491a80d501ae491c1e38f27258e0dcc9655247818a031c18692e7037606e49639246a62b1a64241531383760c34963931303720f1c98a4373817212743228372a48f3b5c9238ee2a6471f647a35321878e391a98fc4c124f54c768b78f2526371b3c2624837906e02d298cce5b0a02393298bd2c725ce4c5a16cd31905ae0b649738f30a6334b1c76b92e725d94c5e93d85011dc94c469769310a62b1f0c3e08f2d22de17ac7925313a4f617ac77153119dae0b64798530d816a4c1e4168947102a01aa91ac30d04ca48d2982c30d258e06d4977c25b251a39f2263c6cf098d4bb616b92eea5d3251c4688520a47b493c46a5235a46a0c341348ee8a46b0c34974830d258e079496881b500ba48d496d805d036a0c340f292c725a248d4976923d0d9e1f640dd92fd8f861f043a652ed84b60f1c91ec1bb0fb23b8a91ad2c7247a069c0dd8e6f1e623b5c7968979016a20bc4a488c7246a4bb2971c82d01694b4697882d11dad48a68ea80b4861b06dc18651ef8f861f0427f9258a3ab475418749798f861f0427f92ea8ff71fec16e82df1d691fee76682db1e611d368b78f468823205420843738ea61502186c1bb061a06d40d380c5017e01743e08e351c76395c03e83730ff625e471e829d005a1d3472d82dd23de382406a80cf25c639028f7c0c70eda1ddc34191d1890a11fc25185908e9b0c340da8e350376395c05f80c70f8203144bc8e3d1c760a643fd837300fa069c02e873b0e6e1a0c3a68e09059e0c8c7204e09a3de09224bcc30d0376395c3fd8e3b06e606d471a807d034e031c062805d0f820b544bc8e5b0e761cdc341824910d623e441a80b50e9b035406b8e410e9a39424bcc30d0376395c06287d91de2391a21cc7c125a10dce06280bf0f8207a40f8829d1c790c363bc876d02560c341b9922907c20dc41ce8979087206ec1b88e0901ea0dc416d80c7018a02fc02e87c1078e474412682470d0607a439d829d248f1f6477251d1834e1f0c43588f910960504303860b2612074c61a4e099c123c0221cc30d06e648a41b8897905b6017406a843923a206ec7ae807d05b6491c95fc3c71dc5491e0d380c7018a02fc3e187c1053a0a64016829f09b247642808f46a3a3017416d837101aa10e44bc807d036a069c06280bf0fb21f048e892db053e0a6221cc0c7018a1f0439d87370d061cf421c824c92f30b6c0da80c7018a02fc3e0930512f2218c4a388810fb239f439b873d261e39a406a830ea45306d49868e6f061a48a409587790eda0e7406281bb260e0dcc02e92bf0396491c798930f25be035497e530f818e1f0406292d0a48f3c240da8e6f00fa48a409581a70a06491c13d92dea6171b3c76b524785ba017406a80b5105a20c44a389371102219c18782490e7a1c243419246a5fb0b3c06380c50f821cec39b86830e7a092421cd16b061d10de38380a286e704ac0da80c507ce06ec1b98ef11cdd0dce062812b07ce4c1c18680c7017e1de43b687c1261a0e7495f8373059e0b5416e930b25bd0dce914807d034e031c02e87c30f820dcc79380d709f602d4416882f1062251c4a48937102a231c43382490d0645bc79285eb098210c4004841188fe121c0354373a57e3c241b9836f245203d4095805d086e092443588f9100e3c9427f8410886f031c3b687770d06127c24185910c8a455a208c07d034e017441a8801016a035497e8411003222ac21b84391263252c4988760a57f48a407a807d034e01743e187c1261e091c43588f9106a212c95f814102ba3cac8b78f2509fe17ac05a80d70c0e3c9c3228c34a61f031c06280bf0f820b3c16a82dd1dda4c2e76b8f3126160a62986c12b018a3bc2985c3230e6d4c1e7788f2c9c1301f416d80c5017e01743e083c71dc60a7414c82b103d20a7c7048247019e00cc954c08d255221aa982c1bb1cf50c3609580c51de23ad41f381bb1d92484c062812b1de23ad43bc876d073a06d4731807d034e031c05f805d0f861f049828ecd0e6e1cf49838ea9053a0a64016829f09b23af42f59309064e3ab406a82d106194c263e183f517f14c1e062812b1de23ad40da83c71cc54c160dd8ec9018a04ac77887d91d694be602e92f8a607493c4425301a3a601ba97ec03300724bf46fe5229818a02fc3e081e903e248a297fc43b08f94bf62738f20a5f7017403752f9806e019a97bc03301194bd677282af1d494bce02e922ea5e30b5c1668eeca41f01749074def806600d46f7819b1c2d484e3e187c124254bbe16f8ee4a5db1f0c3e092eba2de3c92974c0c7018a4b9e3e092e58d2a1cea8f5c05d24ae23e443582470026001c8f5525780ba20744259256a39b140c8e64f3b9e760932907d20f10594b8e1588de48ff71f0c3e084ff0ff54b8614f808d1bf94b7e77683711c8145b6172916ca5bb492442948cb803202d446587f490ef23e443b52dba5ae39f2157c1fb055d4b660e2857f029d4b5e1e38ee4917324dc45c52d581ee49f2158c0830f820ac414c52d385ce4b463a48736a59f49ac05a52cd905e02d2965ced12593) (ReplayFast.packedGroup 6 0x4c4403e805d016a4da43ec83c70a263b8a79dc1ab035a3cb200bd211002d30ee79d80b486e70b548ee40178f861f0400b83731e4e30ec27b8d3b254d30ee00b8373187648fe9b08f2c9877005c1b98f2701d610dc03e830d00ba1f0c3e081ad187634ec3fd8f31016a20bc4a488c722de3c9474880cb05c24b82748c7c30f82021c98589f89a771f041738e909877005c1b9874d8a0e3c9a1b9c017086e0c343e187790eda1f041b984f70e9a4b4c8b791f3073a4c6469d923f06e21c7461d4d3b8f8648023a6c7c30f8234ec8e68f5d0a021d3269dc4f725a50dce0d5807d00ba0dcc28992d30ff602d44188937108e3b141b980170a260c3496987fb0f8618b42b68601265245044804373802e0dcc96987fb1a760f1c1868f2b8fb23d3477180eb082134ee0d5807d00ba4da405a4373802e14542838f4d0fb23d4200bcd3b06e6005c03e830d00ba1f0c289862d25a615b43fd8f2aa5eb2524463437386e634ee27b84fd09f24b4c8e543738356005c03e830d00ba1f0c1b9862d0ada4b4c3fd80b5106224dc42393471d8a47cc9949321267a039c208c08705c2032a1b9c513002f10dc03e805d0f861f041b98f5508223cb475a81ad22de3c9496987fb016a20b441789471292205446384c10862005c9a184871a753d563e187c109f613e43a6441186e64b4c3fd935d0f821f0c8b7807d0356017405a841125ea0f1c4178949118e10dc03e8f54a5eb121c03e81ab00ba10c400b8d3b9a7611fa208d355078e1f043e1916f105e252446381ab086e01f497a931f05c21304208516b80ba02d44168947102a01ac0038e0886e710dc03e805d0f861f0406180c909ee0dcc79681ad22de145479287fb1e6202d4416882f128e252441088c7098200248b592e1a6363b5a8b5c7c105624b8414c437389ee10dc03e805d0f861f040d585150ff602d44178949118e45bc9b483731eaa131c9914f558a321f1c260930124f50dce02e84370a2a13dc03e81ab0ff602d49b4830d105e2524428935d06e6123c2438831126e219c21880171eaa15b4240868304913d5627b93290fb2395c7aa858322d54da61e392f4a6bb3b243ec8ecc86e71f043e1916f105e2524463935526ba1f640d584f70192030c21b807d06e54d764178949118e13dc21b807d0982472a1b9c3731e8e131c7715355905a251c40a9342a66f37f41588ed6a6030ac4278516b8ef21db48b58155029e05cc1ca516b835601f4076818a886f45ac99b843701aa035c9b0921126a110de3e09355086e4c049b482ef25ca079221bd36f26d610dc980d30122d64cdc9ae536ba6de1c1c99b87c30f824dac953d16f254d4dbe9aa93371e624d949b4536d8f8645029b4d16b266e4d84980d355266e4c049a58f3109fa4db40f28eed05a64da29b6d30105c6484499b935526024d2c79884fd05b24da2980d33726023cc427e936b2422028a9b5c7fb26d345ac3e1830d26aa18b42b6933700fa0174795d1f30afa391c79580f5035205749b3c0b5248a04ea980d3550f824c04165927ea6034cdc9aa87c30f824d94980916f09f23c929b2c7c126c70bcc93f5301a2d61f0c18693550c5a4cdc03e805d23e615f47238f2b035205742479300a6c31f0c8a08f26a6bf0e3c206535d8f8645049088f26a6b71f0c3e09359811213629abc8d10a3d4d56289916aa66f45ac99b80d5019e035c9a883c7269d4d4e17180caa6a31f0c8a08ef8a69f1f0c8a08e059c0a0ac476e4e0d9dca0ac470653358f8213f499a91caa69b122c28f531381121f0c3e084d9087a1f1c17193072626032a99bc3c7266d4d2e3e09334a68f1f0c18685130c5a15b402e93470afa03d409d815d1eb124064808e50a693017469d5347a3e6396a994c1ab00fa4ca29a2c73f0a414d0e02e800900d54ce628485171ea14cde3e187c122de45ac3e19339266e13f428091411e814cde99c82df035645ac03e830d00ba1f0c05a8831126e211c99b92c723e6144c71e862d01ea15b42be813b02ba3b8299bd33905be01f40d5805d016a20c449b884722d60c343e18ec50bce47cc28993371c993b16186805d0f8647cc2898e3b0c5a03d42b6857d0276057476252df80ba4b7c77e8e4102ba04fa9a0c513267f039c065533d85be01f40d5830d0f863aa48f98513266e38f299dc5090c594ce68b5932b0f863d2499c84f924014ce6772808724163b341f087fb035601f418687c323e6144c72d93378c5a03d41b8856d0d0d4bd6418893710ce20b44a388151dca021c9058ecd07c21fec186805d0f824bd417081eb25f20a74123815700520db41b8814d1cb54cae3e0851726564cd617892e4a6571f0c18685170c5a06ac995932f23e615f49968ea91dc238f4999c15d26630dc48f5532f85a20b6c756532d8f820bb493f532b8a2e4b4e3e092d2a65303d41b8868685630b84158532786da1032983c089260d4c9621e931381be13d2983c50501d6032a798c0ad1e61104602e87c1010e482c14e8ebd005a07a40fd82dd1d2e02d401b882d1c12251c3418410a2d71f0c3e0916f22d54c169278872a2d717842f38f469d430c3c8b591dc86e701743e0920b053a3b240fd82db06e63a826fac0d5019e37d291ac7c90f8e1f040438299053a032c0fd9234a59f1cf41875247a59e02328fbd1f7016948d607082c89a771a0c7044373816a)))) (q (q (ReplayFast.packedGroup 6 0x131c051483580ba3a82263c4c708721f0427b93628873131c21c883512f248fa41ac3c71069218e1f39308906b131c3e18835239a218c5b6850122824bf25b6c7c323cd231e1d6839490c7131c21c87c30f823d44280916f1e8120d626388351dae49ec27f932b1dc520d627b932c8e9b3be476882ed2469131e00b84c70e9a028a16cc05d05b11d362638439061a1f04179840d106a218c285873b04ae1f0426382f308720c3476c874d059a20d4431850b0e6e1cf4204840f00fa01749b68ec9035a48a2431d2a71d8120d676c874d059a0c3426382f3081a0db4204840f087201f402e87c123ba21ac43188f9128e20d444080b5061e06b439e8b6d0e6d1d3626382f31db210e48da830d081a0db4204840f00ba1f0476e8087241647b414e8ec1053e07a41679220898f3b6421c8017086e01f402e87c30f823cec26392c725a202d44178949118e391c3a683c725c11d3672384391e7601f402e8ed9002e131c96392d1016a20c449b88471dae3b743a68e91093e4c52748cee51dc23a42723c439098e1f041788ec5078e391c7934ec585e24b1c3e08edd1c8f142c97244c788723cec21b807d00ba1f0c3e08eed0ff602d44178831129224dc46388671c8e0f1c7938eb51e6245bc79287ff098e1a0c21991431e41391e21c8f3b00fa017477687fb016a20bc4a488c7086e1f0c3e08e471e4e3ad48b78f251d8a450c790843309813b1605a882f1292231c34192671c11391e21c8f3b00fa017477687fb016a20c449b88471c8e3b34762931a9c8f10e479d807d00ba3bb43fd80b5105a251c4408ed9002e10dc72391391e9a3d5406486831e7e1c3c9914f3f80fa017405a882d128e20548e592db228601ac79f8487091a120c98f8f58a2733bb4772933d1d21391e3e287c71dba1d547a88f550d061c3c7234f55810e02d4416894711021f0470481e907ce0a6c14f83069e9b021c76c87c126393c1614d829f117d3bb621c8f3b002e01f43e085151dda4bc47a683c71d6a07c49a48f0484db017405a8831126e219c416894711021f048ee934907da09b27a6c4391e7601f402e80171dda4bc405a882d128e220428a8ed90f823b0479381f126921cc41f392ce9ddb1454776932d1dad3bb677684391e76145476c82d1265a49ec754874700fa017405a882f1292231c28a84370f821cc493393489e7706ac9b08f3a9e0b1d1c3984eed9db210e43e08ec11dba3c9c16d808705da0a640d592e69db3005c76c80a31db210e400b91b51df13b6621c80171df201f402e8eed03564c6478282df016a20c449b88471db24b1c1e38ed09db3141c7768f0503564b7c75644398f861f0421c84f709fa13e47aa91cb26ca45bc79283c7265510e600b8ed90146146400b87c50f8e3b643aa843700fa0c3402e87c325964afc21c92c726223d340d580b5106224dc42391390fb24c0289cced908724b1c21b8519002e1f143e3875525964b5c7a64439a57e0c343e184391db21fec9658519002e1f143e38755086e01f402e87c126423cc475a8f4d0e7e4c5c0438683117e382414f9138a6433b643fd807d00ba02d4416894711024b2c990873f26470f9c18753219db21fec03e805d016a20b44a38815257e472c76692db00d6121c247848b1eb23cfc21d847d263f15b42c193291cb54b6e03e805d016a20bc4a488c7086e002426052bfa596146400b87c50f8e3b643aa843725b64b1c95f8f4d8f861f047988ed70e7e45bc7a652bfa58e3b6428992bea5b7144c79d87c10f8610dc76c8519002e1f143e38755259645bc3fd80c9018601f402e92db1e623c9439f8d77117e1b3c14f82991dad4b6e28980c901861f0496d931d85324b9e14f92e6a6371f6476452e780fa01741f391d8a5b73b6495fd2db257d4b2e00b8ed900fa01747768f05259606ac16f8087241602d47568831126e211c98d92dfa5ce0c343e1862d0b1615b42be92dea637005c28992e69db34a2476c92a78a2a4d2a76cc30d0f86145476c8439835606a421c4ed9a632145421b807d00ba1f0c3e08ed91d6a45bc99682cf1e4a3b5c05a81f1105e4d244a48731118e1cf445f828709893b661e3931905a2145499692a70d26121c245847f08763b6298cc0170a2a4cb496553178e7e391a989ceed1e0a4b9e3ec8f00a54f01f402e80b5106224dc433882d128e220440a87c11d523b5c8b5806b0d06001c39882470e7a0f8c1874f4d9e4a1b3c6bb4e478f861f046bb87171ae50b6606480c30f820a7414c81e9053e488200bc437061a1f0c3e0801705c60b6427b8e47262e4b9c1e38f310a023d3407580cb0e3a27e27a6d3131e81391e27b84fd09f24d2c8e5474d8a26391c3a68e918fb24afa723c5150a0e3d425b6c5170a163d3216cc30d0f864a9c16c81ab0352484421ccf3b16da391a16cd211254e005c171843700fa0c3402e87c30f820b6405a8831126e211c21c934b26323cc4796916f26823a447925319a58e0c343e19301a57e18b41e38ee18ada01742c5857d1c7a3b8407a815d027510e603e805d254e005c17182d9016a20bc4a488c7258e10dc3e187c108724c0400b92c725b706143ec92daa617020c04484f08873005c1718439254f484495385131e754a9e00b92c70a2a4c4421b807d00ba1f0c3e080b5105e252446392a726033b5c970d31d1e614a9e00b92c70a2a) (q (ReplayFast.packedGroup 6 0xc343bc876d05ca1024206841d12ae0e62031c7c30f8202449758017012225ec73787c3010a0c340c980f91c4a056403184c7254a096c04082af1d6a4b1c76b84390d9e3cc43a692f303623cb43fdc51726951d3627b934a855f020400b809112f639bc3e18085061a064c07c8e2502b2018c26392a523f6205c4a48823032e023c6fe40918f861f048b7809084db14449a54091802e096c1368091258e379c8ed8ed904da02449638de70f860214186819301f2018c26391db25da01741578e4d1c523b6c01a815900fe483c05a84f7266a47347a091411e8d0abe1368091258e379c3e18085061a064c07c8063098e476c976805d01020abc05a84ff0a0213e49008f5c855f005c12d92c7055e01744168947102a1d343678d3b1c311d364168947102a017469d8e32812309b403180170f861f1c3fd8901012210dc8a082b5832e13c2048c06304da1fec48087c3010a0c340c980f9098e476c728826d0ff6018c4808df5012213fc28084f916da3d42048c8cd01021f0c042830d032603e407684c723b6017405a882d1062251c49b8815108e1d3470880911bde38ec4bc8e168123020402e80b5106224dc433882d128e2204410829f002e096c18587091c12093400381eb06e2024471c82b51bc9384602e8e411c3a3a847564df58f860214186819301f203b48ed8ef91e4d240600b830d1cfa379c7348e751cc602042808901035e10dc8f98e3492030354043801704b601743e080b5106224dc43389011c6a0dc461d82470e1207a47824901802e0c348f9929e855f3b1472d426d8a2a4d2c28a8063002e0c343e1826d010a476c0c980f9250e0bb415780ab035e06cc21b8e411c2238f4316857d006a065c8a08e551bca240495c82a3091e4b0a157c0630a2a09b404291db061a131c3e1819301f24a1c17680ed265e0174716862d0ada37d47548e3b1c2e3af403f81590276210c4248947123e205441982af016937d628a87c3061a018c1368085032600ac3e08df524de1cc26fac5150f860c34716862d0ada018c136808523b6131c0c980f9250e0bb4076932f00ba1a0c6fa87ff00fe07c4435934911f2207442582af1c9a0dc40a042af8f8613e48a082ae9c5b018c28a826d010a476c18684c70f86064c07c928705da4cbc02e8e2d1d5237bc71d8e171d9201fc0ac9213245d38b6031851504da02148ed830d098e1f0c0c980f9250e0bb4015932f1bea395c7178e2c9caf1db43bb91d09c5f07c403f805d0d064d243ff84ff10d6395c71788f906e2056492b4df59c3237d471e426da65e005c18687c31cd239d473180d504da18b42c5857d1c6a39e40d7933284db005c9968e6503e2020473480d5086e39ec8f7826c9ca33af4716ce4d1c5237d61b8815923d5131e0cb8df488734bc49688ed0855f10e47608e511c5a05648fd4063802e096c3e187c11c1a018c79882af0d9e4baa157c063098e0b8476b40639c1a0c343e187c70f82018c72f92c705c63a441578de70a32022426c932526a5397e3e187c122de38343fd8063002e096c186805d0f863b8404291db03263a4401580ed01f20b8472f862d0ada3c9c79586cf1d7a393471481f10afa0dc401a81591e8a04f44218849128e247c41c8869022e093c2b386831e663cee24c847e9e57476c76d8e3d035e3be2793c05d1cb63b9476681af06e247e43a64e5f85c2005c21b8e5f1df21f6497e4ef98f860214186819301f203b48ed801704b6017404085010d9e3aa470c8e3d02b20dc409c8849123e20cc05a80cf1ddb065c6f84e5f802e10dc3e18085061a064c07c80ed23b601747728f5d0e9a01fc8e68849123e20cc72f80b49dc30c343e08de7010e0b8414c8edd8642032a72fc0cf23f9379e00b92ee80c7099403142af802e096c1868e771cfa4c1c9464063802e0abc6f384370192030c706830d0f861f043fd8e5f23b6064c01480ed01f20a748b780630a0e10e272fc5071ced379e06480c3002e096c18687c30f82142499c850f1cee3d040c986cf00520a7476e42af84ca005c28984371c1a1fec06b80c901860c343e187c1055e476c0c9802901da03e414e916f00c713dc00b825b00ba018c03f80b5106224dc423874d0d9e3af47268ea11c511d3602e8e5b1c663a84766406389ee0324061805d00c61d347548e3d01020dc405a924524e90abe06b84f70192030c00b825b00ba1f0c3e08e7d22de4a3473a82af05620a640408e5f1bce0a7c05a803724d6024276cc1af1cb63934762c6cf1c793a861b892729d23021499f4e0d8a2a4b4a702c0b525d220b269dc03512f30564033492d8a1634ea263c017061a1f0c3e08e6f1dae0214263474d802e0c343e187c11cea3b6c263d261032510de0d781b31cae476c73d4017861a005c06680d501ae10dc2638df51df2020c05182f32509131e9088437802e035c06a84c71c0a25e41868437002e035406780d7098e1d3406687c30f8238346fe8f310106137c79286cf0a0e032c189831b06322d4c6bb8c93082f105c45888b3125a446a723c92d116622c420c4e0d878e25e600b80d501ae131c4bc8e05a6a24c4a4bcc017019e4cdc00b80cf01ae4d3c2638e0d061a3cac00b80d5019e035c283874d9df23c9c1e38e04898f005c06b80d5061a131c2858d3b25921d32263c0170873035c06a8ef904f63c4a00bc0170872) (ReplayFast.packedGroup 6 0x6a406a807d033e40248fd8815128e213c0c5431b8f920ae418d883290931d1c423c6450a8120ce16d88331ee6411480c80d5035e47ac0ac819f1fe120ce1e381ab05b6428c8108f7b01aa201e8f58159097f067c7fc42b9900e12fc15c47c9a10218361e3904086370dc418d90188573201c3e48807057212b43bb83c70c1918a60dd862c8c1b0b6c0d590211ef603548f5815d2176183485e85130c51183616d860d0c164ca2403d095219a41448588f891fbe0b3c03e81f101aa1fde01982a3255d0ae625f82b90f9341048228fb92086018416d807b0546270215cc2b90eef0f1c85146298c7606ec26342b9835601f415c80f5078e3dec7e680d50066062c42789471042023a263c6290c56154c2fc44bf897e41041b89018897f0c6c256c3c7210110e643a885486370dc415cc3c7204109e68458371204d099e45388ce84b7251c427400584ce00147874193a3ba0a1c15c4005800a099c7844005800a06540cb8081030a1de43b691db04ce0e5c12d87c504f21f24217831b10c612fc0c992c70872391402f81af095a097c7428e8d1c4237e402080d1248d12b613c82671dd110de28584f0832700140c287790eda476c133839704b61f1413c87c9085e218c25f831b0f8602140da819301da00740cb80810eca1f1c3bb84c7100e4cbc27884f32282455416c84ad086e1efc2c8815703b2391409c8849123e20cc05a87f701a237e23fbcf011dfa15bc88a8c3284cf09e400291db002e1fdc6e68f251dea39341338273265e017c75e8e9706e207ac123886b11f220a40cb8e01107f01ec06882a7007a02323fbc27f0fed208e00c919b10d51fde00b8dc7063702040ca819723b6005c3e18dbf1b5e49546d38dab05a2017c0d7803b063602344118949105e1fdc05a8dd109fe45046ec431b802e0a7c15188cd1b750abe04281c1063509e600280850f8606d40c98029108e065c0c2825b04f209f441f427984f20aba423c7c12569201e4038e44907f005c6e142af802e1f1c6e68dbb0d9e0abc6ee480786e23ac2263c05f00c238ea002c017000a131c6d882671cd9131e0028017098e0f1c4034831836e20b61c1814c900f0014963922c8ff706dc06544c79b8e099c784441d887611a2002c0051cda005c13f8db085b3013489f4005800a03e67848091802e269a002c07d0122005c3e181ab265e001416c81bb228210746e68ebd1dea3d247a0806109fa036439f80b5105a251c44088d1098e03e407181e724c618bc41844c7a4f23bd220ec091098e179c20e44c780fa06ac048932f000a1f0c16c91410ff6140426383e7100d131e2638ee88ff71fec78f483180ee121c292480784fe005c6db923b1ba2018426cc0b50e7e475216cc01709b20b640028091002e201c3ec8dd904fe3c6a403d32f035601f400b87790eda37747668f5d01c601848e685eb083a218c0be827306da0e7475281b703d6079c123862f10d623e442b88f703161854076856d029d1fee00b827f1bb9131e00b827f1b7d0b663e280910f9210bc002827f05b109260308248800b001426344d99b9a09fc78740058f8200141769280898f1f1c3e480910f82001404382ed05320a740fd82c901ba14540654005800a031c3e080c524fd001600283c71db503e60be8f0e800b024407c83c701d21f0c8a0932f0356005c6dd8ed11d523b8c03084ff0bd610740be8a17002e36ec03e8df101a202d4416882f128e2524410885101a201f40c58273000a3a1404642b1906602d207cc09105621f0c26385170c52136407c47f789f21fda26cc04701c61f1c0ec84d88e9b12cc03b44c7878e131a26cc077093613b2263cee30bd609fc20ec7c90ef21db43e28395085e218a158c017078e36ea048c063012206ec158827d05b10ac6987809080c7005c03140918122021c17082b101f20e3e075850701950c6e075830d8a12032a16cc0171bba1f646ec42af925a13c207cc7c709e102460488e0d01f24bba136c3190195079618d80ca81f309f400b83c71b8d024600b8dbb04f23b52031c27d1b8d005e03192110122005c13680628123018c945801700c610740f2830d012202141778409081a076c0658517071e03e472081b11e0102460318017061a0bbc206838f258e03e492087fb1bcd005e031830d0f861f041578089002e476c0c9802b09b203247784017855e022404880f9014e02bc0318017061a1f0c3e08e631cd2131c73282eb0812103414e840f06da00b416c84d8898f024400b8e691cc60abc03180a301f2029c0578063061a1f0417985110812103439b840f06da1cf441a42af898e024403182af0145182648f883e898f024407c80a7015e018c00b830d00ba1f047318e69098e021c8f682eb053a0a7c204840d03d2489a263c01701f2029c0578063061a1f046f38e6505e61024206840f06da20d439e85150e6d09b613681e481f3201c03180f9083a07949448062883b484403140f980c61de43b680f90c12476c26392bd22da10741cc460981aa018c00b928281f3018c07c82cb0c12476c778460980c60c341658409002e398c16792ad1cd10abe03191db05e63bc207cc06301f24a6c8ed8ef100c503e604880171cd239d473180f909fe13e473d936d1ced03e600b8e750102018c186805d016a48944188de71cca24dc17988670c121032048c063002e))) (q (ReplayFast.packedGroup 6 0x57c85d485190aa20ce06882cf007a07ac153824710ca3ae40464807a1620e4c810836d01a20b3c0d5807d01ea201c7bd8033106607ac421c27520c120ce030824710d247d48b0881d1d12050427b856d00d62004243843108f9201e1678273108641821cdc4ad03e20b3c3ff800500de0db41cd8fb905460a2c439927706e50e6e0f882cf07360a2c1e382a31fbd1ffe3bb8833095a001403787ff20863dec16780d5100e42c40d5807d06da067c7fc80f1120221424a4c63b0c8a42f427d90b8928f13dc34184870b06120a42bc8190a8121460cf8ff9006a03541678061048e21948fa881d1d1213dc42b815f00d61fd485d84870862214242bc867097d201e85881ab06da201c81047ff895a20cc00287ff00dd20be3d483948fff07c403f82cf00c20db400280dd105e3e248288f2301aa0dcc43291f524ee48cc40e828b053e0a840cf907320120144078803510ce1fd4035815702b2057c0d1902f21ba44140db885724b606b4883863b0ffe4b6242bc487086213dc428c58308f920be1b6800510a206dc06e81f100fe0b3c030837310ca47d490f927724662074440828b078e0a7c1508f731ce6067c81e80d51fe2014401a886700d6055c0af81a32096415c42b925b036620bc82c814f0c761ffe01487ff03cd215e73980dd10ae0c3c20781e7103218ec82a84fb20b1215e27b84870e7a146c423905490a30dcc8fa83c71ee640640cf80d5035e495c0ac8ff0906720cc3bbc77721990e6e4399277048d0e4e1c98773073520ce42884ad059e0014037836d03e20dcc432923305160a8442b83c7106512b682084ad2129064e0308192801b0204006483b859a20ea49fc07b24a524de0308e08926b018461d492f8f224a4241ac2cf106924ae8ad85909243035c9a6491f80f64b0a48cc07b25ed244e16a925c921f4824002406b80ba01aa033c05d00cd01b602e806c80d30174034424780c2091a049c07b01250a2e03f828a831701f40c5408d80f60232261c0810985092e030824a849f0184127424d80c209320a0c05f028104ee02f813a827b017c09e413f80be04fa09cc05f0271130604084c0898b0204262408f80f6023a418c16d1061213649f884c920724fc48748e7927e239a460c93f1181226649f889891fb24fc481487b929621ea3fcc9370ff1217e49b885e907b24dc41e48c5928e4b8a3f8c9470fe122ce4a388c4916322cc45848a591662292449c8b3112521fe459887e91c323f4470491192562462485c92b1221230e49588c2920b24ac48248d9929e236247dc94f122523e64a7890a914f229c47d48f1914e23c246bc8a711ad22f645388bc91eb23e4490486191f221822a8c91f0aa123be48f88f491b7247c4774805929220123fac9490fe922de4a488b690bb252442e4761926a1d8246cc92f0ec1154646d8550900b23642a84019900a0062400c80100311ff63fe80188ff31fe400c47f58fea00623f8c7f100310dce03083729b6f03d402f91fe9b63021c8c34daf810e45fa6d5c0872305369e072913a9a7703a48a643678f0e0d9a1b4c78706d11bae3e086ea853b021c14e4295810e0a5214bc087052d0a66043829896db021c898429b810e0a6a2fac7c30be91bbe3e086ee8bef1f0c2fb45f98f8617e22f9c7c30be51a063c286808ddb1f0437646f18f821bc2374c7c10dd10d963c3836486d71e1c1b543638f0e0d8a3dfc7830f7d2aee0b492d4942f110c8ac44b1809a12c24e0c0171bb9269e00b8dd89113005c6ea486f802e3732427c0171b7d163600b8dba816b005c6e3406f80de02d42c6909490772224145458d8b1a05b486e458d8572402482888571f1200d486680d501e206dc85881f100fa0b3c0308f23029a054c014801d020604042fc884f016206b4883857f0b1a44143c0815f23f6205440b8947129221bc938883b05162aec08a829f0542197c1a8823f20e5213e427815f0b064412427c03501aa03c4427497b8e021f5a4abc36112ad25e60db816d0299255e02a892d81ee04a2480c1eb20c209d4854487d82be160c85d42b9836e059490240b58eee0ae403780b5208621f47bd48f78cd600ba43ec87d02da42a243ed081036e053407b8ff901da054c2c190bb02be00d406a81ab109f01f48fd8815102e251c4a4884f1076062c2fe81168c1b24ac43e40b5857201bc30680b502da0f1c8254871a002219e06a91fa816b06dc0a68153005603dc1e38ff1105e02d4825482f8366162c82c40b59ee600d406a81f100fe0b4405a828b054209d481e481989d245123ffc42b0fae1c041d9823e816b018403f887310e224dc4a4881910ce20bc03587ff016a121c34184f708fd233e1eb82c085730ae4428487587b61c14160486b85460a847e142b9878e09fc825406f80de0ae442bc27f21b90ae615c87778eee411242ad06104e642a2421c0d100c207ac153803d2552091a15cc2b91086214613f90a890870b441e3901906e207c403f806123ba219c49b887305160a84419d03d04e6412a3e4c63f229d0c6e139908a857309fc845406f85720c6c84a90cd20a242c47c4902f10a21f2441980f5035203540f8807d059e018401a91fb102a251c3f8884324e2006409d84f7086215b4030806f090a20543418947247101be033806f0072121c97f90fe8f931f24428c1591067067c80447c981ea) (q (ReplayFast.packedGroup 6 0xdb43cd868310e6205440b84070792100c1798e2f01e200d408a87f1022e39c432c85489c5f096c9188fef202a06a407a88c50276062c27e85030ada177480787c9202521ce06a886725f638b4808848f2286403a15ec2bd10e538b606a886700ce00e48064def829a3844380867f09d921ce16181f100c20b3403f819f10e64002161c0d5059a0a846f742bd837207c4166841f033e0b0c15e8815243e38a690e82469c3b1e1c3c183c2857b037415e81a3033e079c06a801710ce4bec7138e290fae403c323848f20210b0e0f88061059a01fc16182a11fe621ce0788867006a205440b921f0fe2101c1238a1f0cb2045408b879b079221ae73885498a92236444542c381aa07c41668def05163fcc439924f10cd05f60be82c301a23d8c13f8fd885870b341618f630546375471642c384fe09dc166886b1fb23754836417d82fa01bc16180d91c3a3e440cf8f691f0203740dc8157083e079c3228f9302b638947b74e1d81ba055c023807701b23872161c06f02fa0c6c1f082c3033e3da407888511c5b3dd413a8f809c4b0e04202485183e20184166807f054221440208913051621cc42f92770ff2087410d82470cb20cdc3cd8415115644ac49884350ce9243e20781e68fff00a40a742c381ba055c023926482fb0c6c03782c301a21ffc7b1817d04e63f620bec0d101b23f8c0f882cd057e21ac145887324ee091c1b68fd90372033420f817d03ce28b4719830522c614f451f47ff85860364066831b00de06e4487886f1b963e4471281a30ffe0bfc0cf84e909ce1f5c2118e291f02108c7c78f69037205b40c08f6f1f2638342b3836d1c5e31ea3ffc06f0636243c71280d91f22029c06681f1059a244c145868310e649247c08dcb10de06e420f819f1ed203c4714816d03023dbc7c9813b0ada15bc7ca85090f921ffc2424e2983460af48a281e69c4b07c40308f750542244c712819f1ed138961668f7505420a2c43992490d0603647c88dcb10de029c03f80f100823e043fc84311c4a05b47b7813b0ada141c2424e25883e06e406681e7034620626fec0c90805243e0cf80d900de389415082ff0606243c1398dfc921f068c023890f1fe63a5483d915509d2139c83e87d720f2108c2b38c7d18f61d2c3764e25863609dc0f882cd051621cc92489130d060364053806100fe38940b5817f02fa400481390ef20da43c40788041027615bc3fc856d21e610c428484849c4b011c06c80cd00ee387613f84b921dd1c4637c82c085870c6c037871103e20184166807f1c3a3d8c151891305161a0c4398877249249dc414824706da0b0c15c8f6f035203d409d8e890ada13dc24284310876200401f8f8e85873d8c1618f689c3b387413b817522c607c416682bf10d6244c145887324ee091c3cd827f0d821b247ec8a391482375494e4e1d9c4a38a41398fd9054607c41668e1c9c5307c41668e29081e21ac1458e0910e649dc123836d1c6605f47164e33837228f40d287d51c5f21543764e2d83e238a416683011c3b0a2c43b88291c3938a603f885110760a8c7e14e2583e20b3414f828b10ee20a415f82731c3b40047ec82c38076023215fc2c30faa0afa388c19f0e21382616691df05151c4618d806f1c121c447c04e1985e6102270bc43b093211a2388cf690e220a8413a8f749bf31bdc3eb4711883e03c40dc81f100c20b3403f8913051621cc919887724ee220c123830b06da37e40b68f6f03523a2438888551f2d37e60f882cd051621cc93b824706da48cc441830b1226372c43780dd0372079c0d18df91eea0af48a288551f221cfc7cb4df983e20b344399277048e1e6c42f883d10ee018403f8df89c13385c7044dfd854237f270bc2a104fe37f2708c02902020d9411f4e0d86e6481c6db4e09863607c403082cd00fe244c145887310ee20f442f9277048e1e6c13f900101e237e46fec27720d937e602088010436087408b865906a6114c33a8549101137d620784028ec320443b04def83da00dc6eec28b260a019a49fc2a3059a01fc49f80071075376637c82c490a301fc15081ed10750c6e03788511f92034415181b91bb241746ee8ff700760234412924f06363de4033815702b2057c845901f213a0e042c181529bbb422c7e48dd920ba034415181b9059a01fc20f8abb02ee09cc80f8f7900be06a40198ddd01d2426c0468825104220a492788c5100601ac28d830a9bcf471c0334de5a60a01aa6eec03300be034415182cd00fe079c0468825104220a492788c51006019c035830b02ba146c84e86452135376606882a3059a375601e81ed1ba30a2c43b88290119370e458841490a321440378dc32115371e220843f0f010af615e8dc70dee28f41808a7e9b9b06b44624dc78dfa1bdc56c4dc386da0e040cf901f1fee09fc7bc80d502b200d46dfc067238e36da428c851211536ee39f84fd0a412156179840a90a3478c0374807912a222a3ffc5590bf11dde42f887280df01bc3bb44ad859e0e6e068803d054e24fa037c00500de12b41cd90430ffe3f3440390b106da21447bd8855215130ee8e9886692af20bc0a748558066034442a890110c921560b681ab059e0db4123824d03d6418442a89571ff1253e1b0894b80aa04a242ac03301a201f4167806124da00cc0688855128f205c480ceb9011d21560358067128e) (ReplayFast.packedGroup 6 0x1c1c30087da9e370cdc1f683769e1f0f543eb4367868a0d9a784c3d506c93c1647d88789e03134c2fc4efd91420cc43074ef98c0217d277ac09909e13bce32f86e89de301f403f83cf07ce077c4dd4ee989a617ca771c46309e93b8617584089db71e144bd4ed98fd61f5a76bc6630cc200ba768cea914013b36040807f0da93b2692f84149d8b07740e680ca9d8301ec03f83d907be26ec4bb89f586020aaa4eec9f50bfa277275ec87f05593ad619c83d0852f07ec14b4a198dee1c0450c8a0b1d5b020403f8e909d5317fc4ee4ea5927a245a750c31f085d3a5e49e87b29d23194436b4e8d810214044624e858faa13b2740c43b092e11f273ece8126b1189673e81a90c4939f673e90170362414a73ec1af035606cc80d4625835a06ac81945ed8a2606d42c285ed03ba1892186c1bb01d20c3273dd231104139e633286e88c3f187c73bc5530be539d638284f29cbf06bc1b881389c6b154c30b85f2812710ec2c5809290fb1bd443e4e09854207b47044017802e38d472f4e7380fa018416d81ab23ed39160db842103cd23de01b806a8d3f19b447b469b8d361a7c3c04e35802e38d47224e6f85ca4a8a71ac017242238d2736c421254539a617283329ccb111c22287809cc70f741b14e5f84f642a272dd127049109e613c90dc9c6b09ec71a4427885a109c3eb4e578a0e11fa72ac34506c5394625280769c9b144c2424e4b8066023a722c27b20953906019848b128e01a271ec6f70ddd214616a81f100fe018492d927710a138e6410808e9c6b0f1c86e4e338c9e19e2706c0cf0066019a6fec6fd0fad25260e389488eef07b414587770439375639c87370e4f1994377406f8e4e032a00bc06f002e43126e8c14f005611f200bc06f002e42a26dfcdc708d12aee28b8e2692930bcc8a9487d8cbe1bba43bc6f30ddd005e03780172095215e91e851e822b19fc70b40938a2611f2037c11500de024c842484384b6062a049d0a303e20b547e980931efa210c1528856908700cc0678dd08127428c0f882d51fa609cc833803d054a0a2c43b882901250e2e4a3806686370ce41e5406f86360b3c08a806f20863ee40f882a301a20a2c43b8829071624647b9438b84e6375481e406f86360b3c030811500de005c7e680d1037209fc7bd838b02ae210c81083811576054c43e8ff89087055c20f81b900fa06a40ac815d1ff242ec8eb8fcd006642e442188c5102a01ac243848b216e015c21d886f88d21c04278484383723b6c27b894909f6131c85e438b84fe3dec01980d100ce205c75c808d054e210a18dd0410636420208ac06f04fe21bc08a908507163df261dc50708f9219e1aa888d1156104a42bc27520cd0e2e82290a323ca067c8118ffb02b200d403e81a9071603d420f81b905aa07c40308e0d06da215c03688152462487c43887f10276287c06484310579215e20f81b91de6121c0d18dfd0e9f12fc06e8856897f1d443a787d68717037404190d301ae0b540308067102a38d4462411584fe01bc08a90811ef60e2c25f47c98bf218b21c5cc3b217200d482180f101aa01f416780610372107c8f29021035205646df886706da2054918825b118a04ec2b68855217e140c85e838b0f91389605d80b9081130ee06a904300fa0b3c030808301ba38cc8f290210352056461d42c3891e4bea08ace3904fe01bc1f080171ee6107c0cf8ff11c4a00d480c815901de0b0c4338817080e1fcc08a4e3ba46220e271cc31b208138d627d8e35038e435271ac4f709fa032c17990d69c6713ec71981c7217938ce27b84fd01960bcc85f4e2f805208fa716c11f044200ba714c567022d389e17987389bdf04ec96e818a9bbb045c3fbc6090ff915ee377865f0cda08fa0bec43b0909005e00b817d063601bc3fb80bb01aa07c4166920d0af63f626ddc0d505462462438c1f1243e2146123883b86da100a3fbc01702fa035418d81f1059a01bc41d87f702ae05dc7ec82a3006637723fbc0d503e20b343fb88511fb206e40f8806100fe107c55d81e71f6a06a40ae8fe50c8a18ec7f18fe709f63a248fa8e2890a307c43fb82c31f8609d47ec483b80de005c0be831b03e21fdc7d5883b06da0dcc8fa881d10ce3f640ac83811f6920ee18d81f102fa01bc3fb801723c63f623fbc0d5059a15ee03f87f6871717740c542bd8ada1a0c242401782fa0c6c03782bd10e2067c0ab80dd0372035400b81f100c20b3403f83e1200203c40ac815f204e3c34878885120da068c1c581e70c5e191431d864721de43cc3eb81ad09f613ac462854921cd0e2e0dc8051034601fc207842310761f5c14f870109d237bc70883910716053c1b2857b11a307f411f487182ae03740dc80d500c20b3403f841f03ce067c0d18e2510e2005c01a815902be392c81c86450c76191c81b903b0fae06b427d84eb206a496c2458873a49e01aa438cfef02ba4044322900f1c4e18bc00b81a902ba404431d864720261f5c27d84eb118a40342a4c8d112410f2628a8626857b067c15e8549079247d440e887087930af42a482c303e20b341238a1f0f360f22435c0d5091e36ea1e4c1f100c201fc80080f110ce00d440a88170fe2101c32c83c9022a21ac08b454981aa107c0bb816d030215248fa881d10ce4bec7169011091e139c8074549858606e406a81f100c20b3403f8247143e))))) (q (q (q (ReplayFast.packedGroup 6 0x49c61439118a4d71c3c34452678e1e0fb481e48e391c6224c1ad52638f1e1eca48cc29f123110962a08425097d49860f88936a4bb085c1ad9257a15219ea50fc2d5143d25364a68340a4ab217444152538dfe1f5a928c791246e4642923c94d0f5d491649d888d232149063558468a47f1ebc91dc8d9127148e616d9330a46b22341ad5233806648ba916c78b0fb548a626986e8a44f1c1405084f4a44b07ac8f9505183524142910c64f0ce942f685e87b4a43b085c33d52138e061f5a907d2f9102a09144624867866e219a906cf451bf9482e981830aa41322dc22d51798f261c3c8bc5205849e481c0a0520187b2079a8ffc3ed233a47f620991fb916225628fcc88d06ad47de38182391e833d041b151f3859e24da8ccc1a9035646628f7c1bd0b0605c40a751ed83d60b7412448738a3e036e43988d4808f011c06d8076a3cf13e445cc4c108b622e446451df83fe11fa8eec51508fd476e33286f0a3ab0bbc9af51d381e2062a8e8c1a901ea05028e6c05f03623a228e5c555237f112c3c0416582ca053a8dac2d5049d46c60d78140a34f132c30f519b9d921ed2297c5c30a5e192a8c7c5530eb21d5c2fa85f3030a12f41e690730da1461e0c284bd0bed460e04b84f0a2ff23ec445516d830a0f328b3c93b225619d28adc7a90f0145663f691669e8f1e8c1d787be91bf115446f856b0eb61d7c33c90a906ad237e46f88e3120a224c7a3514f8eba0d628a6c455227f194433a43a387463d8a89dc1b91fb102b63e080ad05e61cca89cc4d309e544c63e684cd09e13d3638586511e9a1b4288dc7090cae1b4288ac3df0e0a0284162510787da105287fc089010e1c9a879c42f05ee1d0a878d07f21161b3c849492791fa249a869c6510cee3d167a289089f97020c043870304720b1a72dc22b06d527b672d806a9347077c4d149d58112020c013801b10de13ba4e9c3d506c527461538fca9347268c83089d121a627524e8c9a320c217fc2fd89d29347268c4f685ff13a1268e4d1860113e63f8e04480850bed268e4d1856d1fc6030c06080bf081a18ac1fa90e293e7182c30389f29347077c4d150d78b8a416286ad1250fb942e6044808710fa020c013801b0dee42e2869c5fd13e5433637786f10de61ce2862c7070fb942fe2e48590a17b24ec446860ea17716cc08891b0a12b1bf484a50b989e613c42988468a16f1e4489750b18cee42a64828890a0f70f5c0418087064e41ea853c083010a06924d2c0c3017e022404290610c5617da4d1c9a50bfe268a851c3311ce142761fa9128a13724ec4468e70a12b0224041853709e1421614386d2a1031e748c74fe387b2020c011801b010a0ef41d98fe2a0d70f6c835507d8782416283dc6ff058941e614383d10da641ce48888a2a0db194433b506b84560b1a408c79106ee1ecc40889449e1f1e1c78750678a8213c2830c089010a271e2a985f89373008c05f814d025605bc0b689c71372008c05f814d0182075c20149b983ae26e282ec787234d26e6830906720ba26d42d581d91371419e4d185ab03b22692830c087010a413c85683c721c141763c8833d07c646624e3c023017e05340b6816f02aa030482e87d50f9e0f7c1ec83dd08060224041801b010e41644d689c712fe0f8c8538fd7050e0a94511857b20d5417604180850572069282cc7a10f7d415e8e38138a0ab081c1048780a0a701fc1668e888fe301840f587f09e7710ec79d505181ea3e4a825c08109fe2312822c2db0366496a821c1eb043541060ae813ea07b1e4c3ee503b81ce40e60dc80caa06f06ec0655035a1d6122c87a50338a2a120a817c1fb0529409e0258076a04735d42fe8d2ea04317f46bd494d929a24e280fc5fd19bd406e33d9019a25a1ec280bc6510cf1405602c8dbea0273a9436950118e86403e4068940a01b3b2488f50099f5e05747cc401984ce0062800c6b508fd3fee07480dd1f5938263678e089ff317ac2604ff7928e01aa7f9c6a104b13fc6172840a9fdf1b3c2614fe7887613ba7f2c827011d3f8e09481a49ef3034c39f803d1ef10236960808c9c53010c7144fd9810e0bac0654fd3a2de3f3637b86ea9f9303540334fb5891a159c7da80689f8703bc07a8f9a9f6b4a4c08b4f978fea205a7cac067102e3ae448c4f9380be4d9a7c8c059005d3e3e071817f00ed3e2633387a70f013df605e80bb0e6d3dee16681ed05420a2a7bcc2a71eeb0234928830a9ee706f407f81549edf15f47b4c51309053d462868f509ec70d141ee83649ebb06fc17584029eb31e8c1d287be9de30cc44564ed1850e1c2c85a4ec187ea46fa754c2e5081937f63278676943b1a2c50dc8f911fd204e32788129433048c1b24a0184560d8a4eec7e70fad26ee2a985f4931f1c2c3ee497793ba3bc450e87830f86263c4bb8ed10fad25de3828977143237f450d891b10fe3cac75489bb03be28026fec98f0f863bc450e8a0b8f061f8c6fe498f9de2287403e807b00fe0f7c1ee8977131e0ce41e888a30c1a3b041568a1b042e1ae45054f558de61f5a768c7e51da13d46221847e9e9b19d47a4c8fd122d3d1e1ac875d0cf13d1644983549e831df43404f3f89a638d2799c93b06813bc61a0893b113e3aa47788a009e5b0f9c1e74f2b80f601fc4fa4f2784720da2791c78b0cbe134c2f98f230dd13c963f487d69e47) (q (ReplayFast.packedGroup 6 0x1e443c78bf6a843069406e81e6a73b4e74279541f8602104aa0ec70b24594ef63d393bca83747f43ee5419a0220d02a0bc70f0e81505628a847ca8274df41f691fca8230a843a1540f8c161f6aa06d40d1a2717fc2fd8d12a81b358c68e540b842e4f563c593d490cf0c0410b8866a7ab4f541a04d378c0a34da334c7a70cd21e02a04c60b0c0a35226a0c60b1a81501e89687aea80b195c9f154038f4a1e02a00c3ed272618c420a91fb23394ffe38b93b323e240f29fecc1b0bf63072405c80b0f614fee80c913ea70f4e1c63953f99a2e17ec69053f79a1e17ec68c5311a6224eca9fac5fd192d4fce2a28d3ea7e304449a14d638bfa17fc6b153ef80b211a2967d2cf27654fb638b87930fb548fe19b923ea23b0cc488e53eb8bfe17f46b353e98a66489a9f3c5fd0bfe2f2246fc5b111bd4f8e2d193e30f654f9647c8938a7c725044858688a7c3085c32790b1a16246fa9efc21727bb193c3c6912ea7b70cdc3cd88d8a7b316ac5eb53d78cae1c5c34453d5927622341aa875d225d4f4e196842ea7a342a41ad53cf8ca24c229e6d1fd26f94f2e3d38398a79317fc65053c78bfe36329e2c217078b0f1488f53c38bfe32629e0c7a9028e1642957c32d255d42fe3d48147217d4efe29b864a83cb0cbc0f253bd84ae231a9ddc2170c9e0cdc7a28678a7731e343d853b7842e46fe19b8354889311248df53b58b3216ac6a053b38cae1c5c36853b1841a44ba9d7c32305814eb617b82c08897112c33753ab8a32192a9d4c18513754e9e28285110ea94e9638b903c9b87370c4ac53a387da306a1e2c33707894e861798754a73f14142a0532b87ae4caa9a1d3430f654e769ac850509e94e6e063840a9a6f181c69b4e978f163a5a9ccc3a707254e5e1eb89dca72b245c47e913ea7270fb48065391805200ac14e80c926b14dbe06280c726dd4e3e17581bf08114e360c28eb4a71700ac0108128a7131c5c6b453878bf631d29c2c53501954e0e3c187e50fad4e0617b8418a6ff4b143d7537d8f2e0fb43ee537b8f221ec29bcc10b030a069291dc6570f1a48ea9bbd19306354dd61f3834123160c6a9b9c8e1120d4dc630791ad06814dbe14e802d26b14db69a8931ba636254a9b5c5ab0b5e33929b4c5ab0b5e339a9b3d1950fb94d9638791c8a6c70fb45bf536181d215029afc3c50f694b3e3c592cf122d4d7648a9355924a1d029a8c7930e1e1f6a9a6d34d1a614d3e658870f19554d363878d2a99eb1c2c38b8cf4a6971c2c38b8d86a6931c2c38b8d2c99ff18143038cfea5fb16b497e53478b3e16d465b528da51a10629a1d23512754d062ab8780a6734ce46c6533d9de2106299cc6051af14cde06c8e04a66b497c3d85035a06a3e12999c5fd1abd27763c189dca65f03140f3532d9d6a464c73846d98cae1c5c36c51ab8e1646aa995c31f059133ce6798cf8a65314c42e6864aa64b449498c53238e164722990c05909e94916922911ea63f24444aa87dca63b119c11d8680a63724f41a053198e1e40f298bc1b501954c5623384f4a6270f9c3f953119d4a46da987c5a90b5633c280dc45520354c263c5912ea60b115480b420184020ba414e53018b5216ac2ca8cd2a5fb16a42ca8a86a5ef167c54b52f186420b22977c3f5252a4bb695987dca5d71c3c84e52e98b5216ac5d4487381ae21ca973c5b923353b063cb8ec09e471bdc7914e2d846238b2708c0f71c214b2e02192caa4d71e4c93551e78866479a822c061208924fe068893e906b035441a52c18f1e4b02722c0e71c8949e60789278a4f7018493d5043806e410a972c0d3011d40ee172903a9c83034c720491f8066247a956c4f9255928661ee8a1882cb06dc0b251d5838647528f7c0ff23dd4b8e1788ff2a5c30fb48ce52df838e215292cc07d0f821f0c04092589de71bd47794fcb87b63f2a86bc7e521ad0e8e09183a29b631b8c6d84b6d85d22db2028c051047d49be358926ea5bb01f403f8eb4a5b7145c96bc2ed01954b56289857d1d014b4e10b82aca59f24f43d84ebd9d5a085c75e891a9317262c96786fd13321c144b8830103be26024c5c98b0bfe2612968cead13254b3e03d807f259e266437f86f30df625c44c9898d1d5a246c43f82aaa59f1bdc4c992cf12ee4b4475686ab13194b4648d887f00f601fc155870512e14b3e37b899301021c2488d8915124a1d0a965c56702314b2600e802b08d14b1e3a2900f0f694b0e89380668dcb144417686e50e6946d60f891b4a58316642a2857499e71c3c3858cf29f2b00cc7ca52bfa40e04fa95ec1eb05b6091a95cc669005d46ae3c591aaa56b10ec61d52af8fd61d52956c43309814aa634991dc9b5f08046d74f95819e3e52953c0ff24f947de1ed91f6a4a71bdc33584d10dd13f261ef87e924a51cce01a8fc883f307e412c47318e6203243994a1d8c9e37f43878a1ca54b217443252a38b3616842d38d208e9b01343a651678f1a193c8b387b0a47748ec3d8529f8bea4d628d5d1ab0fb54a7643282468c87190c3eb529386da3d72948c7710efe0e723a7c1a30e9d4a3692f87b4a513033c1c5491d854e07ac167839b123a103c412885f24ee410c123835106da0f0a943c1b102714a0e20f8402a5030c0420c527f83461f5a93dc07f03e21fd293cc03b022d49d641e8852a48725043da4523a486148a939c1eb048d) (ReplayFast.packedGroup 6 0x402aab3c28726ed08a611495532acd55a63d3954f0f0151361f3944caacf047c1b253c9a79231faab2c8fb0da550a621d9552a84b50a4a125563a19e41d415090b2aac30f9c63f555f873255760818780aab71ea49a055598dde1ca414a5557823e00baaaacb250b562c7aaa9c347069200baaa7c34b2a9d55465978b610b522cfa3a4c7490dd5553e1a6802ea8f351e454285b9197551e62d985ab151551361fa8c049a1b181c69f4cff99fe3432a20d44d288251e46905525831e17e21e7c3e70fbe4acc1e7550baa165492aa6c7a90aae0d343c0454b8a96182c8d2554b8c024c6aaa4c7a92379551e05084f0aa8b051c1c9554382460daaaa0c77f0729512e1f392ed079d5116a258c26994351146378c7f0b523282a22d4450b5e16ac632548d87ce1f72818ca4d0c16292a55acab520614bf61f383ca9a1b34043058d0c956b05647c54aa9a91a2ad43058aa88b3b4bf42ce553f87ea2fd2a9ec18d0bf103f61f383cb25661f8207dc0fb01fa1e02a6ac78b29a954ee05e80c703cd54e61a68394aa6f06ec31553779ce20f9c9bb5531a1360d023a4c65f0df21bbc28883df045e0b043a49530aa6b0f9c98c55338ab617d2a98c3df05821aac8a3552f87ea2dca5eecbb90bfe2f7298dd31b245954b61f691c8aa4b549463f550baa161664a8585b314e954ae0ec9515aa2a16642d98aaeaa53169c551550b98e2169c5395509aa1654242d8859b19a5549e69a8add0b363572a92cc8b0b362a0aa69d4d309e1548e1f69128aa4329242dd8b98aa3f1e2ca8ec56327f5546ea8d85af0b6628baa8dcb1f0b7628c2a8cd5190b5e16cc5485519998216ec5504a978b5e16ec54b54e38046538aa8bd5170b3216cc51955179662169c51855159a0e169c5505513aa2616bc2cc8cceaa2733042d18d06aa23317c2d18c70aa1f13743eb550d8b2e16c4525550b9a162a942d28cc4aa132a542cb8ab2aa0f2cfc5a5859b1481541692b8354aa07300453f8135190d540614194faa9ff0a9c7ca54fd8f26355aa7dc4bd0dad53e65b5821717d553de21d8480a9eb194436854f3826a40aaa78c30129c953be2fe8b54a9db17f45e854eba9720d8aa74c3ed0825539e3c587af29262512a72c70b20224682a71c01b0252429aa70c5fd179d537e3848688a9bb2dc410b8bf0a6ab44ac9aa54db8bfa2c429d5c601275553661d790d6a9af0c04a0d54d58f2a1e5c61954d38a1e39f2a68d1fb0fb9533e1f68dc326f9234e97a88d2a99b20246fe54cb8a8e152c68554c98a7214ac06554c78b3e340aa62c7a50f024ae633392b8a9874c6ca0e52478f16491aa60c12b0725490e9218676a97f0b4406c91d8a97b17fc68853d38fd64f4aa5dc6071299405e2cf85ab16613d167a29016a9730884118802ea96f0cdc3cb884ca8bb1ea4a2e54b58dfa13d27c4c5551f1152ce38b8d2ea963360c2ff8d28a913522488954af91662082921c90524854e569ca948aa95752ac3da523f8f2248faa56c7af295744b483654a98b66166455454a783b6032a86ad0d512454f361f6870b279923be15888ef0c295296a528d6491bf044446f54a58bfa347aa51c6510a8a236447f888b202e15a41ac51fd860247f25a6cb4d0bfa2cd2a50c2610731527e385931ea93b17fc692549b866e04441ab54998ff2140446484c09c5f0154717549793ee41b28f8d48b23e21f8283ec5cb20f952561068362a92722c494054918c0a181c69e548f8bf617fc599548d8c0a181c553531fa63e522e32886d296d31c5c5b45489a0da21fc484548799ae17f465e544f8bfe513aa3fc5ff28fd50f62ff943ca90b085c8694e479c8e1d1220bc301082d22be4578412a9071054778cef106ad52062ff8bb4a86317fca185359a6b213baa3fc5fb1a1d4e162949384a8fb22541bb45a19cca1212027c04f025116762ce8cb70b422a12a37d46f1992166c54553478f1e4d1aa3dc0bd0c55344e6898d1ca8f316dc66248af901a22baa3bc3b914310ed61da8a18a8eb15543c054738e165062a38c4bd089a13b2a37c5970b622aa22cec59d0b6e2a5aa36c053034951ae385937ca8d31e4c666546786021d0aa32c8f91245518e088835aa8c31c2c1809418a8bf0a0c369500fa82e403c8db545d875a46f2a2dc70b0e8151662308680a89b5134a2053f98b5616bc2d98a8aa027404c3d84c358bfa17fc61a53eba7d64fe2a2bc7910f1a308298ac701013a4c52a2ac7970fb9514e3808021013a119c9ce54518cae1c5c369544f8bf632e2a26c5ad0b6233a2a25cc490b52305aa24c70b2251511e19b879106e95116a228c74a5d34ba45d48bdd0b522ee2974d44725d216d45cc5447973e16bc5d754458b6a317aa21cc1d0b5e3032646c5ff0bfa3232a20cac9152a16a4552543f8a12132c27654378a1e18aa833c083011202dc0619066a86b50dc9f394318bf62eb29a3c6570e124f8a980d43526024d1ca18543d8bf63452a1dd435260250a455292a31a1550d6a1e943b286950f66808d210b4632eaa1dc5990b5e3322a1cccbb0bfa33528ddc0e9237550de9f38baea86b33a42cb8d48a8670cdc91d54319a1616746624abf957e17f4552542f832e13caa16c66304461a02a15c6570e121b4a5ddc6070c0a2eeaa14c5b90b3e16d45435427816e02fc0f35425a84a169c2dd8cc8a84b2a2c2d18aa8a847))) (q (ReplayFast.packedGroup 6 0x1f4427981d7194257bc1f6947d01425ab63c3878325d21e14aa882172d5734a49878d82ad4b16bcb52566f875a59bab54cce1261e32f2b53c89f25295a962da8d18ad471e1420e56a1874e0e5230dc7630ed206ec0db85908a5f186c297569f9a3616e454f569d94b2085c568569b8f061e1c1e18f0aad3316ac2d98ac2ad2f16ac2d98ac68b930eb42e4569582161f4c85356938b662aaab48c11115b95a3e56b811117d55a363c191211ab9136606c84d8ad171e9c1ce568986720a1c1e85497a92e263ab43c6f92d0b199437550138cae1c248095683877e3a829d6c3e32232104c14193ac812b0254164568185ee4d72a44c287291159fe2be8a16acfb0f7472a567b81aa4be2ad5d5ab005d59e628b850f1cf159de019930ca4ab035416681ed006e0a84183925504355906b2092f8aceb1f0c3eb5673a29a16bca03567187ea0cf41e5566f828e060ab36c70b0da5429633290a4acd7002406b806b103e235cb34c4fd2689599e4328eb9107d59961d08e54acc714dc27656618e4a39e2b2fc08705da544ab2ecd5715ae166c697565b85b60932aa0c7712a8159661fa8bfeacaf033c035565585da0a72b29c50709054a5e88c83e3252d594644c88e706ee593e3af8574ac9b47ec883564b806e01a2b24c0f50275591e07a818aac8b415414a564391ae147ab20d303060d58fe24a92b4ac7b00cc034563b897a17cab1cc33d079958de0e2815289b30b4c26c493f8d9e24fa8ecc07f059a0a848ec5635859a0c3ab19c6832c6307ac124562f917a20aab16c3df0df24e0ab15c0e3036e079aa10c1b72841561e07f9586ac53038c0f356279afa348c2d58d94ac4b14342218484abcf1bd4af3562380be01841bc5621808e0a02467c6ff119d587e1de93d2ac3b03dc0a8561b822247e2905c0d5241601aab0cc1df0785585e27c8520ac2b016411f5613aaa600bc08e8364ac231e3438b87daac1f582c51b85ab1461583659f8b610b5a2902b05c5b90b662cd2a83d5172a0d23ce30a818b243223cab04c7c10dee2772b03c70b26aa41b2879c70f1bfa57dc89583e1124a43ca493c741124e19d2aa1d1292a865062b02c98f2a870f84aa1560385060c6aa5fc4fb036652fab00c3e104820e52affc90b12a957ce1ea95f2abfb0f5411995f2abf7135c2f955f98e8606cc1fd95caabef4c644fb8dfcabeb085473851a3873e468aaf9c39f1ca9572e06c84fb23b14d7632889051222572c33b46d1a6ba1b42af8c0591fa957bea218ca125d2201e3cb8806993332642ff8c76a49706d404280e924954d1606c9344a61b017498655ed8d323ceaaf5c08705d2032a104c299052a08243744fb5806a3ed2af4c1a90275106e211841b0fad579e32f86eaabb3576445555e5a11e0dc487055e381aa01aaaf0c81b00d1577e94a95dd913e576e455956ca2db0cf48b64245848a1a2aaecc89f2ba9575e10b8dfcabab0ce41e655d38d9a1cd2ae8c6330e81573e44f83caab9b0ce446c4f979f2e01aa8b9c33d22e5572ea45820d05060b02aa1c2f7085d208e0f58823257928763c98a1ca14b1bcc8524e75814239d298ec3dd2a85483e382931ca2731bdc89c416581ee05921d8c7a30fca0ec4add491d819e2472438c061241d0a2616a887083270a240c955c9891600e403455c790d2206c03380070491414603e9050ab8b4cf43074325864a0c5406555c38bae3c52ae0c04900ed28061ed8a00ab7f3c543eb55bd87b61f5aaddc5cf0f7d56e61a48364aa2703a4942536b8e0a44da764cec90f613bc6778956c9983544c30b8cc08b9301d40a385c9030533069b58cc10b6a3472adbd0051f0a056481555b58c0a4672256d0c920e23f74256908eab670f9ca0d55b18106022427955af810a02242fc5439a89e50e2ad6c39704ba0e72ad5d54f2ab556a619c83e72ae5568ead18c7e8cc7198c11182510696082aa7ec77d0ede0e5aa22c78b29f9187e2f985f90c3e07040655443a8865112997c0bb265d569e0da91c2ab4b015c0945409831e046c0d24d0da81234346b354758f5251d211ec2c705920c5c14e4229847a08a2ad1cc6f0b2e322aad0c717210b195c842536787ce4d9c738559f850e3cb2acdc287055155fe0cc928aaa2354442cc85af18c14a2e30b89baa2ff45fc369484fa516213a9a0c2a10825429639286eaa13f0a8418d50698f4a4d0282fc5ff16c1274684f89d120bd418e85690c905463f727eac0892afd3f3e3e1959a9f8b3f148528fd5054a41a27e2cfc505420a9c7e74fc59f8a0a8c831559d87ce0f32acdd54f22b55666427928b0009565e58685ff162556564e385f72b27142431546d9850e1b62a99c18f2a6556461708298a2b7154c8ad558f85c20b9c375558d85c20a52ac5c287079556268388fdd054e4322ac3c1bd029d4b9601f92e4ab0b07ec14d5583837a03fc0a65581837e470aabfc43d005d55f6077813aaaf70c9c164557985d60a72a3ec78b0682510c49c833728f955de9ad8004aaeb0e641ca81c3029d1d2632f8748a887510c2da900aaae7223c1aa45e9913e24c42f483cca9fb1e54a7e422987ba08a2a1bd4370bf11cee179873aaae3144c23f556f8f2e3c6aab6c3e70829255e1d1834512ad532e26784ec92af255c1c953f3a9964fcc68b4807a37e201c78d556b831a17d2805cc07181a16ac60b4ab5956a) (q (ReplayFast.packedGroup 6 0x25408786730f062a941a089451162077cab68a728ce70254085878302b6057c46d8805008e37046d68673074e0e04ab08dc4900b1f4c3c1878703be0694435836d1009236e0af815b012a042c2dd878b068224e444a88db03be21ac78d8c5e91b71e1465e940b01422c7a435c7d3034a21ac13f8dad1b4a09a413a827b254e36d46d98dbd1b8a599c95e486b9b8237dc13e827704d63b9c74588331d5d20161e195831c8519ce3c187872c3237022dec20d24d1043e04a87850f061b1c0878a9d154a2a8c35b8a9f06a7193c3398340821f043c1a986b71a090d4e04a87831a161e14681940b2a2e4ee44a288b106a60bdc18f84192a150d4e3c28d030f06342c9ee820d012a502ca8b87d30fa249a219dc61b03ba0fa2087c6c70f061adc087810d090e1e1440289e91a5234d42de8d2f13ce1c3c47687930c9e0cec3fa83530cea202647f88f90d110d4e3278793086a49ac486912b12620d4c6fe433b8f061e14694833b11d520162c986b70d8e1e143e58341127244944028d231a4e4d44300849f0c952016b4a86c70d6e043c08684870ece1f4c3e8940b100a25dc59c89db1012194469593d5041a21ac37582c10dde14448a3486b85064dd40ef8c7890130d0449d912b12721e2c33a912f06a6084c46c843522f920161a0894112161e2c3b387d10c9e19cc59e84710d121c1c9a48d310dd620061478ec48ce72504485926a8a5f202433a43e98f9614bc0654119842e483204ac1d7012a046403896a3012a09fc3c18119285e02541f487850d9609dc135827d1d1619cc78587850fa61f443c385671a062eac10b9269166119ce02086831e1612247888eaf1dce369c03081eb059e0744124886523ea3ae441f8df709be3c3471a80810866200407780f11c86478473543e9812a0fa413f8f0a87d3025408c942f02ae1e143b587830f0e159c65b8cc5173232f49ea82130ce60d4c13f86cb04d609f43418eaf2a923b9c60382cf0f2209243d8886510d224ec46d89310b7e17ec0798435100902560ab95e9285e046496583e910d602540fa806d102a487c1d687850fa61e0c3e887870d9609a413a827b1e6a159c6628b9918be32f460387910f62502c49d8945163e227c45893ac9e6b1a0c75b8e930d2657bcb1841f5891a123c79a4095823257a41f4886b285e055c3c28783012a123436586990d2609d413d86831d6e3cf47498eef23da449c399409582ae57a4a178119259601b440d88db102a487c28383e910d61e143e987830fa21b2c34c869304ea09ec34181f51d6e3aac2b38cc318be16fc180862f012907d63c287832bde092412681f503d63a4c2b38cc5216e32f2af7c2dd059e3c0a961c1eb1e9f0b3c124486ba85e164c3b1876910d605b469d85912569382e0ec930090d74b2c3e896a300a601642788f5102ae05b47a7848f00da205440b881f2462487c75c88d710d638dcabe869304f602c475193451d0d21ae34c86830d2609ec4358eab23da3c0a435c83f10d6382a7a7c6831d32380c34c869304f63afc7a78ef72cce47b21f4d5e9285e0464965815707d21e143c18f0b0d961a0cb5186930d32014c02c8f1d1d5e37dc74591ed019e4b0a1f4c10b0b2657a4a1781192596055c3c287830f0e159c2468cb7198a2e6462f8cbd00da59bc40a86cb180e4f5490f86831d92084c1f482490d323abaaf4c11927b657a46e08dc90ace36cca1787850f061b2c34192cb02ae09a413d8db51b7a018416781eb049221944348eb911b657bc2448dcf2c3e20fc6d2561f89be372c04084330fea03bc0b68dacabdf1e143c186cb0d26376c6de87d30fa21e1c6618cb7198a2e6465e85bf0e7e11eca05862f1b9e025658f80950a8157a69ed8db3285e04643c287830d961a0c6e0826904f636d46de82cf03d609244328eb9107e36940298e16a7b709d46e052cb8f0a00c401a80431c2e3722475c2132419221e2b28d188b83193c9ed43eb84b20a0208cc565110e00d4443810b2bde11cc2e4942f090e055c3c2878700da205c40d840710ba236c2e094570f6224ec4a2912b11620fac5d98bb7170e04645d88dfd2502004c10d43eb80ea042caf7961f0b1611cc2e4848702ae221c036881b11b61704a2b81d90f6224e444a8817080e205491883eb2bd203bc09e92cb11d557a624f86371c9d4b2e0d7957c91d70cdc1bb80ef022d221e03a810b0b2657bcb0f858b03061724a17848702ae36b424c849f04d209d413d80ef1b92373c6da8db31b7a221c304916111b64b2c72f95e9027a24bc2e0488781b207ac16787850f0e21a4443824706e2371496f8ddb0e7e349c5db821706150fae3c18785183a348468d8d1918ea16fc764916711d6236c1f580432462206cabe806d1b59587eaf7859300ea121c0ab87630ed216440b6961f1b823c6424f803500da3c4440d863511b616fab0fc56709323c2aaf7c56503b250bc3c1968d2bde342c35b8d05277224e4892863126a157be2b28d00a8fb035cae4542f83b2164c3b187830ed21b1c98086b128fa1644ab88f51087650ba764c7911d9150be2c987832602186c2898765098e1f44a17547d8f064c043e587d10f0e04ac0a396af28fa141c28a875506460cb4b5695eea8fb1e0c980814728861e1c974812b0fa651f41f083ed2c3e3282b57c6b11e763d443c19301028e510c095878725d2) (ReplayFast.packedGroup 6 0x414c736555baab64812b68c6f71cf10cbe19787349cdb3e7c1678fa305b63e9c1658e6cacdf06ccb4883811f4d590e243863509f63f9cb21454980ba18d427d8fe7118a1522439c03910e5229e453886ca60f13f42808fad260e3eaab2dc4fd05be496a942c2e725094afe0b791d690930dc495f965a837b5b3c0de88491f5a031c2458fa91e761a4cb378fb2837b21247d681bd09f606ec7d85239804201da0dec8491f5a3f9c0de96a31f3e069cb4681b503723d7c7cd8fa700fa0b6c8b54fe781ae5b3a0dec683037a3d7c2538849018e11fc7a88fe6837b1a0c0d380c7247206f423f8f5108763eac7d480812da148e6b518f9f05b648e20dec683018e128c0de96d59e763ea20dec03903795b4601c930cad6b0dc495e4849ad9e212491cc1b91f4d212642481b71f31212606380b9247259bcb5a8fb3096a212291cd6a31f3e0dc4b68884b23ea5a8c7cf8371034e48e495e80d51f3a09c47d151c7a38e4bea0ded6b52d463e7c03081a7245e01f47cd81bd037e5b52b6bd05505395b569988fa6ada70354b6756d1836e06d47cc8db71f355adeb5b8fa6ad9f5a347af56b5836e4022b37c1bb03723ec43ec8fa6ac97160c2eb56318a0613f42808fb11f5a3eac24e967ea66f12d4423505385a6414a131c2631f49481628a84848ff7039c3fd505384ca3e8a7e9cfa30b6f09ec7d245239f661cfc27e80d90d060b2c064856d08e616dc7cc805f035e3f0c7cf82e90d3a3e8482988f50e461b3c3ec8fab1f623f4c2be85229f8706bc02f83711bde496c34392770026093a6f7c00f002248122dbc4792cdd07c603f81f123e5148e14185a91f6615b42c586171f321a0c2f78f9b0b6e3e8c0d48fc30bba3ebc03f82cb0176148c7d6914b0d5a4fe40ab8dee8b6f0b2c17182e51f3e3e9c0f883712c61148e0d4805f0e7e036499b85230b6e4142b18c24f240e474299bc73f266d16a67d980bb09fa140c2808fad1f623eac2be8faf0b5233063328fcc8b5311cc8b7861722961ab438e8cc119f636342d48d3285ab3e640d88fb103523e6c341856d03e23ebcb188fa705ca3e8c1798fb30f4a03240608de11bbe11e416a96b31f561b3cb5a8f9d03fa00bc082915eac630b2c05d81af06e2093c4349161027e41040ab80771ebd0b563418283018237846ef86cd0e5e1994b4396b52bce1e047ce955311a109563418faf0596013402c8f5f1f3a402406b848f2c96205490f82551f420ba4b188f9e84ab3e7434182d504aa3e7aaaec1012ab90b560f682d504915b366f08ddf09f213ec7d58fb1040a5892b20c14d1f3137d616682a11bea5902b65c58b1f615b2639f830aad8f3e9412e8f9c84e709cc7ce416d82da3e92893d12704995b1627c84fd1f563ecc3499624ad87127c61d56c1848e449c97d52d982de4b627c8cdc71f215afe0e2814ead7b004c12356bb81ae01aab5cc2a106150e0e1c18fa4ad6f0dfc7d2526180fe4982b5ac2a112255ace2f7916ead630b3c0308937117e07a40f8829f1b563e82139c2731f495abe001801113d94cc67cc900926615ab612e8fa4ad4709a47d2569192f203fc7cd81ab23c63e9ab46c27f1f4959be23e96598b1659363ec8fb0a8f33bf4aea544189324aa29fcd44128f24fe42dd85b51535587e2d985b91a31586637f832313b5585e1f38ca8ac1b0f9c1fa8bfcac170f9cb2c45818b0215e43c0458987ce0fd457a42058b0a162410255e987ea2feaaebd60f2c1955962a98ee8aac3052c3d48590aa93235c29040db81ae036cb0b5517836e053aa68c0532d4551a621e8468a85f0f9c52d540796f62bfc10b8c4081cb0394ae053b98f2a51a2496c05712594b7e09190a6a597447c8c59118a0d7020c043906a93bf25a42d989dea54f259c2d989d8a46f593497051db8112021c8ed51e1ab360a1cab288789bab375437651b982b23ffa778c3391de127c64f886071405419e380906708c656c28bec7eb1e1d27ae4fe85fd13d5433606180c10112021c8664ea187ae3a828a3cf511cae13c285bc02d00560d3a7a6c22b26393cd6163841105913c6ea03913e9e1b13d4278844d097a3d32690c4cb0c3217ca4f3c087011221f24edc3db04560b02486c3e729a255b247cc7830f0e2fc4b488d3491db038c81348eba38e04f246dc0ef036204ea435c41f25bd201606b80d51ded07ce0f581f306a919ce3c885bda46e46fa087c75d06a902562b280950f0a1e0c3c3810f14922ee45d885bb17321b1c35b8bb706a62eca087c673021e02543c287d30f061f444028a9d154a16d454286b7153e502c9ee85bd146120163c1810f02be16dc2dc8cc5100a129c6e048058f061e146948673021e18bc04a87d30fa209fc13a8db3042e49a4b064673821e18bc04a87850f061f4417b8673100a16dc2dc8cc51a5234d435b8d2f0c9e21acb06831f18fe106472388ab0a3244ac33a80a1237121ae10b8dfd2256249431b8744900b025408787850f062a7455285b5150a1adc54f82f728164ee45188945063e22c420c8a728ce71e143c183230ce62a74552940b146119ce3c185b70b721b1c662410f812a1e143c1810f1536348468c85bb28f21adc68d867305ee4ee449d8945225622c420c8c75063e575cb074673821e02543c18d2115361e1468c940b2c16042c3e987d1014244540d282c905060614106932c821f)))) (q (q (ReplayFast.packedGroup 6 0x3e947d992e31f3e0dc47d382f3250502a615e80a9016213dc001868303c23e6473680ed00564bec243847d0ada152409d42bd816207847cc80ed102a48c409d856d057a5b147d642bd805613dc07680b103c23e6440a9231027615b424f847c849f3e9c7ec8fa0827b458440d806c800700ac09e847f11d600ac09e847f090e12140f08f9900463f9c0018fb10afa093c7af9009057a02c40d78fa720763e8c24c8fa92b92207c46b85210aaf1cf439f8abb1f6510967f38520857b00ac09e848500063ec42be81e1049e3d7c8048fe708fe121c2b68f9901da471c09d424f805604f43fd40039fce00ac09e847f03c23e640d884fb0006129c7af4003805604f423f8487090a15b40f08f991cda03b4127813b1f26458400195e0849f00ac09e847f03c21a8a09ec13906da07847cc8029019209647cf83711f4e478c7d2413983c23e6473680ed005604e427b85130a1a141c7d88fab1f5a06c40408fe70d0e15b42b78faf027a128c240413d8272144c7d881e11f3213dc0d885071f5a3f9c736850d1f56020402f8e8923ea1a0c34c824d1f3d04e6b6782bd1f46093c7d6802b027211f42ab856d08fe07847cc80ed037a37846ef813d0afa3ec40d8814122c217b40ab8fa51ff6191421291d68bdb5b4c34181e11f3239b46f08ddf2b8e3e7c34e86a1020a3ecc7cd850320a104f615e8fa32da600ac09c847f0d0611f42ab916503c239b42c89009027a15268b095c7065f1a647cf42bd849e3eb4015813908fe11f401181bd057a03ac1c79285082216a2127c02b027211fc341847d03c239b47f385491f6215f47d7968d1ebe17b409e9009091e3e8c4259161065e47d440d8f9f00d2001c12745ed805604e423e85491f6215f47d781e1027a4584804848f10361f222a4cfe7005604e423f868308fa155c2b681e11f3239b40768de11bbe06c427d868700fa37bc7cd8f9f020a1a7209cc1e1090e04e48b0881b2d1a3d7c2a48f9f065e3e8c2f687c9ada64bea197c023037a37846ef82bd05c64d4c1c79307065e3eb22a4d68d1ebe04e48b0881b109647d42438e6d0dc215247d180a9057915262438e6d0a9201aa370d5e30a93001c1234139890e07847cc86e11f4e04e405380b1036206a47d88f9b2d1a04140838f5f0a923e7c09e87c911d7127c7d6413d83c23e64076856d0afa402409e47c9857a3e8c736802b037a37846ef84850d061a6c1268fb310da1cfc46b85250c5e18aa2a4c0a705de152209cc1e11f3203b409c46e183c23e6407681af027304e4351d68d1ebe17b62519008857b07847cc805f1cda03b401585ed05c60b941708f9f1f4e3e840d7807f057a496c7f38fad093e11f423f856d0d0646c490391b48bdb008c0de933e8a93008c0de80cb03c23e64076802b1bc2377c0d881a91f623e6cb4685ed020a3d7c34e848508fe15b42be8487201223ac97d432f89f23ecc7d586a10dc20cba15ed24924ee050415e91b487070964242836d0ada4742139c371048d078607f8f9b03c209cc7d982f305da1a8c7d3427381fe3e6c0f082731f460b947d382e10d4509ce1398f9f01fe3e6c0f082ef1f4e0ba43514273ada60e0c0f080c901fe3e6c03e802b0a923ec428187c91ebe09cc34187fb894e11fa139d6d3244a09ca3e4c38301fe3e6c03e8e6d03c203240818101005637846ef858f0e77121c8af458fa2d64c3434180392da91526015854909fa3eb42c596c28a935b4cb67838301fe3e6c03e8e6d03c20324015858b090a11f4341848722d50e0e0f080c901fe3e6c0818101005606b47d88de11bbe0e0a0f0c0ff1f36040c080802b1bc2377c2c781e1035a3ec41c1c58b22ba12120f0c023037a163c0658ffb0e763ecc3fd8fa30e7e13f406681e11f4e0e0c7cf80ff1f3601f4b5887c91f56163c07f8f9b00fa0404736802b0d06589423f858322e23cec24f84a71f5e3ec47d48fad0a923d7a3e4c1bd03c23e9c3e4814908191f2639d8fb30a0212f401181bd0b1e032c06681e11f4e0e0c7cf80ff1f36040c736802b090a1a0c7f987c91f611cee0de81e11f4e040c080802b1bc2377c39d8c3b0f0210340a48e4c987706f40f08c3b1f4d1cee2c781e11f4e040c0808de11bbe1a6c39d4ff380fa06b499389349c9b19949024c3b872210322c7c3831f3e393461d8fa109ee018407f8f9b00fa39b4289850d0a2a3ec47d58fb3035a17ac367883704ce163a726d68d1ebe03547e94c3b83c23e9c61d8fa507025a4261dc50d01fe3e6c1c18f9f00520a747d584f700fa39b4030883704ce1b342c785eb0a263ec22c7c4f7098907860f08103020237846ef869b03c203fc7cd802b0202040c0148de11bbe0f1c7d0829d0dc61e042c792048d470f1c7d041e1804606f47d981e1019a3f9c0658fad0a1259320f0cfb303c25964b26802b1c9907867d981bd0d0630ec3b787a50f4e054c3518fb300521f647d881e10a1e59e437886f90529078601181bd0196078431546a381fe3e6c0d583831f3e39b401486a298771a0c7d980ff1f3606ac1c18f9f0206040473680291bc2377c3c086650d470a747d09261020203fc0158023037a140c27e8fb11f5a4e148b88c3a87070e0c0818101005237846ef82590d3b1a7435187809cdb0b2c8298fb3005239b47f98e6d04c63e8c16896b68dc300ac01492e30d421b841a6955aa0a7) (q (ReplayFast.packedGroup 6 0x3e9c12781e11f5a5a347af8fd32d463e7cb69825d1f3206c47d8857d1f5e402424792fb1e7604da12ec1e11f5a05b4b518f9f1fa65b4cb468f5f0b06162c7d78fb1091e18d42ab88d50a3d081612781af03660812127c1e11f5a05b47e996a31f3e0b3cb468f5f2da6000c0de825d1f42093c7d48039091607c498688150102004490f8fab048e14341b68fd91f4e0dc47d289791f31093e12e8fa1010e07847d6816d1fa65a8c7cf82cf2d1a3d7cb69805d037a10ec127925b01023eac2868fd901963e9c17682890d06148cb5782bd890e285a144c0811f56143479d424f84ba3e8404381e11f5a3f4c0de824f051211fc7ec80cb08fa3e9c176852285135a347af805d1fa65b4cb518f9f059e14347d585131f62412c44081e11f5a14547d9873f061e103c12e8fa1037a0a247708fa68513144c7d885150fb23eca12ec1e11f5a05b47e996a31f3e0b3cb468f5f2da601740de807f24c2496c341924f03e23ea421d824f23ba11fc7d980c909b2103c1f388511f4d093eb468f5f1fa65a8c7cf81e11f5a493c0f88fa9090e125c2ab41f18072122cb5d41e18512141cb468f5f1fa65a8c7cf96d3037a093c0f88fd91f42097434191431f5200e40f088c9249e49dc033838d06e5078624f850704ba1a0c23f843103c23eac7d981bd049e07c47ec8fa10d9e05b4261425d83c23eac7d98507037a093c0f88fd91f421b3cb518f9f02da000c50f886525ea13142ee81870579093e0f08fab0102141c0b68fd32d463e7c16796d3037a0dfc930825d049d0dfe7e996a31f3e0b3cb6981e11f560204b468f5f00ba05b441b82671f663a3444085070b1e127c0de8683228611fc1c38fa908623ebc01c922f02ae0dfa12ec16d1fa65a8c7cf82cf2d1a3d7cb69805d000606f449b8935000e0db41b8922f04ba3e620f8cfa70a0e06f40d781b31f323ec42c5863f0c5507861c18683093e3ecc0f08fa7142e05b47e996d32d463e7c167856d1f8659647cc41e18886141c0b6968d1ebe3f4cb518f9f2da606f47ec8fa1093e5b0c7a8868309b6287c0f88fa9243e00e440a95e3091a3ebc2c1967f1f3206c47d8416d82da3eb40f085a11f6614047d58383893e3d420b6c5491f623f4cb518f9f059e5b4cb468f5f02da0e0c2f68fa709fa13e47d98fab011225222d0c1bd03c23ecc2808fab249a13dc7e996a31f3e0b3cb69968d1ebe05b41c185ed1f4e3f642d4849f142d07862a48fb11fa65a8c7cf82cf2da65a347af816d070617b47d381e1129115267e996a31f3e0b3cb69968d1ebe05b41c185ed1f4e06f427d850309fe3eb47d98fab05e649321c1c4f7037a58c47d983831f6213ec27f8fad1f5612749268f510e56211a1c1d6311f664b542be8fa907063eb424e84258d2640ca1c1d68d1ebe00e40588fd32d463e7c27c848b2d763eac40a84252c4905b600181bd02da053c2c58fb109f6140c1c18fac890b05b40a7438d86da000c0de8157026259021c2c16f029d0e0e1448fb286ff0b4c8eb840f061e1c24261437b9f4a59bc0d88f9881b7122c06d84332d761c2440a88b309850bc6430881c84c7032c013847e84bb055c0a64205ad963e620fcc26304ba3ebc247851300ba06f46f08ddf1f460dec242858b040a3e6480487c9102a493c91882f107063e6c04281f901950bc67f382ef05d20bc47d38fa11f6606bc03f965a86f710ec7d4803908863eac12e8faf091e144c7f3806b01b61cfc7d982f10a9109762518f6e83f30e342c98003037a3e8c7d281f902ae20b480441f9800607e44188f9883f3205412e8fa7246202f46f08ddf035e07e41b6838506f604fc2b685a083f3033405d81f904b25b347fd425d817609747ce80cd037a0dfc88b8df51f410e36b638037019a01aa101c203071a0962343c5930006055c804927d1f49155e16796d3000606f4927927725f61b840ab900906da0532212c2cf2da6017434196af118a13f43498fb2826f3ea401c848f0aae036c7d5881f11ae207440188152462123c2c982cf2da606f42868f512c4a3cec2b68fa92c863ec42c58f990bda3e9c2ab830f081e04dc212883b208110960588424826f00e440a921f102e123c16796d300ba0bac1798fa11f6601fc1b984fd118a59ac09b927a8bdb3e640d793308a93207c46b8815116613e479d8fa90072036c219934509861cf4ae98fb2870f12348a18fa886fb197c34042898b6e3e8c7d283871f5e03a4b6987470a1617b41be8fa1102a480c1448f9f05e215221c3c0e90e8e142c99b437dad1a3d7c28580031bc2377c2c9868725f601ac8048031007200dc4bc8fa91f3a0e1c1be84ab0cfe36fa343c48d1f521a4c79d4289800606f490f837306da25e47cc83711f4e0bcc20f82888bdb06f4b2f4549837a1a54af582610e6a3e847ce86cd1ef50b5e21d944083f3017488b81f91f423e7403f82d7006e48ba197c6f905910af68e18f9a83c3000c012801b004e1a4c24f91de827317bc8a040a9ad463e7a053c4210805000e001832f2d1a3d7c001868302720db40f08f99005637846ef837101523e9c7d280a7036206a40988fb11f36144c20f8105020e3d747d08a1f243e205439d92fa815339b405480030d0607847cc813906e23e9c15e813906da06f420642bd85ca0bac7d18fa12da64982054d6cf02720db40f08f99005206f405490092c62) (ReplayFast.packedGroup 6 0x1c2c9aa913e9f571bbc3748d0185da1ce254dd0d50e8114463878510952f2a6c2d18a9695372a6c2d385b3196d2a6e5428599150d16762ce946f19762a6c2d28d009f53015c2344fa78cba500a7d2c0e703cd3e8e85b8e64811b595c067808c86b30ce41ac4fa187ce3e7e6e193189f3b0a0472ac2ef04b10e961d28e549f37077c2e94f9987aa0edc1b187730f7d3dae99288fe9ecb465c1ba4f5f8e1e50621bec6f506f91cee1f0873a9ebb0cf44984631929a18c48cd4f55807e116cb17808e821f085c895888d021e19da793c64d0eae43143754ee1849e1dec7804ed9a342394672889449cdb16e48d04e51916255b2726d09b234137d685189169bdf1d74a7d4de18b9641626efc3e704dd21de34f88769acb34d42ff8d8e9a9315fcb1b4d0b86725412054c501015130ee02b938b08d10a8e04582a313a12ace732847c93db049c08f92b89293014c6df49278e16522a487c0f11f6923ae27f8ff891ab0a1ca1548c98da641cc1e548bf9dae08e41c348af9cca1202438c7e9104d21ae3c395532aee1e0239ac7a504ae46f4aa281470efe1de43b5877d0b22389428981c708f2032cab482e500e21cd4140486187ce2fda42cc6f724512146016829505360bb4929484b8cda093a423c17b01c920ee1dc931c906f44ac446914f0ced20c637e8f24905b4e246b548278f823d5240dd1bf232a4df2037c72900dd1fee1ed955306d11f261ea95f300aa468a39dc28307951cd602a804b03051cae45787428dc30f6c11596648d0f4a8c34385b30b723402351d6992d3d143e044850f206d1a863e687d5085d1a1e95186871a911a7629884f48d0f4a8c2d68d0a8bdb40a480181591f0516dea488d648b4316845648aa50b2a2aca2d4d5b70b523fac0af8f6a8b5305740ad8f648b431684a548a9a8b4316ac97b43978ee21dfc1cb458f85a60e6a2c2d3d30d95155e332865f0d95152659285fb1645148e03d82cd054622fa288c64f124d13660c283c70bf212f49ff44c587b60d2408f8f26890b1e1cade44398e121d021c6d29b08110e1e381868087071c1caf3437f806e27b2145d671252a0a2c21c818a86f7113425e8e7485e70fd419e81350b4e204216ad29507ea061477c924685870a1cb384289889a4fa212ec6f70f4a1dc47808ee9031a0972133c651247d0976b3c862a84ab071c315424f89a638f2102c7052a8d07e668687da83c31c2432b91e0837b13ec0d988c482fb0bcc81c413787b23b6206dc3f5285d02c60248e50801313ec06985eb031621649158267104e1304004808e81570f548d140a988663fba009c7310e721444377400f899a5b42001c0a91f4a000c167827b1f45000e09b80db019a5a347af800300263fecb6284fb09fa003c7d88fb31f3e15f42f68fa510d63e9a009c00306da004c7cf820509f63ec405881371f32036c066968d1ebe5b148f5857d2011004e06d8ffb001f5a347af84fb09fa3ec47d986a103f1000e05480031f4a107cb468f5f037a05f47ce81eb01b6033405d80030026205490f824706da02ac2db8fa31bea3e8412481371f32003c7ae887103523e6a055c17d1f3a07ac0098815243e091c7d2800301b60334b468f5f00ba0e34462841f0155004e0be8f9d03d65a347af8037000604dc7cc80db019a02f4033806b20123e947fd80e703e23e8c7d480131d023cec2b6868323e6488c6f7417d84ea3e92055c07f00fa00447d08f9b2526091a009c0db026e3e647fd81b11f625a347af848b091e3ea496a8fae801f04dc7cc80db019a5a347af807f00fa02ac7d08f9b252647aa001c0db019a5a347af805d026e3e647d381af0006496c93b9249118a205405e81e11f52003c7cf8371126a09cc3418013236215b40be400f826e3e647d381af2d1a3d7c02e80db019a000c462881503c2093c7d440039f4e04dc7cc800300fe02040088fa11f56003c7ce81fb2be23ea40f08815243e09ccb568f9e83c3036cb468f5f03e23fea007c0811f56003c09b8f991f4e06bc06d80cd2d1a3d7c7fd96a31f3e0dc495e85ed03c221a47d49161095e46c42b68a16849f036c05e95ec840b3fec06d41e1807207c4245930d102a004490f8246826f036c07381370b063ebcb468f5f01b607842478ffa83c304dc2c58fb10b063ebcb468f5f1f4607847cf80db019a155c46a82051f5a13ec31a851e840b03a406d41e1800620c47d2416d8b3e16ac6384137800606f424240db849e036c289837b1f61036e12781e11f5a5a8c7cf8fd32d1a3d7c0de80db1f3206bc0d481b11f4e3e6c7d88fd9010a25247d08fb30e7e04dc0ab838d201220d431d890e826f3f4cb518f9f049e036c7cc81af1f4e06f40d48f9b010a06c47d889491f6607847d6873f1fb23e8416796d3040a207440196b91f4a09d47ce40db826e07847d6816d1fa65a8c7cf82cf2d1a3d7c00181bd02aa053c1b68157040a205490f8373048e09347d080070d06021cb12817d01963eac7d482ed01b63eca102c13703c23eb4b468f5f1fa65b4c0f892fb1f52121c97f413783c23eb4b468f5f1fa65a8c7cf96d3037a08147d38fd91f4204dc3418a1f243e205412a85831f5e1a1c1614255ad1a3d7cb518f9f03c23eb40de82051f4e3f647d081370d06287c90f881503e23ea4239824f1f3206a40d88f9b1f6202142c2857d0196095416a4137840a))) (q (q (ReplayFast.packedGroup 6 0x1c2422b530785ee4b8a97bc70327594b8e1ef80a10e0a0b2296dd5e520554b5e32785450f321154297479f8f3e1efa962c64f0cea286c93552bf8dfe121295cc8590ef63ba295ac44d0ad54a8e02b946ca02f1ba437782ed2c890bae17590d4881b03242064163a6fe03540b1470d8e1a146c3a04b41a02e2d042cc8b34a36f00ac7b18e2d2cc92f26042931697772eec8db8bc8a53721fcacd52939b1e4da468f4fc185423f026b0cd610bfa346a942ccdd0bfa330a80fd01f19894a0ea888c8b0b2e31fa7dcc07b01023ee293ec0bf08111a1ea3a95aa8b431a1c2d0527b8f861e0493ac55b0ab200ba934d0fd0e7e4322930c7050d39149627e873f0a49497e0dd864aa347468c7d552498f6224ec48a845705421b4a809c78d202548ce3c684568b2b44846c78d5d0b2a34d2917c0410eed48a624b8f50a4471be433682910dd546e68dc8f7e9cb70f6c72d5213a696362a7f3c1591fcd481e2cc95288213156c0845205810e4b6a6e6c07d1b99480e2b78bb4a3f702e40638540a36f182c5de509ba1361eba752d1b71d4a50aa1d4c39d07525afa8a8d57122a147e62d785ab164947ce2a98590a3d72d945b895f716d5186626a8618a3c7478c8f58a6f0b3229828f5c59b0b6630ca8f1ca5f1832169c61346198c3217da8f0c45f2995477e13b836aa3af03ac2a04f6387423d8a8e9c0a10e0a4e721c3c22f070d474626996d09fdb06147f651c78e0e21627b2cf65082946f63ac91f8a3173ad48c587ae9fdb576420a461d8c3a55827b3cf6702ba3fb28dac40905ca4e828d8c41524be0d028d1c72f1cf1045602c8114a33701f42f584ff11dd465e10f822d005d46560608408a2e30f8cb1c4849835e2122861d0df21861cfc872516b8672434a8b4cd8f0b5a34d28afc3af20b1456e63c871718f5453e1f39246a26f0f9caea50d58ee61dac3bc877f2dad43161fa826ea16f0fd48ce4fd38f263f4a139c2db04e53b8e1eb968294ab1c04771417b8ece2952058c17b0161428e0db92be870b06dc1c24f4d87723d32829c6fd2cc540463e0962c9ff3033cb1e48cf864e233a7d8c0332cad3e660b5962a97db1bfc5f64f758fca4ca2423c4b7108d39b637996608c3f154c30f434d869a557a708c6f32ab108f637f823c99ab1e3c9f14cc7803a38425f7c7c322b52fb61eb957a97cf2a5ca844669869619a25f0ccc70c0e33525ecca17256a13c25e7c6e90dde145496b4bc3a3a649d493c4bb5835259225d2c7cd09d92e4e92492772d7a397a5bfc05f035e3a22577c0d11ee929563b7877d0eea22ba4d3c7e9277d26563f38f98896712e42599226932755b492f8e6c93230bdc28c8744926b067427848c387c61c4a42ec3f526c90dd625192a88437086ca408bd88437086c1ba8bef0c023fe45f686b50d7e2f9c7d88be08e270cf484046438f2a0f9c95b91fb0fbd124e29884ec88af40443d84375843618044a683e720a50cfe38791288437269c3f28bef0f161fb45c98ff917da26444c990a3176a2e945e78be106ea16ec1a0900f258e24ec4a08939128a0bdc18082fd060a44ac406889511621d043898493259a2174321821b22ea24dc9128655225d086e3ae833f225e19d422b821a8c871f945f78341128a22c42498be716fe095c5778ba50fca2fbc2dd87cf0f9a264c49a8643014245a2249c7ed17260fbc20a4375a1462ed45e78be106ea2f0c52a8ff9134e1f945f787ed17262fb44ca83411282251440688b1282e2f9c24983ad216d0dd652a8ff9134e1f945f78ba50f161fb45c98bed1326168c3d7900f128224e45f388c3101a449444a87450e820bf4182871306ea43141b683ad0c8624d41f78613248d190e3e787cb0f8a1f348468643211d43164d387e517de1e2c2d187af128a22c43f68b9309274d8c20a43758b461e2c4c889930482095c5bf936325c20dd4309875d24b644bc249924f25f12ed62988bb4a16f1fb42e38734a1473fe45f689a70fca2fbc3f68b930682251445890a30e7e4ada851c7e517de1fb45c9904187ce44a25e7cff9134e1f945f787cf0f9a2fb45e786ab045e2f9c387941905ee49a25e7cff9134e1f945f787ed17262fb4577830128321c3c8204bb5934e1fb45c987e517de3fe45f68bb515de0c049628340976b489c4d387cd132a119422f8bb50bfa2f3caa39533099600bc762828d06264452839c2572731269e4d39052a0831aac5f349a7a082269c5da81df17260f9c7fc8bed20e61c1485150739ff22fb48398783226e428e20b8aeea0e71f0ca70505383be2e4a820cbef20771e2c81cce510f613fee38787931535269e0ec89a6826704cc09788ca934f14643258a550b26269c5e185c51ff62fba4d3c51903be2e4c81c8bef0f06269c5778ff917da077c5c983e7283e22a489295350d6a2f9a4d3c705244e44dc25887c3134e182c5e750399ca2448a81bc785242540262d394f29ff31b145f78ff90fd24efc2c98ffb83be3b645c94ff98d8a2fbc7fc8bb50b322f0c30b94e09ff31b145f791a1127644ac35e86c70d622f845d28be70c9e19d422a8bb49fe7193c344492986021c3c49493509fdf3fbc6d087171b453fbe385870f1b3d3fae38084cf08c213ca7f3c07b00ba033c9194fd38cae1c5c3454fb58c3e135406586218c4255aa7d9c5d50a7a175a7d8c64f26a23ebeaff926a9f5b) (ReplayFast.packedGroup 6 0x101460b833d07ea33c41bf83b519be1f0c5f08f071f92557cab94be183b20f0a546c78706fe20441ee83b5125e337a42ec61723e52046546881128da0dfc4088a8d17c2075c42e4a878aa60b5242ecec10c02468449c912510ba24aca1c485d8f2221743e1917d18c643145438b9b16ea32da631ca8b05e63322606c6fd1e1d2f865468b25980e17fc606492b9376154c4958e76951b077c408485d97c218143058cc890232a343c8962b080a0dfc4088cbd10ba32846328ec10f6652ec300860512763184631889f22da26ea42ec85d197652ec65b92370c021814aef93a91971217676c85ab27f221745cf8f33111a227c9db8e712ce22c9410682830dfe0f7c9d7485d9db2048c1dc885c997b32f4633930f1db120461bf962b10222a32609c2172ae52046317833d03b2304c5388c5f0b660bcc88f8ec1239220449a2893b0a0604b42fe889f11e658e2609ced90b2648dc30089a6981717f4477492b8bb6560c49584791ea12dd62d99352951b0dfc3c58bf318162a345ba81d9180e33649a98a5c9817402c76c4a8d87ba1e1c605892f8f8620c2489c70b0bc30a1c98f455d850e249a297c31f2c424caa1bfc37f19fa305c1fa879719e233141da8cdb19bd0ed62fe8cc486ff0dfc1da8cbd180e330c5cc83f5068224bc9ea940b26e242744a6893b035a178410980f10e2a1c2c44f828a876b0dfc1da8a8d18260cf448985990f1615942b1855d0a5e19448d792e91736330679f821a92270fd43c591a1248e24ec49c8601113e225494a9671030a0a0c2fa85431eba193c3288cc1278a244ca234cc19dc2086a609c37f151a0cf43c58cc10bfa15948d78b9c951b0dfc60a8b7518162a342b29370951b17fc6068e8526464d948e4870718250ed61bf8ba126e256ac08881d715190dfe1bf83b519e233f460b8cc50f2e0fd466dccf7114a336a67bc9590fba4c644c7870719ee474467d4cdb87ea1e5c94a9671030a0a0c2ff8ce925163b846698cfb0a8a263c3288f5d12a1232e332824e90bb15947ff43b5876a232cb15885d180e3b2462f485d86fe0ed42d5962b2ac22174a70834090bb07645f38f3f2a3e54621dac37f19b621741da8c150f1646841fa893b248e227c30092952ce2061414195050be90ed68d0893b1272227c8929637180e0fd494a919d030a18044dd85f5196e1dfc17983b5150958de8d0893b113e17fcb1783f5252a59c499181850506077c7708ce4ac5f077c606485d99de303c1fa885d264647246758ced0e0e474266dc37f2c56336c60a900d18d9336e8d0932323924d9449d8939128a1c1c44f889511621e2c66d8c132ce253a48b983011225304e60991d118213a160ef962a9cb71c2c7424cdb98d24744635437fa03e0dfc4658cc099b3301c2d98a5c9983302c1fa87910f5e24ec44f9639198232e42f08ec099830cf43c887af1276227c1e582831272449484e87070bfa3374975898f19b2330466d48cb83be51b21bfc37f119658f472d962b080a407c1a09637128a048c4588fff18161594b174e5b9cb628041a387050d9641ac23c8316ac7b232c1dc9631203e58de1a089451162302cb1785fd0b662a22b18c22b2651232eb18901f0f6a251460588b1119558c6115901f2c561ed4b18893b128a0bdc44f88b12536104c141967117e558c63da894511624b8c60588cbac5e17f466e88cb18c558be6618c5f163e58b618094e89817301c2fe8c0a98131cb439780ca86ff0dfc1dc81d918110dfeb15840517ce175c1bf562b87ce0fd45f94c09a60217442028c0907ea43821bfd0e10d9609ec134827f04ea1a0c86790971f1641d416781eb01aa0dfa604cc1717e6302c604860b229d39e650b8e78ac13415414d55fb850e522a2f3c5e71d2157b647f88fb2915006600c84c0abd70a1c7484edd86263b72af2c1b702a5578619c9484abb3569c0d249919322489aae9d1bf2b9308349c055c7928a0834adec8b1270156de10b8d0aa9c32514458893b113e339c63294e118194e069c092e2a95752ac10d555faabe2ea294dc3df253556ae6788c672952303aabdd583284155866788c671d92303aaafc217165d53362a294cc84db0cac136555d841a4c72aadc2710ea9556635a8a8eaaaf464c9db51e7a3ce1d02aa3c20d20d9533632787992999492e05092271cea492c0d255298bfe339aa88c4132a130a0c17b9114aa0b3b842a18cf929f719447ae54f38abe3d72a70c3e32232104c14182f70602445459254a987c63b22a40c20d265551d61ec8a0aa8df22444828dfca8db075c9fc530fa61e3382a20c3d92c114e5e3829396831306248364b238a322c8aa17c20d10754a6e38280a1058d3a1640696810e852c8e25e8e8491970f8c3c887b11276251444f88b12232104c14182f7060244545914189a53624220c3c1870312232a06fd58f01be0ccaa0fc92528cd500e93a95fb005d4fa634f8780a77f0884a5c866b24f50e0e1418382a7431bdc89a8ee886531be43eb4317824e555a11ec0a125c60c5c19481a5179214b410284cd099608f49ccc0292b4d4e2607b814ea6ff55740a753638cae537a9aac23905914d4e08891b2a68b04c40d98810a2fb1bf48be5341850e4e5299fc70928cd4cde90f88152bc54cc617e9316a65309ec971532787c64d0488c532587be0b0298bc78d262d4c7619192e2a62f)) (q (ReplayFast.packedGroup 6 0x35aa179c3450f4e0e8412b83950732070c1c692bb1c4a102417980c1122528ce3e190610aa65312495c2770b19244e1a287a70742095c1cc878702923e24a5c42f387420d9cae0828082131adc3d683b502120bcc0eb878b28ee168c2d7933518311d6eaa3883a85e7042435b875b05e515de3ec85768eb71eb41da81df0f16244c3d789451162548cb7389132a461e2c3d7893b11ba227c8958cdb2dc6115480d85fd0cea0834a4f875b0ad6042c1ee83690efe0b52489c5a30b7629845198aab155e0cf41fa82870e16194446442f382121adc3d683b5284a1e2c3d78939112a24ec48a912b05e63114b6794e5124e4534a5682a115f10bceb6e89130bfe35141798ac492275b6c55041098d6e1eb41da81091256078c489878b28ef51dca918c232a323132a91d1a112762454991870b2c1a57ec2c45477a34224ec3c58cdb28ee5b8ca8cd42f2035244e0f185af0f164cd4aaf8af918462fd41f38912a66b1e2ca8c8c7b16764cd4b1655198f161c2ca8c9523161a54fc2f05519ac1a44a2495c1090d6e1eb41da892b03be468449d8945225622c4a8c954d2af65b9eb738b04aaf74534639cc7315f154668d0893b113e336ca3b96e30bfa527c94581852529527e9c98c9299b7468449c91250f164e4c66d5477913e44ac8a696e0925716bc2dd951b230e546452f82870f220fd4a4f410982120f74a3b812310760d2485384792971042608485e78766268c23c969882131adc3d685db27f21e941da8787284e179c3e186210aa624acb04860102120d2423c9553297202740f380e71f8a16244a641098f860f74a1387870f02199c4f683692af60424a5c56eb8a8213bab74c3dd07014b2e118805706d5179e6898c35169a1e443d7893b2256227c48a92cb281a45342f352cba5963262b72c78b0f5a478c3d7894511625b94b73d28118015b963c587ad23c61ebc49d891529ce15745fe56e3a72631eab70d52d2d195b7e1f3932298e751845fa45e7867a49c414383d10bce31ca9fecbf525022be26b1cb0d1662230c5184d13969a344c1438d629a270a1c6894c35986a4ff2b6ec3f526455b6e68383f50e255816385892512a258143a1564f826a593c84056d99a0e04d455056d58e16519a66dd60d19b5584e1dc95532c255b4e653956117c55a266118b772d122be2b67cc410bfe307ab66c10d2d8d5b2e566946b14f55b1e44a813521020de40f582db049221943fa865b0a9a2362a96c70b2a595b1610d946b1721491654f833712ee1e4455683c5248a1ecc020893b12722254b118d05021a04d4840837903d60b6c12488650fea196c2a68930ad87311c2ff8c24ac27584c01494eaad7b34c41618b3cad77365c6c996b98e2e54b2b5bc18f25155ac69388b3ca40f481c68485b315615a8eb5185ab0b72297a614d6b118523072b58c5ab0b3e3062b57cc470b563092b56cb7b0b562dda5dec5ab0b322ef286eca6707da29ea7bfd02502ba3dfa6a0c2cf241534de69b8d409faf437c86e90e3208e00247eb54c7a98e2f7a614c59918514ed610d8b8915ce49c45bc4d19a76a3462b40c78d2d015a8e53285b31839587e63c85b314f94f669ec8bb29583310c2d58c208df7587c56041378df61e1409b569f842e4ddab48d69114b55a66b4b823104425a4a622cc450bfe308ab4bc3dd1cc60dac0939552ad270f7418b955306c95a36b468b0cad2329fc1618a2cad1b0b0c63d56838f5a1af440856818f1e1e446165679864659be11792e2acd730842ff8c4296c7365c6278b632c76329ab31c2331075598610d82c315e159660e0862aacaf2c541618ca4ac9b2ff4620899314cd573eae78950ac931e2c3ee56459b16327c623963b16bd590e1f6931eac831e1ca3b83dd0ef220c2b1ec4052c1a4382b1dc287259558de5be8a67183e56ae088860eaac3447cae383c4a1771e4419b90baaabf303c2d78c1eaa9b3b645fe548f9a4e17fc6c051878b7616bc54e4b4da91e2d321d4c3a907291b561439689230e1b52a82c1110b664d0aa70c7ed2265531e38b91c8a97b08ccb3254bbad2e347c2dc8aa2a017402c696547b846a088c0175469a766511e300963aa6ab1c0c9aa53c58b6a4a4a9d7c3dd1e494ea618b8f6299031e143e0865f2a9905b60b68c810b3231d20dfc1bf1c3114ee29d852d019546268c480faa13f46844a288b11276227c1f38e4d213e4ada764cec92d26340a9b9cc770bfa323a556caad1a0a169c54f4aad8b6616645564e858bf652f2560cac10b562a7233cd3730cf12f5e5eb85ff176535f664d85ff18f1357e7428d7c9a8335046af535382ca0e4a310c5530c41082610486eca68b0e041cc533d817251ea68cd4c71a310e061a28381029e03dc1b2530f812e032a4a4c4ed129213c2934c5b30b5e291a8b6c885061533de67b8bd48e6b0eb439a50c58bfe2eda805c5fd1ae5361e6c385ff1a593ffe5db85ff17b53c3e63e85ff193d3b262d3859915393b0699e8e708213063c0844e858bfe348a67bc5ff176133a62ff8a9c99b7263c6524cbd868a02ac65d80f707310d361a69574997752e4af94cb98a6e4b8c102922700b251a265bcce70bfe330a2aac55529892e765cc85fd1739319693490f498c708ac9714be1841a206a546c20d260d0ed640883b503be0dfe408837f076b33a42ff8cc486ff20445468ba918de) (ReplayFast.packedGroup 6 0x194478d940b041a11348068af884cf099c4fc81f70d8e54b455849f983ee447c4a0880d04ce2a7c00b86c710ea1b0488f8941101a27e46a78d4b296a54024fcd11f12721e444fc48759a12341499f9013262e21d45984a9f84ce447c49d888d0f222a7ca4d8bf70d822efa5fbc915113e52b43288f1b041a113480693b4953f099c88f893b122a22345d591bf153e1b046814a9f841a1e443288f1b281611348068b3084cf07dc88f8941101a099c00b8c5f0d8e28a42a286c1223e24ec3c88a9f29f62b2a54fd11f12761e4432b8f5c94532a7c551933f20264c5c518887585060bdc43a426783ee2fdc2a286c718be1adc36093e3223e2504406826708721464514426794a6099c5654a29a23e2504406893b122a195c99f911b247e12f41028a28a7c72b54a198a5698bf21b40fb4bf78d6e07dc88f894112161e44363886d153e4d8c551486da23e0fce49c8895118507dea1187af127644ac0fb83f317ea2fcc8a68bfd0d562fdca1187af1282242c5ff928f0d7a300a1f9c7ad28461ebc49d81f70bae44ac1f9801707861aac408886d201231c48a68c8290db29cc8a68a7a87e7508c3d7893b03ee2504485912b07e631846388c85229a195c64186bd29bd0fcea1187af127223944a0890b07e629cc53e87138a8a0dbe32b923b0d1a0dbc96043f3a8461ebc49c81f711ca2504485813507e64b0463c928f18f90fce35e81350f5e24e447292c118ee31e462f86510e2e4f8a0fbc6b707e62fdc5fa8545090e508c3d78941101a242c5ff86570e3248ec3638c0320261c2498b8439059a07dc34580d9048e21b446b85ff0a3d0fce35b94230f5e250448586c707e632149b18c8887e71b1ca1186c10f5e24ec1f98c7919461514a7d43f38f5e24ec32b95552abe0fccaa88c7687e71ebc4a0890b0cae1c243458061101a10e498b80d920261c6449c8895295a47641f98712aabf1ebc49d955118f921d61158874a9bf537c64455558cae29ccaa8c5451eb94026af29008a75f1e1c9d7501ba0361ebaaa6c6512a7d2d0e9388b428e33195c38c8688848b195c38d8244aa8f4cd460a553f86f244faa91c44d201954663879466aa131ebc4a0880d2da92d269388b4895cf20344858bc5267e2b9aa80cb43267e353aa62c939224a5b145f454b5a026542498b549f9596230c6a5547785820b2488b9620a84b295c9478a4a95cf2b9c9478af0a78b101405a53358cae404c384931705061a2c17b82bf04825882978cc4f189631349478c2aa5771c247f948118f5a2042952c7c31bf108f61ef823ca36f0f748db452581b2149294fc53729693b8e3f38ee29f7301f47dc413380be04ca411c06110453e5e02e8f96923b00cc48e452381a2148a949c79d2ca123ce0d688f29f6b154c7da42a385ee0a8a487c15f121d3f0e16d8fc2801306b4004433b8b860cea556caad2cb91d2637c87488b6b16d4aa848bf9f9622fa947c79926c508a61149696a3f3005c35886ab23f20cdc3da893b251e4484ab08c772c3629ea947c3370f6a24ecab0927d98f6586c53f51f98f6a24ec48a912b04363cac66d46538f6a24e444a940b0ca62c62890c7b5203724ec48a912b1e571944766d13f141b41b41bcc44d041a4032086cc4d28162c12008c683002225144588939224a24ec43d810d06f22834b658ace941b010444a83372c465b321bccf2b141904369408d4e802328e45a180411272225419b96231276245408681352d8e0de40088ecd23da4a9410e500da536540473a4653947a2c144618b4688a3114432986749e134a045c54d45a17a086a66dcb7d17c654b45c745b5aaaa47e42da8b34998f58740a883491e1132f665e85b30b5e29c265eca730b76317a5b1cc9d158b17fc63d4aab8e0a02649784017802e2a5e115932913cb08ac5008347139d25ae164896b058d273e94d92e312d70c4c14e46678682396c4a040178d561ac400b440988ca016e04e805a85e70f9ca9f42d5ac1a403200bc2d507460b540eb801682131eb49e2401785aa005c08481d92242199a084c0170f5a0bcc3c586b7076a10242fe85af02122d8c3d7928b2ce624ec0c296a718b1102694789ce85e7199c3d696af0d6e3284a00929285ab005c16a87a7068a095c1d083950732070c17983d50702077c20489e50bfe2812179c2d5068a1e9c1d08257072a0e640e196e90d6e0bca16ac0170f160b5490387af1276227c54b89cf0bfe077c4b54a978f16481c3d7893b113e273c5b18a971db2300a54bca97272632c254bc7af127227e619e85e78ca24fec2af88d885ab179c00b878b0f6224ec44f87ad139e17f44fc8b630212154c23983b52ce60b5462c49f98b66158c56c93fb159d273eb5e8c2492d72d7c6c582c3188d199eb2285ff18fa3094698963b167904266bb8c95187a58ec5aa401782120e8c00b4367818249f200bc109068a1e9c1d08257072a0e640e183e10d6e1e1c1b383d52be61f241c08cc72b0a199c991924714665604204808913f2177c00b4667abe608341a287a70742095c1ca839903860f541c0878b07c2102433385bb12d6525c4b34667939e525c4e644098f4e0e8412b847919790d9e1a287a70742095c1ca839903860f843c3838d05e64dfcac3814f0ef6193433380f72c1210241b38a97019208348d09323248e24ec300912b0bea4a7c33b80170bbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x531a097c7912035006619186ff28ed00460088019002e04bc6008a6b185e314c8918941101a058c4368b052a321af462c4163803204bc00883dd002e314cb40878702c62c1494c8c450f8620c4b728c5882c708ac97182f706463164099c70f08ad04be00c80172d0200443d78939224a04bc0b18019025e005cb4080110f5e24e44729125026607dc10c8ad30d7a084210cd681089e1eba0fbd503258104ce63d8d2b0d7a04ca0b1cd53190e1af410c4133a4ce34c2097c019002e5a0400887af128a22c449c8895127604cc0b1812f03ee0fca227c93911ca04d496043f3913e354c5a38d4d0c9e4c9c92141f78022006400b96810f5e24ec49c889502c615140fb8ad3159a193c7ae41f78022006400b96810f5e24e444a8163025e5a041f987ae825f1ebc097893a82c72a8463d88c31a0d04ce00c8017002204cc0b181f71aa6333c2278d4c83ef004400c80170266058c0fb8a9115a62b34227c45522cd07de00c81330f5a175c09a81f682c75a043d7893911ca22544a0890b1a4a2a846838d2b2db23fcc2bb964e8267004400c80172d021ebc0998939224a1b1c0b18d530433499c6ac41638022006400b96810f5e04cc3638939224a058c5698211a4ce2b620b1c019026a058c0fbc22b25364b8c530827b2055058e3d685d50e0a02840b0c4af0d3904ce49d968118f604be6558c87194a193caa840198022086c00c8c2314d630bc088878f23650066008821b003204bc3d683c30f220cdc3d7893b128a223493e88b102661af40b0949b15b24a0451e41618f5a175c55090091a0d04ce360812f8022086c00c810d04361e443d7893b111a194c692949b15990066008821b0032308c53581111a89006600887b5128a22c449d821b066e49f4ae4935e802307dc00c80110266005cb4087af1282203409781610d7a2794b4087af128220344d4816318aa53c458141638cae2bea0b0c12f10da04ca097c133002e5a043d7893911ca2504485893b225600443d680190bae05845218811025e45346158c4b0a8a469430089a72d9d04beb4087af127223944a0890b127644ac52f899f1342306460f8c2115f252b4328845119aa0864108871b0d1a091c43287f50a9e04bc2ba4161ad02204497896730e2504ce00887ad003207dc1e187b5128220340b086ab0d7a5a043898875135227940b18b8114da04cc9f841638f6a2504485928f2a122c0a099c5450f6a250c407893911ca2504485893b11ba2e0453689ab18aa2c1c08886570e323354107821502c615ac38d92c1089e04ca4f2cc1115ee4cfc60a48758d565a0435e86710f6a2504485822f0e0621d46189335185921d63da894112165a0443a87ad0bae41c414f89e507be51da4f2c27d04ca3e14847803703d6087442d921f049649cc32b871b19a921d6aa38c108e27301c60c8c21268e30920b0c01102c2099c3da893b111a44ac00c836f90224534b1b426796ee307ca058af882c31ed449d891522561eb400c85d7078600444088161229a2df45338c2b0222586c3c79343200a1d741068c3b2019058660c8b77183e1e3c4fc401183ee447c49d889f02c2099c00880170e260dbca968b4886df447c49c88e5112a2504485836f2a5a230c56a436f8a8a1e441b7471380221c4c436c9e504664ca2389c011002e099c3d680190d9500463d680190bae07dc00886ab04ce0584389886d0f5a0f0c88f94c5223e2504485942520122b9a436d11f127622348c8949b0ac254b49f1471383ee004488f8945116208bc9c040118f5a00640fb826702c2447c49d888d0f221b2c40896730e26336c8df801123211c4e13380190f5a47e436542678d7a21b4133801702c207dc88f893911ca22544a0890b1276227c3c880192d0659cca4f8713168521b6521826782c21e443d680190bae0f0c35e83b52ce658f20b0c1f7223e25044068161002e099c43a886d145129860a881530052031414e426794c207dc88f8939112a24ec44f826695f71c5c66a4a6182c2290e115931c82c300643d683c31486447c49d889f02c25b84530416180321eb41e18a4314c2447c4a0890b0f220584355822f266a49145d94a618f5a175c55190091a1105863d680190786447c49d891522563cac0b04a43803207dc35e87ad0786058488f8939112a24ec48a889f0f222efc133d2711ac505863d685d7153a402468140198d8e29840fb8a43002e099c57e86c12d021ebc4a0880d135200640b049a9986230b499f8afa82c3313c580933f18950066b4087af0bfa2504406890b1276245449c8487295a194478d8ead08a611642f381ef0ad2058400c94e718a9006638c933f13520a1c1a180190dad05863d78945116225044858a2b160e2c0c8c0871926620d0c7cb816095fb290c36380172d021ebc49d891504ce08ac360929b177e0a0c627942b189505864a288b11286203c8c0813302c12a7e57f892f15f929860fb8a43002e099c61096810f5e250440686c7184a4cfca5a8af89487099c3da893b148629845bc8c19022246f48d94a438f1e099c54f8a4317ee1b045334bf78f6a24ec48a8bbf281628aa54fc6c1153e15143c786c703ee099c5fb8b7515be539c5c04bf78f6a24ec48a88dd014217fc5df8b7d1882044495a9260977f52b432883791e352a7e3c7826716ee27e43608c1e93f31ed449d8915295a) (q (ReplayFast.packedGroup 6 0x478cb518cd9042214f43548c208a7b0d0449c91251276245438b93b327da44a425e85df1c6a4e8a108c16300225a8c1a08939224a24ec48a912b0f16164c60f865127f641b410682112a461c6c3f4853d0c96180400b93ed184108461a0893b2256307c836820d0f164fec2268651122a403413341638bca058c3c880110fee1ec449d8939113e449410892712a364df438b86a91475084600881630bca1fdc3c887b11276227c895880f0ac644fc108480f82c617943fb87910f6224ec44f927114611fde2f28163068224ec44f96908bcb52a42f246d98f62251445891068bcb00442d981630f2217943d843fd8d822f9a0fbca730b5629e20b1d4a90022058c65e8791068224ec48a81f70d8229ea1bcc0410f6224ec48a86511d5a4fec109893101e610d43fb8e2886df29242d58a4e85ab1ec449d891503ef19449fd8379225d058e00885b3053e1e4465e89b313621b1c63e87b10e162504a0c931b225220341fe412f8e021184a65410da44e3f541024011825e00440b187b512724494086801718a63164a9a8c0082672644971410d825e00440b18c5918021ed44a288b1021a4a04582410d825e00440b1810d0f5a0f0c62c83df045e1c0c35586c118a651dc3c682f702650436600821b0f6a25144588c4d021a57249ea41638d7a04bc0088163021a086c3c383dd253224bc62241638646318c1ef812f002229ac3d6821b02c61e2c10695051845004609781f7002e004436c91a11272449416a836f29e21624991471b98e6309216acaf518060b545ff46d9952e07da1b7cc5507ce4e92008c6bd025e07dc0088a43002e0dbc2fe86d91d2e245a36cc62f07ba1e1c4188a9f080a1f0c0028c39097a1b621b7caf91842307c3da828712762454407401183ee005c097836f00220fec3da8941128a2034458871b0bfe2bfc623933f1885004609781f707ba004411587fd986a028438291a71556188479a436f8d7a04bc1b781f7002e0fec3da893b2c9a24543fe85ff15fe310c143880f8e2e522a3feca5f183a0bcc973436f948607de09781f706de203c3fe96df17011ff64368c730ffa427c515486d94da1ff4612480f96e6296c5fa87fd822242f238dd3fd18490dbe35e812f03ee1ed449d912b0d8e22341b782668e331ed449d912b2d9e099c836869d8bfe501a0fbc7ad078604bc1ef87b5127624540fb869d045e1c0c35586c128ee0bdca728c552536195c38b945e8d3b04bc3da893b111a4484b1b46538f1a202a0fbc3230d7a07dc3638cb883ef1af41ef81f72d9d0ff6a5f874087f72fec2ff8bf483ef19443d681f7248504be9c9812e848b56f44a2412f848a04bc65889bf137a29fc3c887af127244944a0880d002215b43298017195631ec34e862f269e4c649a8941728320fec1fe80d909f6302a34ec5ff1939194e10d90bb18f50916008812f048a194c1ee87871062101495080f88ca71e443d7893b113e2a1ca064245848a1e4409787af128a22c449d889f111a086c19b83550ca64c9c51e949b1675194e10d8a7f293631ea122c32318c60f7c3c8812f0f5e24ec44687ad043646fc0fbc20d02c71ac4329412fa7261e440fb87af1276227c097801102c6005c122869d0ffa2504485879126c51a761618b1a898b2c3463e88d518f1091611983dd0f221ebc49c912512822034485893b122a1eb414f870320d61a7412284c504f61c62262c4c50e060f749aa89db01360a0c45f84e10bfa38d464a942b192109163c88c7d136226cc63c94e5264650741fe82452b9610e234ec70320d61b0411983dd0fde176c34e87199e8210ec114469d87ba09fc44490368d1b147421c416383ee04bc008868d02c61aac3c887af127244944a0880d12762454446871b0e3238d425e869d22361ff6b0593228e372c3463e89b1170e31e4a729323283a0ff4181833706aa3a9421c84fb23b1058e34687910f5e24ec44f888d02c65a3238cc5fd1716526c53b41638bfe058c5c647138d5631e2346c7ad07861e440fb87af1282242c097822f0e061aac1ef86c128ee0bdc34694e50d3b2a045ba8b948d1b31f499a8c7883ef1af40974163a93629e2097c12f02c607dc346869d0e32005c38947198f221ebc49d888d19b6526ca968ace8d3b1e443d7893b113e595a346c65103ee1e443d78f1b29e624ea16ac2871d49058e097879102c61ebc49d889f05aa595a0b1c1f70f221ebc49d912b229a1b1c408412f8d1a04bc0b180170d3a1c4ea9696ba8d3b290c0b1c12f0d1a447c49c9125127622341ef81f70e261a743d683c30d62058a389c12f223e24e4892893b111a07dc363869dada6336ca4d96ca8aa3447c49c87910aa11a360fb812f0d1a005c65187910f5e24e489287172c1a40f2346c7910f5e24ec4468a7b29362e3a329c3c30d8e00622a8c3370bcd07de0fb80170aa2194c88f893b113e5ae49388b388ca71e443d785e5927615de44f968c8aa307dc00b8551025e5ae4691455184561e4463b86510f5e24ec895891508a3548c89f444f88da554a0fbc7910f5e24ec4a2888d116207dc88383f398ee2c349db8b86842349c451c41f78f221ebc4a288b1127622340fb812f042108660228ead0ca21e4419b9191042648fcb11843501e61ff42a885e522e10846ae98bb083ef1e443d7893b122a44ac7958c7682c70064106867307da) (ReplayFast.packedGroup 6 0x22e44df847508861ce430f86f1287213bc0458a9b287a14743a2892510f6344c1558b4c95372a6c54fca8714ed2a6e54b85511a262d34a0682ab1e0a249a54bcd8108aa347a543c5511a265034385939494ef36049098b5f2682362a535c4790d95298e0418089016e030cb754a618d320a02515d02921be0dc484649bfa59650a20a6c2b92b7205324cfd3f911111a46884848b220116063488580932b1f04332892fa0d2155401748dd9ea24774779486daa361e7e59f85b114811676476892e876f0edc8b183b3076e0f541b581d711d90ede515859d076e0f543f38f59132a1e7c13888dd085d16764df859d0766077c436867f08c2419cb4b4441888200ac0168851133d21b64df83b307aa4b2c70b420b8f0e047c093835d156621b40648299041526fe4df83b30e020f541198f4094bb309c52ac5ff189128e62838540937f077c0eb8be70b3a1b2c1d98895076a26fc81a459d8b3a28ae0eb8f9a8b3b1fac0eb81df0b3a22246064a29a3da092416790da941b2ac49918aae93f340bc37791cf0d41225612b889493cb0a1c80949db942e13ba4dfc50726c126f667a8cf28f3f1f9c3cf49b39b5605f437849aba11e057480e49a98df24caa4d0c8111529213e3f386b5109d267e7ea8e3c904f1fac41342f185e2410a375c0130dd52646176829492871bac37680890d3d24be8b1836a91bb1c6424148c3a1c640b41b89090917f1c042308f409173141c8eb489587aa0d143d3839508020d143d3934490eb1a5c436ce6503fe2aca42ec0350066000a427cf9d085d20ee427842e901f1c2c54d47fd83d6599c7a745b7a92216da3fdc79527ad1d6e1438b3e8b6f351c30585b68e3303246f546bb9a5643cc692440d881a150234ecd8b0bfe34c2084d369021117963d485c7028e2172084c109198516ae3e190368a7b4f943d844c58fd2269c29b905324be3a6a20cd12b122a44fca3894f487e71e2c385924887cb14dca6989a686f34b8c94d82e12dad0b56748948b0866140445c4289a766511c9f64215899e063c01742118f1e50120fbd2e3222a489c10281fb2be254cc9c8411d83ee16e42d98c748023179408e8c450bca08440089663042204743d6821528860a2435486bb15825b0ca5a93170602099e57c85ff15fd085608e87b51276223410a82d50bfe099a16ace7116ed085608e821100220b5461a85dd0f6a24ec44f888d02ae08542ff8b7b0672183c2b086ab2476310a10acaf917ea2ddcb4482150672183c14383cb01e20de216acc350d7a0f7c05090671fd60b5411d8227281200ba16ac6bd2d861ed44a288b112822034971813305ee118c9638b250a3a10645fd42679ce22dea108c267023a0b54b67951f0ca2004441d821127610b56008811d04ce5b3c328942f2485099e08e82d507ca5b3cb5682670d3a4f521f2c2d5023a1c621bcc11707ca14f216ac11d05aa5b3cb568c2907be4f5410687fc85ab1ed449d891522565b3c328953f24850a265fd85ab17e9084600b9456823b52a408e412596ba17fc59d412387ea4c6208ec11d0022048c0ec8c9c82472b1408ec5e5023a048c09287910f6224e4892946b0f221ec449d889f2d6217fc9388b5e823b08441ef8011023a0494008821102460a240ec83df0f8640dc3d687ee85131e443d88945116224ec44695d312724494144946b176d0a26a3594ec82471af40914213810e020c163412384260f74008812303b2049410887910f6224ec44f828906f217fc16a43798f221ec449c893b225641b41068369066a179a109c011024a08440ec87910f6224ec44f8157051217fc10982d5a4e22d62109c7912a3a084a144c01103b2049410887910f6224ec44f9401101d084609280110f221ec44a288b1127622340ec95d305aa3d3467b4125824a0fcc10841258022076400882110f221ec449d912b0eb6326208ecfcb0512049408e88bf08c2584a144c2390e0a0da4144877d28b10a2611c8fcb06d21fec3be920e84231794008828906f2055c19e82110f221ec449d8915098a17fc5898c9f0d56235464d44c58f221ec449d89150d561312108c79104221ec449c85e719310de600881d90f5a0a241bc886d191a0f7c3e187ef206d21b663e94b50e250de600881d900221e440ab87b11276245410893c32a3a2efa108cb87066e1e443d88939112a588c49d888d170e31dc63a91af237e0de410848438ca228349fd42898d7a0a222bbcc8d270d0a261448791002207643d8833d127624e464c85e70aed0a2635e80110f2207643d8893b1932245489587ad177e44fc1448ca0901f49c459a459fa25e08349fd844d0f62203c49d4551a7ee51fc999454f95ca17fc575454d977a2eac2cf8bae84330c8c65c421384261e443d8893b122a24e45df833d2c76179c57242138f2252b478d80450f6224ec48a8ead0ca224e444a889f111a0cdc8c88213247e1544b1182190a9a153c6ee480f922a40320f2c1e50ea91fde05b80c106651c6e19a94948bcb0764008453d908620e21f9d663002108463c887af127624544468bbf0bfe0fca0b1c5ff170d0046008816304224aac535421182c60844a548a7e842300442d98163295231ea0b1c01102c6084429e8a6714be16bc52e96a30f5a478c2fe8a63251614c40cb8a548a7b08440b180112a3e297a108c0110b6616ec0b187ad17ea))) (q (ReplayFast.packedGroup 6 0x1a4c8ed801108dd289e2028787132a1aec008944d0169288e00c877f144656bc5598e3494471a4c155801921ae1aac23c96990036476c70b801123a611ba4bfc0c9273523ee63e8c7f26ca31e200cc2ab00322b1a237c087080a288c4bf8a27289a3b4200cc43b11f61bf40168019055611bc36392530536004451b86bd0d8a0dfc35884050f0e52c45438ac308aa3c8425f94cb27d52b0ea598d32950f440c85a84550eb5006635886c704563d3400c4a3785561b14a26925300211a263278689143619da47dc46f24a628dc47d82ab080a4394160ca770bfe484c9a582c08eb71d6c6994a77a6924d3247dc2ab08de494c008944d0d9258ac35f960d005a273c51b82f3088a115447d49cf8456273a47dc2f32c1a582c91088ff224a23ec53b85ff150e0f9c1448c9c94ef17fc53b4a378d560aac23792530022101435a86b706fe5134561843b08f239d498085d110a252c4367910108aa34ca3a5d5ff263119e6179886101b6166c33c446f85561014561800515365a6421d8aaf08de1bf482e874b09d911be1558011088a1014398846f08f21ad4a268a36958f5a6454dd2df284d28de54d8a36958b08cc1be4ac381122ace221969895631ad43984aaf8dee56c473a8aa1ad322a7e33589d390a2274a54dc5f30bf2145cb2c4679ac1a0bccb0588610a8a193c33c856a93f302ec05e87388db71cc434f86e30db603044fc446b8cd611aa54bc2e7066521861fa886094d35aa4b5296aa94c71c2c69a4a378ba24c043118d0d221528560088fef195e4df462b4a0d8dee38f44c886e890771cc441d4a059efe4382501c5310dee13d24f9ca310bfe28da05cc0c501720faa4f8ca6d14d257dc53349efa89a4382367d10521661b3c88649b3a2de13ba49fc7c11bf12256a26883b9fde4392348c6911f151bae36285da876f554c42883b68b5b11fc8ee8f5101920822235c6f31c221ba2211c0c501720cca1f5c33307d50f563f78df8876f1df44e9955287671c2c6cc42c18e1e3612155c1d705550a5614a86ea8557077c0a686c7029a0ecc1ea82ab06ca1b24160822b0156268c11895530efa08841db8cc708460f846d586b713a616842ea82770b5220ec501844f8bfe2a92211c3b3055602ac1db814d07aa0d94160822b134608c4aa982210d6e09c435081cb08460a6c398846b04c20bd2211c4d113650ede1ea83b305560d9416080ab134608c4227814c85570534363814d076e1b2421185a10baa0ecc44a811f058208cc11582210b5a36ac1558731140a0f84106840f0106022406182551fc609c449f89f313e216dcafb89ee940b0b041db811f08460ecc44a814d0b5a10041ff8cbb08d7117c9c2962508d64c3c2774a038f161ebc49c9125107609bc50642ab845608846d583ff0462298c11582211b560ffc15545ad876609849a94423829a0b0411086b704662a5c211846d0cdd108e54b82c1140605341108231076e1adc50283e10d920d7c119820d0f0e1a1c2118a9b0de216b45118a150f26525a54dd4bb0d4657dc37d4423829a088411886b7140a1b241af8233041a0ecc2114a978582280c0a6822104620edc08f83ff0d6e28141158dab06be1e1c5318a6ba19a1a1a30fc5832941108e1f083d50f0e2fbc34390cd0846187c9f5943d26465032531c6f713f128163e0873104e2028a501c3b70f520b041af83b313ff09841ca49f98cd6250c0ff873893a7134471e483b95922b1c9b28ac28c3f280c4ff90f314090ede0a686c7076620ec16089a304420c5c1db861f06be05341ea87870d921eac22f89d30e32389c0518e64927f43648878fe9222224fc86049d3885e274c3e28448936719ac4d949d38d42067c27949bf8bfe36224d9c6e90dde0bb44fc484f9ade17f4694483b8582268c716846d02991f26a1b85f48b5b2b5c69785ad1b111bc68b48adc8c3f09c4160440da95a37f4569432ba04234d2160c14d094e05341d989d30d9257cc4d183470efe0f541b5832b05021adc72a911704b21a841608127018a03240ca819f089e17542d0862b1f8a17d45a6432b829a0eccaf989a306320cacb4b846b0396032a1dbc6b702990d8ea778b3c857f409c03b804906d505361d9814c84730afc16486f92dad05360a683d522c6477a0a6c1df029a0eccaf9823904e21f141ea883a847345f40a695fd029a0edc3d483450f921e1c6df8a6304710aae37b86ea847305341a283b70f520ecc3c38e652d3105360ef83b3029a1de41ea83630f8a09c441d42298bb6267a0a6c3b3029a0aac114823923ee3f2c21d969685571fac95f4229934608a40a64237ad2e089411b969284530ecc1ea969904560c7c016861e829b268c1d9814d04520f5411988be829b45f41ea83b3029a0d94093811f06c60aac4d183b70f0e1aec3f387a1085e36fc0e581db033e103471691cb09dd1aee3c386cb0aaa5a620a6c1d7068e0aac4d183b3076e0f54b4c861f041a0d7c53587e70d6a10bc0e581db029a10343f390590efe1aec221857d0be6513c6738ce121e6338a35dc42f07c21df43bf8719088615f44d985f30de21aeca47851d0bda33a235dc5ff287a1474b0386ba8de3154454f8a9708aa307468e8d1b0f36525a30fc84f05021a6436542ab84e20aaa23ad1b920490aae19683b31cc60f541db89a32d2e29ac1a3958d0efa0bdc35a83190656) (q (ReplayFast.packedGroup 6 0x301458e870f263257dc19e895112aa227c406941107950cbe1b5805b055600141dd832f04560da420b944d0df20f6c3e084850fde0edc1f5832a876f1e4c98c895112aa2564895889f101a22c41db93ad07aa31421dbd12b1952193c1db9220882f34bc2ff85fd1b1235d41f5c4d30a6208121eac133089a48821b4c36b0f160cbc115800506d20f54387930708ad0f56155800507760ee41b5832f04561e2cb0587b1129a44a44a286010e0e22c41ea930708250f5695c83ea86d30ee415583692072300c63e8ca70f6242741fa833d0c9e24e4383894d11b218042a392b919290da656a8d2d18aa105c656432f800a0eec1b5805b05560ee4197944d06d21e4c1d98add1b36317469a832b0c9e17fc19e8d8f1e7e357484085450ec10ece3c993190e1e25444aa880d22561d0c1d9864f24420edc1808b3f29e62c221dbcc7f29e630121d9cb6528ce32a21b4ccaf1b42315c5b58d2f060217fc2fe929723fe36246ba82830c0214c4a99917b2572093c42584650db50cbe00283bb06d6016c15583b907ba1e1c1b483b32c1a582c8b3844d065e45ea1b4c78b0f6224ec1ea83692c160bcc8b3864f0bfa157c7ae846a86d31e2c3d883dd0f0e10fc49f87ef2172402c9ee9167041a1134501809d076e067c1b4443f928a22c449c912526320fac21f841306022c0a21fd4e9060228ec59c84178b664e4a1f5d61f11f617f464843d5ac1a46c49b943c9817627e410443b3929a44a41bfc6010e0e4ae21b5c6b700b50d760088cb3180a0b0c58e434980220ecc2378d9b16ca314465491fd26f90d1e5af85ff16790cbe3e0853107a90a4e903952680b700141dd805b0d9509e67a883c90dd10966064825880b7001413f805a84170f6c197405b80b608ac994800480b7016c1b583dd000a0ee41dd82ab04f609d4134820b06d21dcc3bc877f080a1e1c13c960906921dfc1ee90a72852429c02995d9039a077469080cb0d260bd213cc349068e1df41ee90a7141a134c1bf420b8f0e0d74093811f1f52009c21f843d2b321554220869b0bae2f9c008840510a25134367956316dd016e002963106d6082c1558293000a09ec13a82690f0e0f741b4877f0ef21dccb048405214e1a4c17a805b2aa611dc762420b800a0aac149801107760dac1dc827b04d2082c28c83b507d61014a2684170c8a0d8483a90cf212e3e2c48e819f1fc1082e08f812706ba0d840088787080a09e4a2680b513da1a5c1058e6508f628cc0cf935885270a4c002827507ba0da4853805b076d0a4e093800506ba0dac3c382930d26285cb6842938f821994349847b23b63f3449782931d8911be65483ed18a1105e3cf85b11a6a105c63f446b87ce2fe21d9c3b31b35112656d870b15b90fae56d8add15a23eb4568845515490dae002827f06d50dfe1ee83b700a657621b5c00507760aac1dc827b04ea09a49fc85db11121fbc3c3840506fe0f7482e893f0022513484b90cf20ea3e2c48e8fe109d213ac34841e580de07921b2cf510b5a00b4235400587ba00121afc66d00310cd6ac78332857f274c017427980220304061846e82a336fc234876f13a500969cf84f280331a7c36d80871285001615580190f0e0094b2087e9080a054437e8831212a59d400296990d8a10f426286c70bad054601286c7055600643c3802510e2004486b944d080a59043f486fd1062425429b9675000a02d4b4c84c9008e39f205cc5fd1059009634a82ab080a11240088731004a1b2444a4025803202e4b4c90a7021600944dc81d9016e11241558011080a1a5415f82790d7e435c0a889cf018202dc01283eb041a275435d8645140909e6a268405107502e61558449002202e4364944d080a1a5441d40b9803219e43f280b90ab209e41b28773099e1efc31d85f284f302e42ac84cf032a17e20a8c4930e361cba05cc01903b2006433c90d70d7e00ac15584050d2a054405c836b06ca57641068779066a011c9c182610e5e138c2418f69018e470c23a89f1208e09e446185eb154e2adc55c94cd153102e61558405003219e486b87e50b3a1a5435f80b90216398c1068493016a1e1c7b48e652ca61edc32540b9803219e486b87e50b3a00ac0a886bf005a1a5422482ab080a0cd43b9835f0f7e273c05c91c303ba0fac064862d0e5e067c32289b3087a1892397c2f32c1a582c43092d72c5518963129025208e03d47eb46798d2a112439882ab0022101444a444980321f0422486f72705124e179960d2c56115433c44498e5e1a5400c84930e6e1eac3e087871b8e112455744938032124c39bd0b92d311aee4b789692bee259a249c01909261cbc731823106ca047c01387c104661aea397c6950efa4334b4c80210e5e1a543be90cd2d32008400c873720220eda39bc6950efa4334b4c88bf00321a543be90cd2d32124c365472f84560eda249c45f0dee134424946958d2a0d9408f8a011cc6286411882210d6a1e1c35b827717ce175c44488748d2b1dfc00c82ab0d561ad435b81d90d2a5a6400d80c1018656bc23490b923a60044237c73708dd1a5650082ab0d6a1adc2028be70bae1a54929801113dd1a5635a8a010d6e175c5f3834902a20aac202869525b61cbc0088f7d289a29bc15f8a048e5f009c00c872d0e5e3b12500ca2306ca047c731823104421aac500801921ae0aac35b8277144e) (ReplayFast.packedGroup 6 0x1bf41ee9665068a0e8415593af0a6e1fa40e140b981720f740029665041a52f400c87a9068a0e843708017055608c40a885ff1b1e360c1d98d8882a30aac00b80b907ba0014b32820d0dc252f41188221068a00643c38151046502e600283a1017200661ee80170556001437083a107463d8ca5e9665024e047c10682210032078437e825f15365a649f59275099e17e42f9953d0336564c278425f8dfa3d8c08f83dd2cca0e8c1a283a1275e09843b6957483c33fbc0f08cb516e2366c6d1944507ce17820f0c1e1163a32a46578cb31bfa0a1c7a4892683c33fbc0f0825f0512367ca2283e7263d0a266fe88ff224a54d212fc1e107ce47acafb82871b3d07866ca8b6503c23662119d3f5065617f46ba8b571af2078618081e0846308c463f40b9817259f2118cb3f1a5234d4a448d328453119c340414984be052403b40b7816e01da105c2612ae9047612882530529005e00b86e10009005e00b823305f1005e00b86b1023905267128394823b04b400b8005023a05243d486fd068a0aac3f485371cc64ebc0e1d55b238227fa0a4c005023a1ea400b86fd068a04b43d682ab0f0e0e8c7b183dd023e398ca1394eb0d8e070c82e87510291070e13b82288293472c4a4411d802e04743d682ab0386082c3f4853703b20522105c6c72601070e00b86fd000a0d1409687ad0556070c10585d704621fa429b925f236a3d8c08f8e6304c2255a118c1c3023a00141a2812d05563d8c7318127284e08841a28e63041a1e2c3d78939224a24ec48a82bf1abe154464c9275051208c215fc78b0f5e24ec895906d1bfa10345b189931b0908c66a68ddf1afd082e363801682a32fbc2258e3482931eb42c9950b2a0e2ab4a8a8ec90c960f9c38b82870c0247c208ec2f9000a04b40a480b984c2047200cc019017105260e182f90462005c3e08005068a04b43d687870d8e05442eb820b0a6e45ec262411d846208843e0834505561e1c3d48a6b07320e54335814906ce52e205cc69f057d006605f8367219a053ca7e4017800a0d14096878700321e9c12b93cb002e1f0433287810746161c1a64019800a0aac09680b903860e0400c83450f0e398c110811d076e461c953969908da521a1dbc787055600141a280b90032070c09683811cc60884106811d076e4f7480543b78556001405c81c3068a04b4731820d07021ea43d683b313be5a6423686ca876757dcb008a1c823b2fbc2258e771c6a1804a5d811d2c1e24a43514019800a04b400c43818f5a542ca839207155a0daea9a870f076d0be60028345025a398a0e1c3a3000902e60028345025a0aac1d183dd1cc602e43d382572796005c1ca81c307021f041b3891281730aac0028345025a398c10683b300320dac9b991a107ce0be405c91c880330d1473182211ec6049c08f820b0dee42e400c83b887670aac0028f63068a04b47318221024e0ecc1ea91a1127624e448a912507b6329c58a8ca311aa32921edc3db1b225b7c6c943dbaa6a283c6cb927505110be649c91251282203463b82f91a4d0f560028345025a398c1108f63024e047c1d183d50ee21dbcad783b887ab0d141558787277e02fc1b39061029e56b21d9c2ab041a0f541d987af295a24ec4a2912b116237f46ce8b67250232aa1eac221041a1e2c3d7893b225619dc32690cd0773274c9d4436b86d60ece3ab924286d71ebca56893b225637f46b885fd1a550cbe6048fcc85ff145c7d542f994ee519ca9a8b3884df1d04115c5190831082e1ee82ab15362a82098c78d0f222b02096c3a1000902467428d6080b750f4a52400580b61af4155809100b604b400283bb02625132048c005025a0aac202805b0dfa02449d7413180221f0437993ae825b08ac15580050776082c008944d00b60ee40968d8d1892281c6c18ac9141204c45b0961905062274b384131867a1e5c16182871142228c4529297263e2264488895905fe0be438e908106ee3a448ce81310bbe23ba096c05b148608ac15580050776082c008944d065e105445588a9113e2454892826f025a316c6288b0918661944143959f0dae06142fd84bd138e30fa096c4151152449413788ad113222ac44f8797067a577c91b967122e656d49be8377030a4664300812d0316214c93b8a1f0e2e4ce44dd8d5a865f0aac00283bb0772082c008844e84570aac00283bb041600449e4420b865e016c191822b0142082a1b4c3e72bd10d7626991831f690cbe02d86c7065d0d2614181851dc10cbe02d82798d621bcc1b2405b800a0eec155805b046609e4008832f1b4632d462e86ab1fde4df44a88959113e22c416183dd25ee2dc2197c2ab00b608cc00283bb04f20cbc9948011289a0d747cf834886bb00446598c0506ba1c2c3cb92ec8693004462b8a1516d60fb48fe432f8d56016a13cc05b0d821aac562865f0dea09e2178d1a709a63eaa02dc2ab000a0eec1b5832f00223fbca26805b1b4636846cd8cb518ba195c9ff8793207a4c7c4a8889f1eba45c42a185e309b235ea02dc36b05560cbc008800507763fbc202944d0e62016c1a4822b20ee0a7c243835106d209ec134827f21a242647c68305006e0bc4035436987760aac1a88cb3195e32a43c9931f04f609fc86892551f190d26008944d1fde0d241b483b316d6367c1438c571b3e1e5cb2143b7a2ee519a1b4ccaf1952)))) (q (q (ReplayFast.packedGroup 6 0x16eca548a5e81bf42e410284cd039a037a0b0c09f000a06040b0951b28160e820b0c1810d6e027c2c3878b0f6225144588939224a24ec89581612442158c179903d0e1e105463e4161ac3e582c20a413185224a6a04fc131013e02841ef8005007a161c00886f70f821eb485c818107863c549b581cd228a44c406f4131813e00f42c38011217207343228205099a037e7628edd051e445204fc5870f5a00140c083c30262004404f86711022037c33286f70ce22a7c20290e105e6162422a90eb08d24fbc04e819b2b1104c62c380110f5a00f40c0809f01be199437b90ff000a0f0c2eb8f3f0f1604c43d989451162073432281dd18120cd4b688fcd099a44ec86182f30b1217f4a058f0881bf19c4365409f8d6e19c42c380110dee001404f84d3007a14c48bd846502c206042788097089a1eb41e187b5127644ac33a864d049e037c88b849282c308fc0fd857a813f1adc2c387ad000a06041e181610b0e1ed44a288b11276227c895840521c20bcc2c4960b0bfa502c6fe8b8b264e027a0b0c587000a00f429887ad03020f0c31780110dee1f04323863b046249fc0b04231890e3c4478c84fb095e12ecb4d88731b8106060ec803c82630d8ca0581c2811b0bfc374403d800a06042c3823101421eb4008803d09a644e410282f50956023201ec03d046204c4119403d8302161c11880110f5a00f4046c3c30f82176c78a87ef26d500f635b85870f5a08c40c083c3007a08342d5403d890e028414f840d096641c47ee8f85007a0232118c59d03020dfc1b44181830208c417ac3df0b0e1eb4008813104661fbc21f41318f5a04c2119c7b10b0e30d4a1a8945116224ec44695d324a215949c34231830208c403a86b70b0e1e2c2ce83411276223417a801109a6271c0c789a5203208c411982f1041a102434f41318f2211bc09842f58a9a30a49db8b408303055c2c380110f821eb43f785ad053e02849b582f50b6a06046fb8f951b8201c47c745b59e2a381c13f8f951ba50bd6050829f02ae121c03a840d05e916b62ce83698b0e00440c882f30bfe0da2204c121081116ae9ee93d517ad16765a6940b286908de37b95b11cea134411b4587800a05f217cd53305f108ae385898f101e08ac4a845558dee133428584ec8a8f18848d3826c85e31bdc178453b81b203547c1417d8ce205f429d83d90e0a028418f932b222a08341418341127644ac836821b246a042c0d281852256227c8368eb5043514ee1ec81d729c614b60ed81cb0e0a028418f932b222a0a3c06584cd1cea0814294951324a64fba264d38b2b4a4e72227c01f12d5103625784b5244d0bd66e9891f1c0d09e637e87eb230905f613c81df03ae132429d817d081a113cb6e826682fb077c13c81d7099214ec0ed89a307b21eb437e87eb05ea1c6420f842102fa1d54299852c8a771eb4aeb96a306de0cf4a42452d8bb63c5cadf42f58dfa09e40eb84c90396268c1ec86b10f161ebc49d82f50e0e1d1c20c42f5a7a60cb436386fd255e14b429d826905ea214423f44c984361e2ca058a3d16ea2cea206c40d1ffd124e140874d09e613b4242c4b9008d1036a05834686ff1eb4aeb940b06df0dbc2d985b9175d09e60ef827913461034332837f0cca1dec37b84d31e02065c89c914309e110360ed81cb03be09e420686f709a621641278c09240a597c7d593a10bee11de0cb913088d71bdc269885907d630247d5440d881a30d21f5c4d3031a17da1bfc37f28162d321bfd3e707d630d213cc6c704f10aee7938676856f1fac1eb846a832347241bf9246813f2dcc5c0928115bd026604f846880a7425429b87e90dee134c235917b09e2014c04c82bb056e1d547708877032201ba23ac707083111be35b944288d71c1426992a50ed21d9c2f985f910b20704394806f0a763bd222bc3390bcd113e1a0893b113e44aca05821b0ca241b41f996611701110604f8465227110fe95287690ece105e42c8ee90e0e552a206c3411276227c84e96710e0e0a0c7e643eb976e4bac5d943db902e01b21eac7072d0d0eee332956887732e1ca058b0c876f0a0c97e43b385064dd21d2c64f24d50e869349520871b0f7c92542ab86e20aaa0c3c07d030d0e063e0901686cf0014468432b835a466a17ccfe328050afe243928285570b6c5c942958c8a3c52144d1e729e9097e854921c846719ec6fe93d9068224eca0588370ace2ce2118c7ad25d2502c2da422187b259d2105c3df0b550786064889a81470c7c05141c3a9da2eda0cdd58f229105463e093e882934e1427a412d9dae49ea011d5ed20d9006622f914a802f005c619879918ad005e3cd879d1aad001600c86b50032008c3d282ab0f0e00141d0834504ae4f2c1ca814b071a005c2a9866906ce00641a2878705561e941d08257072a4f2c0a5838d1f124ea200bc019000a0d143c3802305561e941d08257072a4f2c0a5838d1f12005c4f59698804700141d18019000a1e9c1a2812d04ae55d401191b6803300641dd82ab0292435c1ee8a9b2d321e843c38005068a05448af87c51cc9054600c83bb02921e841ee8005068a187c1d2414980320eec1ee8005068a1e8c1d18f63074a047c105412788d256c205cd4c909e10066155878707ba006400283a1068a0e8c7b196650f52049c11080b902a22a6c9d486c70bb605244cf8e6482a3) (q (ReplayFast.packedGroup 6 0xf9c63742278476089c01746e181de4a1a36ecb7b0bfe2dda36dc85d00cd1b561679272813b13c4276809d08d11b469ea94aa8d47161c008469b9f023e1c2f58f7081fb34342c38d3680a7309c2ff81df1891005e6138a5509a603f462e8e6d18ae1bdc3e08f3f0fd2014c8298c33002e4174584844d1706309c2a286bd18a21b3c32795cd11fd03f652e80fd0da110fe21f9350825b1d741db8f2681fb103ca268005170603f4300812d14b903f634d800517060ce407e87e1050625444ac889f116244dc0c28ee10d462c248d491148d47316c52e8c270e160a7c2fe8c3f000a2e0c351812d825a1b460ef8c0488eb14dc3f486fd08ea1d52367c2171c651a8e58486a312a21f0c48a889f06720a1c97e948b180a31441ec86bb8fda3b6a351c6010c2e53543ed412d8d36103c09689510d46523462d8f3f29a904b619c9533135a227c48a913725fa061414185f50bee3b843b487710ef61dfc25e8c5b29ea1b546288b09241e4a6c113812c8d473014a26948d0fc25354300918e8d371c1c385870f18b6474462b469787c21a822dec791041a16f234ac5d911a64ab22ecc4f9124116a60af8e0c8b4322cc956458594ca0fb453c42c7851e0b1a2bdcab51ece057c0ad8f6c8a2f54ec9b044ad945a2914a058a7a8803120c24080bd24710e6e1b6804704fa09dc7ee90c9106641c21c8c1b70a690d363e781a5036a58a212ac50b0e71094605786c1015e1c043558668849b0f644bd4231863e59ba057c1df0462129c11886c9074e02bc18f824d0b421754210839321c2561c82783c7215a56340db87fe849b099405740dfad3a2902057c2310d92121c1d3824d07fe100412882810b4217548648f85015e4e244a5902b00520952057c3a71f0a43241ff840f015e40141c8803501be578c9818584859b1dc41a64251849a10041ff82310d92121c1d3840f04a247542d085d521923e1481580af04ab035478a8487032a067c0ed904f1fba032c20d807d035200cc27b930d05a60b3487e90ad0dba5952057cf8521920354815839b0b5202bc0d892fb21f6207412a85090a2e200c632830e849b08c436483a7049a55041c982812b0e06dc0a7820d0f9254e431185a10baa1e2487d8d0d21362eea126c3a704621b242438253049a16842ea90e121923e1481580d505a206bc1cd81db032a413c0e580cb033e01f427b96771fb90e6e8158f8506da16a4802873301de415a126c3a70d92561c0b281b7029e040c3e486230b42175487d900515522eec0888cfe8463077c118423f8052007411f42318af60e9c2ec943b07b208c41cd86cb0d061e9c12b80df074e423c1ff840f06da108486482cf049a49dc4428585008e23b42564585a11e43241678f8505020354183829f205e0144831439b88020ffc1d3840f065a076c86480cb0b0a3e1402388ed1fba41c45f6839b0d2a0b34856458589ee43243f5873d1e2a103c2c290ad26d61a563f5820923d1161606a805d06da01fc41a82cd2c6a423c441888123aa3ae4462902b1b7606a47ee8197209d08c61d38585074e08c22bdc1df0af51a4626d95948d13464c1ac45758a860eec9f942ff8f1e168c3d7893911ca250448593650e1e15d417f868e8cf33da4b128481088a17ca335c8e926a119a6b12965329ee13b2316d5cf0fb918963e086f529c1187ea0b863326a11876385865711aa41e448b8911030a21344aa854326a23be40fc45fb8aa617ea2f0d1a11276245444f85e08bf706440e0824f07c22db4aa045e78e0e172416045ad899e16b22f0d1ab0e16180436a45df953e00bca3d846706f9172632f88588b8f15dc1808b4c8b73044469345b588c2119caa745ad8ab2532cac985f28b57113489c459da78e34ca1bdcfad06f61b421aec6f706b90bfe1f082fe8413072c1ec842f03b60ffc10445898e963f4a011c7090045085688a80a125c639d40fd81a5045a08522bdc5d307550b161ec83930d4208040cb82c484131bcc065806f274e08222b1c217004514d6ac387c889671bdc29a84b303811196232809d227114fe37b84d3003e027450684f10ef609e469d8ee88a6b1bdc17884b39e02063c1af44af842e1a22255c64f22f2511c368434d8ef61dfc1a6446f88de4882249c799229a286c9eb44739ed64882237c46f120d11c610b8339294511be470856a88db285c5ec84f2887f27dc910440d8cd64542204c9f9152d07067748859049e3c0499e81c124090eee37b8ee909a602321d0ca490bfe293a1bfc25727950b5614382d486d31eb4974847327b1079631081e48243172408d812108da00ba1b2c7c107750d8e14882f8866b14d42344329810e020c16242ff8482530211ec20d021608f217ac7c10651047e08f810c84df55e4100839484670f84aa0414784ae171c0a395450a7e18748ca87348463095c3d390732a72545a093c70b04dd009e00d8027024d079623880ca83370ffc06540df80520d2c1289574807b037c05083df053e00f42c380110f820c8c971840503361cf43a384bf04ea09dc78e8ee71b8237dc78382df00662bba0cdc0df007a161c0088205099a13449374161839a07740b041818d3e216206fc587007a004437b80df0d620d920b0c6f70f9e068c2788089099a079206fc6c70079027e04e9320807b058404f803d0b0e0044338818101be14c44088cbd0b5e) (ReplayFast.packedGroup 6 0x1b144d286b5013600141ef87c30f06046c38280a1004a04348f09227040a132c0da8edd25c6087c8cb81f70cde063c31581a50f4203ea0dac0a107be063431081a52a6e0724a9995a4821b02844d2800507be14a408680c5031a18840d2953703924e2ca99919702524a6c00f829c821b14a49c28edd222a4b8c146810d0d22117c0c79196821b4b8c116927502360f7c3e187831cea0854267844b232e063c07d87a10f9100960508705134a026c1ef8783021a06d48fd95932a660d8c01285ad232e2aaa1b1c0a10e0a046c1ef87c309b617cc3b8877f202a113c6df41b582360f7c9138205259210f4265919708d24a6c9718aab254606d4208410d8236269404d87c30f0618842a991a70f423b7488a92e320aa5b5c11680bb0a82489c964810c81371ad422084b3013608b410f82f881371be41ef82c90e22026c1b144b3934a0c84259877b09a64ae4235850b040912ce2f9956b09aa3b72220c6f909a6081404685090ef612cc22093608cff1c2c9719115041a0a0c493931f223a245a264cb4d0aee0f9c3df8463800a50d221bc3e70f7d0e3e5a686fd2ce90e1e5ad85ff16710abe3cb83f50fba254444f967106924a52117d4692c21089e26684371de5082eaa7882e83ff06f49ab41d5840a0abc2f9411b87be046c0ea86bd0f0a24fc11886bf0fdd075608d89e70f0a0f7c49f87c101421c0c8a287492262200208dc70303fe07240ea820b023608bc1ef80a1034a13c494d92e30822132c9cc896a823707fc0ea80a10e06082c278922708c24c2c08d822725360724971850d0821082e0ff81d90d7a419c10581c9070e4a6c97182e1071d0e1e05083df0cfe089ca0491d284171184330838683ff02841ef800503fe00ac0108feb0fc107fe002820b01420f7c381878503fe14ac8a2921b2aed07fe11781ff0052028438183df12d507fe050870309e2082c98a930b08c6132c1ef81ff09924e640d2446383ba07341ef87030f0a39f4b3a86412a66089c79a420bacf208c4a9d846301420f7c3c286bf000a1fbc9b5820b26b6514c01587e182525762231c20501d2118a3e7d36f2389118e1028e7508c615023e2c69f07751efe3df810b0c1e222c44683091156544418d47bf81420f7c7f681a48f3f1e7c1a2c7a5195e0f9c1a887bf05ee1f1473893771122222c1418905224a44541a28b6b0faa0a1c1808d9f1b423c9c35e86771b291f163df83510f4a32bc3e28b6b29f20c046ca86bd1b411f1654687bf8f4a32bc1f384131d8222ac44f831b2baa0614141820d25362dac14387ce868b1e9465783e717d61ecc3e2841311561efc4468d890c1e07641a247c58f4a32bc1f38beb16d60c046d087c526ee1fccab38283030a1f3e6cf8ee120451f16a7c86bd1b291efe3d28caf07ce2fac3d98b6b0c5e22ac454888d113e4494738831b1bbe53e41438d571b2a367c32f86bd05e24faa3d9c3e7014255b4455888d113e183c9bc95d484331af436382188f574e1410246258f0a18923d2cd2f03be26fa1a2d68f1a5d08061d393d30e6242ba055c201068a02ac1cf95f303f609bcabc87a926a51e7e0028bea8f3b1e54385940e8f23513401e960c8f1343fc6044781800a086a3bcc43311d652bc04747738dfe4c920b1c163171905f662e817d189d1db62ee86228bbf08c436089e7000a1f040eb82511902177c355802d11b91d8607885eb11e51cde0eb825086df0dbc37d940b2bad1c963f295ba88e31c94636814d174e11c467e878b19862dd40eb8a928e4b0f9c392446788ce0df4a29472588e246c467e4471998654a43928471182a0cf439b80b703be31b43a881d915251d46840874b91321cee45684148e6f1e0c3f285c5250a1cce3e18e350c2e55fca87864a8e4b1c941fa8c148e4b11c465b4719866e0fb4a414471a9b202dc6618005174e0ec4549811106720d5c44583090fca1e0c3ca85fd19ba1f0c9b58b2d0e3231b4a2083d919f23b6c2388cee8e330ce489b92fd030a0a0c1438ee119f102de05b8718849b1e1412640b78e6602da35cc3f5119102de3928ccb0d7e334466980b7199a0d0449c91251282203435c8c610c3e077c6644735850e45fc30747338e4a1af466546b9816e4ee43928ccb06720f9c35c93670fba08344a88959113e22c497e92b705060bdc1508b210e064c9235cc725199602dc66687070e1e1c5c6688ccf2bce0a0c35c937519a51c9605b8ccd0e4a3e84668872520761b146694725867202dc33893b9199a272c4e48c610e4a334c1da87b12a62502c49d8941041a2c841d3889f101a0f5c3978cd127a61cec467472fa6da1c3c3a09129297e5062392c339016e33343f386c519a21c3c9068217077e2c8475080ad272d1c7610b946f1ce11c6e087941e816f1ad405b4719800a2e6a05bc71919a21c6c14f80b70e0e272c4e48cd30f165064894931b0f620b440d98941101a1d041f395ca8e331c6c3558ccb016e1c1c3928ccf0d5a334c3c5871922521ec4106893b122a522c14188cf07ce318238dcb21000a2e6c3558ccb28161ad466940b78d6a334c0028b9b016e2c84355940b199502de05b86f91cf202de35a8cd3016e1c643558cca8e334f3c66740b78d6a334c667800517361aac665821716421e2c1a0893b12824fec48a880d089a1c143588cd10e161d0472d8b2329e9006e00d80b68477))) (q (ReplayFast.packedGroup 6 0x1d9c3b78557010a11940a840538e0e008c1ec87c313ba026c2698019053e0ce40438b6d05da36c44c88fb5040e0624a9e83eb0ee2071c1d482af00a5062600c82170f121e7c2ba8793102505b61ec80230f8604844ee80190fd609e489a95af2bc2167442c81c10e521d1c1ae41259b0a17fc69541218032085c09086f722d61672090d4410242006410b8e7111222414836867b024a1ad469541258bfe11546c286b319c9048600c82170dfa1f341ec83bf024243cc34e4121877e006410b8dfd11fe0c2419c828703120f2c17b86968047006414f8005286a048437b86fd0e025034689805b0aa2085c09293eb0d6a008c0484125a8160062090c005286a00640b693eb02420244355940b0aa10486002943502da4fac00c8121281a4f7c2a886bd0bbe016c9758c3482430014a1a816d27d6006414f86cd1a260484809940b00b604dc2a8412182da4fac0928005286a006409082170aa2119c35e86ab0d821cc416089c103b6075c03b416d800a50d400c829f28821ad4a068d130d8a1afc16085630aa104961ec8019053e04949f5944113ba5614689892a824b0834090c0052a6250d2012c299019255da00cc005024200649f58025024a08c42a880a10e0a50d4a4093d4803307240b68025024a269400c87690f960e9c050870507b2072c0da8315064a469c26581d50f9106d690a842e803307240b680250f86049438283d92cea10ac00c877b0efa1dbc1bc81fd04de10b488a4019804a049438283d92cea26940e487eb0032032405e80c709961eac1028e7522960d8a00cc025024a1c140b687c307b259d421589a50392006426781b503f61ea47e7822d06f107ee38287c303ae072c20d842707220b143e441b58e0a0f64b3a87c30142154c2f881a5083610ac0b28396803326940e4816d024a009400c87710efe156c0fd95f325c606d419241fb824a39d43e180251f2208940fd81b5064a445200cce75040a1c141ec96750fd626943e185f32a7a18ac19287a917de4454971905521aa016405d801904290726012812504622694296416d824a1c1401283d9039205b42698205134a0adc115850b045e1da43b3953d2346529a117c4d3040a0f644d2822b0a160adc050913901361f0c3829675045e093c7d5829104ba08e402c8f91042a0d3c22f814c847310b4971422f8efa1dbc33686e31f224a6a115c0a12272026c26987c30e0a216491186ed0ef61df43b3876f051e3c040ea8f91047107260128125046204849f585870aa105b6090802502da161c2ce8125045e0484012858714ba1e5c38283f5252a59c411581850506072488a81d7064e1bc2117c6511142228c47e89111d9907260908a5d134a1f0c09280a1004a0f640ed81a503ae072c08582b9045e07240648315098e445414692e3099e0a0c106831717ba1a24b3841c98a1e0c34102416d804a0494118812129625b3c3c5816d0df61ebc49d889f039108be01281cb03b61f0c0928705024217d42fb89bb0ed244d426585d5084e106c21580cb25b60ba488a41c98f861c141fa92470c0259c494a8283030a44542fa8769084d05b60eb8024824b04840128b4d03921f0c0b682670b0e463409b834707ea07dca24812483ef172438382ae82db00941d3816d000a153a0b6c02503ae0094090816d0fd60d1c0e48341127244944a0880d0f961f343c58b4d2bae27cc5ba8b350c3e0e1c3d381e5024a134c33285fb0701079638595d1283905b609081c9169a00941a0893b12722454892816d068e09e437e9135082e049411786b1070d05b609081c9169a00941ec95430e0e1c3c385838723a20492090c02507b21e0ca2087e702422d34092838f0f860d1c4bd918d0ca21ad41c38709000a0efc2a783390d921e4cb02912b126219d42a1855f09562cd428e8b1e82931e6c38483f50fba254c48192ba82430094a20939701471ad43628ee30e62028a084c1a505064e32012c025021213240fb4109896600940fb812101420014084816d2aba4f540a4943082db55749ea93dd02d9042609080a108d2042410693d527ba05240b6c3690a9905263da912d0489042609085ff08d21c141ef821325364b8c17b82e102123c3c55581490f6a4b1c49d85192256489c102844d09a644fc63d4149994207940b64109a5364b8c17082f70e0a0f7c10985ff089e391c5db8aab029216540f2810888d315dca1a805b27aa2a3423444b3804a07dc25984c9a7920f7c3d98440896700940fb8121014240ec2bb84b30f160d0449d912b122a210c64e84d3227239b42269167193512ce09085770f861c140028b8d27aa083497182f71e1e0f7c3f7866728324dac64e87070ece2162122c67b0b561b42090c11b1932048421b800517a9052619c87b52b8e4d7a090c11b193217fc09096cf000a0a745d84121823652c464c80a10e0a048494d92e305c2052412287b4843f00145d841498bfe2764a5885511a3229a431084990291048608d85ff13b252c410680051762087c72686fb1a32048453444699c8e113e31b928c88974b8c17b95c4888300145ee429d87c61efa10ad2752a4a00ba0dac1b51ce907de01281c92076565a0e4d05f167d063e19c83e70f261c5c32b903d1192254444f8931226e150c26c410d8f2a1e2c5a54025804a1ad4acb86c5070e3e841a3409b831e156c78040258992) (q (ReplayFast.packedGroup 6 0x8a042c0bd1d5e3ac4042809d21123cec74086830b02160c80e809f01ce420a04fc09f01ba3f1a04fc0e9211a424c39f82d3212206c402f84fd019a01ec8e687d911ea421c39186cd05d6148c83f409d81d24234245809781c63dda042c0e9211a121c05e92d50afa422423e848b00423e3c7bb405b89b6422a011cf77211a122c79d9088803f19440508f0d0a320dea00cc01900de007c36280051ffd007e00f836d0046016c0088440803301bc00f836d0046016c0088019013a1a7200cc09f010a01bc00c805b003e0db4011801124e2228419893b7012e523a04fc085003e0cf4011805b003205b4a428c98813b1b142ce40978d8a52c2042c6bd00de007c1b6802300b6004435f8d6480df016c00f806f07c60482037c01f067a006402d816d07ea06d202dc01f00de02142a88463003e1e5c011857707c6006402d82832bce1c1c40d82a12835016e00f80230aee006494b83010d7a016a042c023003e0064042857707c60cf40028c132869021600f806f89a61bdc1fa82af0e0e4ae43768601050646749599670803f007c0e58019012e007c03796c3060230d4011809d14ba004401e84d32d9e3bcc35587072466021204ec09d0d6a021204ec01f00320ce408c86bf2d9d025e00f802307f5021600f966a80df007c35e96cf007a1b1452e401f8046006414f8137000a021400f8f0f1ffe01bc6c3818f0d3a1bdc269809c80df00147ff801900463c3c037869d2ace085c355948e80df00147ff801900463c3c33286ab049e523c141969e803f02144d28019053e01bc37b8a9f09a6027c12b86650d56093c506801f040e02bc04b84f1066a44e2057d1d10e5a19943d386f70f1211ac0e281c70739027e042806f09a6006414f86f7000a008c04ec0af013e0f2436484d300320a7c54f86f7013a452c2a0850b2571027e04d86f700461fbc092835f08ca027c0b1412589a61bdc42c83bb011a3eac3b485f70a1624d449f40af89a61bdc3c2865f0d7e02347d587ef0bee089c0ce893e80df00640428005004604940b6806f015e054435a93c92816178464c86a9194105460118d7c815f006414f8085024a0014037833902da1c2c14387c30d061e4c32b88d520261cc405789170f061e8c1d7884d215e150cb04412587ce048600c8301000a104c45491252632048410d8287131e1d640a84121882622ac44f80191d820c6c10b828702421aac092408580b602149f5802300320a7c2e38005286a15dc35f8551042e3b02042c02300320a7c2e38005286a5064a05870f010905b60118b6282c7008c00c8c99296233dc1f393710c62221c84f41378032008c36286bd000a1ac4363809f193252c467b8a69213d027e00c809f0f3e1c745ee40af80464f243cf818f17b9027e00c940b25d23b6403740918d561e7a042c5510d560242037c02302c5014e3cd83ed0e1e506a011c06f0d6205b40428023134a1f0c002805303ae02ba029c0850046269431091a70a8e027c3e58052813f0e9c1ec81db033610ba029c06f010a1adc01189a50a8e469c2a9862104ae0e9c002816d0f4e014c00c829f0f5a1f0c0eb836f0bb6076c84780cb0a820e6c1ff82810d42027c1b3408580de1aac011806f010a474438380530b0e04da042c0530b0e02140b6813783025b3a042c053010a1fac2c3806f0d5604da0b6c6ab00dd04dea47870b02410216029858700de008c00c87ad0f860f6476d96cf03021c1c8e881210e160b0ca4783090d5e24e453491a080df008c4d280850fd609e437e9135026e134c0ed88592a7a01ba09bc023010a1fac1ec86fd2cea014c3e1917d026e006414f87ad03ae1b1c1b785db0f6a3c5449d83a7113e161cb6782c30241021601189a5038205b4002808500a61eb4011801903122f5c092940b291e589c2f0418980321e343d8893b122a421400c812127be086a042c1c10312001401189a500320a7c3e1809b010a1a7c17887368383014c0e080230bce42720e0c1c10392072e00286dc8393006402985df000a3ffc5eb89e50435070601185e700a61eb40e085df0e620e9c360946d21fa075c2ed41c18046179c38087850f860f644bd80532d8607240e0878b003231143d88287128224e4809880d224a079462141c98f0a008c3e18019053e1dec3b7865f2c121cc46228287085642ba0e0c4d30f160bc4127808d0bee30a41418185231506d614381508313014c2c396cf134606040b6c02300320a7c0b64181804600641fa80532c920abc4a88121113e0b0a0b6c7070582026c042818080a7014c2208005077e008c1ec87c313ba1c04a3a94410fce014c00c821b1ffe0a1c385816d0bfe2ec4a4586b5122a2f5c3c9960482db0a1c5ea8baf272a11543648b9e80a7008c3e18053026e05b46b281890b3a07dc2ef80168313006414386cd00a605b401189a506720f6414f870b02a20f841fa8a5d074e1aac1a282010f260a6c6d788510c3a007c105416d80461f0c3c283d90fce25ea029c05329620ce41df802300320a7ca208121050e1f0ca3a948f0fce0f64385815107c210bcac88ab1215d054638583cb119222943ab8959131d0486a4e8d7e80a70f6401187c30242277400c80532bc21672029c16d0242076c029408588ca14fa029c02307b21f0c4ee809b010a021c02988590aae119434f40858136093c770877b0efa) (ReplayFast.packedGroup 6 0x39049728f77104a20f400a8489211e05e42b48116802b423484480091c823ddc01f8ff50116005484784a502c6276a0bcc03f1fea03bc078901d23de40fa00ad2e5104a20f406985671c5200547aa416d807e3fd401d8167801203da0b1c0d3007e3fd401d81538afa4244058815192022112066c6ad0ba102c601f8ff5001215b42c188db2039025e243843d1ea2025c05881531eed025e2438f51087a42440668153012d03362438a170ada3d44286843d09b613848468fc701a613ec0a8901d019a054e026924082a301ec01f8ff50012008c07781b11f260b2c5e440979eee121c50b856d007e3fd401a8009207e136c270908d019a3f1c069901d012e023a058c4872cfe423c24780b0827717ac0c5413790ae01a2090d47d247a176207fc531003102c626d908c807f00fc0cf8fc680b71aac20e403f81623ddc019803f211200640048195039a077c81f805b203a05942b6928b01fe03dc066d08d1eee123c06640ff83b2033c02e862f001218fc26d909121160cac2f582cb12c6141c762405b801206a407f863f0c8a42448479203108a4864b2385eb00b503fe07a81a91eee033c02e807b00124234090923101fe04ec27c856d2116126450b41219eee00cc0678e3881ff06a40049231118a36dc16583f106da100c84340b1807e422400c802303b21d32024d09305a6420a01fc019007e034c067908d1eee14c48b1403f8032008c01f908f016200247bb8e410c8a423201fc0ff203a00fc0248f76807f00fc0048101891a03da07fc0ff0ada15bc84881950a2600fc81f81a901ea023c410825b0316177431440ff807e3f940049161176a065481f40f79ff2033c4a340979cf62ed2024c0f70092059c04b40af8d8a452a04fd0f1152102762b6856f08fa144c848400da0b600247bb875329fe420a004c02302ae027c7bb809d211e26ac0af81b71fea0ae4057800903ce0eac9fc4009800a3ac4004908d013a027c7bb89ab211e057c7fa815701ee068475781950c7e4244324903f001a3f1c01980cf2b4a42243bc950f211502be004908d0a62008c0ab8009211a00347e3809f1eee02744d581b7211e057c7fa80af21060ae407b81e7032a103c81f80ff210e255c1e3907f2cbe424c4a5858f20b503fe04f8f77013a423c0af8ff50046055c4d581b7032a40fc0f382b9001a3f1c01980cf001242347578eb107fe106c926959521164504848877909ca4222057c009211a14c404f8f77013a26ac847815f1fea06dc004908d02ae008c7228195210e40fc2838411078e41fa04ec009211a19140068fc7013e3ddc01980cf02ae3abc75880af032a068481f80ff211212fc04e84871fed02760068fc7013e3ddc01980cf00124234011914b0a824244282809c81ff001432284a9187605e4375870113ba145a072c00504a2054a057c09f1eee3fd40ac901d001242340068157004612d485183d9015e03fc0d2409f801a002484681570046027c25b884722aa02fe00e80af8c8a1bac28b914b0a8247ec1ec8505034a470c73b85d2813f0024846815705b2422404f80af1fea02fc011902720b6423c0ad901d039a01dc00e814f21ae159c324800d1f8e3abc758827d21064dac153886d163d02fe00484b9211902be004908d013e055c29880e4813f00248468157013e3fd425c80e4813f002484681570216423c0ad901d004606dc9008f99001a0694ac183ab09424fe2006c009211a055c00684851eed0036004908d09be422c27480bf032e40fc0cf8ff501e2055c7578eb102b2057c80e908f214602bc04f841b084e4244843908309fe17ac16880d5001902fe0d18009211a3abc7588818813f06dc04f40af82ae06dc0d69091013f4b642bf81030a6a188a025c4bb008d002600481570096129c023404b8012012c0cf8ff480973ddc025908902ae05640af901d211e06dc2c184a32b0e40fc2458a171ba202dc8458513212217ac3038694809700240ab8eaf1d62067c7fa815902be407484781b70b06021424b8153059a4574a7b400982ae3abc758804b211202bc80e8009017e031c0dc809f1eee26ac0ac8ff500ae10ec24b8e811f52459423f85790cba21ac07d95a4813f012c0809088801302bc025908902ae008c09b804b2112027c0578121203a3f1c0ab80231d5e3ac43a68f7702b23fd4754908702a23e940ca81a10c76191c81f87d7212203d40044151813e10b4057901d1d5e008c0ab804b211204843a68f7702b23fd475490871f8e3ac40ca9133207e03d496a9091001300241e3908b20fe1b7c17082b3053104de4d5874d1eed048690883928203055c011874c815f02bc0b28ff51f8e055cac3903f036e053c076804b2112048424b849b0202423a090c093142e4244004908a8203057c7bb40af809642240578ff502ae008c3a68f7702be03362c1908e815f012c8448157000a24b204fc04b2112055c011874d022a0a02025cfc701a6055c011804b090e122c7bb827700ee09f482d802121060a9c41f92a91052424c40182d32d91012e7e3804b1eee07c440b8eb925c9012e7e3809f0042012c82d84a704fa420c41f882b11ae59a49549092813f055c0119264813b1de48454097800a04a2042c1010b060e12011c0e301ba3f1c7bb8023019a3ec40198946804703a48468023211e123c04b402381d202f4042869301c6))))) (q (q (q (ReplayFast.packedGroup 6 0x19e5f190c517b6019c23886b717d2070c71a8f3f097a4c4410d4067976e16bc3da893b2256453466081c280b74fec10d404d948a077c1d0404b8d6a294a024c62f003100fe79f8018807739d4268823706c204c418b402387be0284084929a803b1e3429e868a803703547bd80371bc900563f19058801b195c38b8287067a1ae2004c00d001212648444009801a121c01f8ff500363ddc01a800907b600fc7fa8015211e159c00d8f77003a422c219800d006a121c90440158946003600d8f77003a422c040803f1fea0024011800d211200542b6803b212213fc025848d0916423c84685830a0e191480e854101de06c402487531f260354841404b8076424400a803f1fea006c7bb80350012012c09e80b08097002401f800d1fea4224847856700360074845803b212210cc7bb803508b622d445e88b3103e23ac7fc8097207d00ee00a800d2112006c7bb803f1fea00242c5857d030604e484740158046005423e84450096423402d804d212206ec31f803b015d016e025908d002a120c006908900363ddc011848d211e19140668540809b00fc7fa801b1eee00d4004806d016e007484584ff001a422421988151166182c260404b803a422c006908900363ddc004947d0242205440b862f11660414956860521210056006908900363ddc00e908b0012141c289908d2122122ca3e8121016e205430185a0801b006c7bb843b001a15b4b1f847d211a13dc2899091002a423c2478635017d005621d800d0ada11f4a0a94f71d5e3ac400a808502de5794166915c802b144c848801b1eee15b4b1f908d01ae424c27b803f1fea00d400e908b0102002480e81b1002a420c16992f2802b144c848901d0362006c7bb80d72126031c064805d003a422c040803f1fea002400a8815249e48c4b2d86e1210e0db4053401580363ddc06b803f1fea00d40048066801b005400d8f77001a423406b801d21160b5c8498501087600fc7fa80350012008c025908f091e01a440f88d72cd2147c8418635212206ec2c585132ae2060c20896d1013d012e00d8f77211a035c01f8ff5006a002496a90911bce02c200ac015001a423400d8f7729ee02dc247908f0d6a174200ac00d009600547e3404b807e18bc00e908b05ae424c2808ff51d5e3ac4275927f032e190481f8761212100367588eaf0046139c7e38507003a422c16b90930a0200fc7fa84e5009640740499091022a00342a0862f228a1d840a9400d80360032025c4e71f8e007484582d72126140400d8f770096058c848404b80363ddc067803f1fea00d400481b102a255f200dc04b211e016c24d843b0046013403b816b203a027401f8ff501de0074845801b211a13e4040800905ae09dc13e909320b6420c16980d90e7e3e4c70481b1035e41fc84890870a2644ea02dc4a7007e3fd48448043003a422c219801b211a012c84785670912116c45d860900122a140b5901d01de38a200dc4a1003619140bf86eb1b4d006e250801b2286013402d401b803a12842838eaf1d62006c0ec8da70dfa1d3c279401b807e3fd484790890ace128400e8009004601dc00d9027150a0084b4b8e5714921ad43558aa5153a39d4a05886c817f00fc7fa8009006a035c09b40afa11e008c98080af0c46005404b87c8809705fc025803f00463f1c05f801482c700247578eb11a76139c25f80491f8e033c8288153833240fa09cc567091a2a12024c7530e8e0122082d2f50eda4ab2080c57d0ba100ee2898639093a15043588f6e803b04047e384df003a423401d84a3142d00ee01d9089003a002409c881528fa3ddc0bf810482730074918857d01624242082c1011f8e012c00e4101803a040400a817f0a0a191425b86eb26c104067bb80cf020200fc7fa803b2112010c0a9801c82030af4011803f003a00ec0458ff5002a02fc7bb90890086059a05fd15502fe12dc05f403b89c206047e3401d803a3f1c01d8101207e041484881ad007e3fd4078801d1f8e423c00485671c5220e4420825b11e2062c26f908d091218d430585be820b00747e384e31d5e3ac493f86410031040600e8097832e3f1a01dc4e12111007625e801d007642447bb908f012e40fc09c8014812f033c01f8ff5121e05b404b9088803b423c01f8ff500123abc22181792112159c00a84a1227a04040b1856d203a007481f92791c762ed200ed5a7088614348b28f51142e0224014801d020e04142c889952d65060626d801482c705ac847803f1fea00240118eaf1d623d4403b9027009a416c00286ab0d6a42249fc8567150a292454e8489042e423426e8a3107be4512080c03f1fea423c7588eaf0046136c844856709ba110c28691651ea2285c0458553020247cc0b185412afe451201dcf77019e00ea0b1c03f1fea423c8448567253e1ab435293f914d24f0401e8cc5091a05ac7bb41018bba00fc7fa80090b1617bc80e903f03522f0a01dd08f211600fc7fa8f77006a002401d908d091e18d427d81368077423c01f8ff51eee00d400484df09b63f1c0809088802b005401f8ff5007600240b18097030203dc7bb4181802a058c0bcc04d0936016c7a8416382c60054004803f1fea00ec846908f02f23ddc026808b0876126c4374179891e03da0b1d08d01a600fc7fa803b0012058c1c58f7682c712c400ad08d007e3fd401d80092112) (q (ReplayFast.packedGroup 6 0x120c0168258841700145e0420188aa4b120e5c00503a904e63d680190402071c5f3834103be2504a85880d02723b2435e811b0d52481ca838a7728cd04e60e3813904160d0449d891522561eb45f3878b090e08042ee93fb20da210c0e5804505aa2cc2105c1c72a2908062d78599016e1b04100801903b23b22100c0192a3e54aa0f2c1df002104e609c87ad038e0ff476441c783b2006209cc0192a56547c32880190b2604e405081c703ca1e3c2cf41e5803e342209cc139000a079209cc6a30032164c2d3878f0f624fec49d8939089a44ac89284c5040204e4a0583a30f5a2eb43ce81d484032cf43ce8b3283cb2eaca058b3083970d044a0880d121624ec48a912b00321e3c2cc84870bba164c9fd906d0396113402281e504021c2c14442018d6e34b20f2c531212a1fa437e89a70d5e11d492f943f0832180417b831d0c86456a0e0d06d0435059e0028bb282930f7c17a4139a0da001410b804a824b00141e140b1864611d2053c0a701621c1435a866881b7058c98c40b18fca1c143d085c521ae0f7c9c1915f126609fc06d93c4814f01bc3628a3f1462115496286b5147501be03784710382029c0928a2f016229c40a6804b28162a52092c0b114e20534025806f08e2029c54a8587068224eca98889f041a059a058d03b152a029e104806f814e02c454a806f026e0d044a288b11282203409c8a91281628bc37c89a112c2257c9ea820d2ada29c439783a70a5e095c547406f82722a4437a878501622a543e08a8500de17f45448f3f023653845f38a2f213e29c2058c6bf0f0604943f38139152202c4517814d00960ce409b81192ab10496538814907da0014025896112be1afc09b88670d6a2a3c933864f12a652dc092855f150905265388149145e0c04002804b145e29c47608217030105261ef813915221be43e09383003104e60f286bf03ca1b3409b81390402103c1df86b50d8a3b8c18f8a8f0e6226f423883e121961e4c2c48ffb263e03640a481928403079410087932ab1080653883e7000a012c09b8a71040211c4385813928360bdc33f42098d8a11c209cca2f000a012c09b8201027211c2100c6c503cb029c0f284710d7a2a5409b83412816250451783df0dfe0c8c358935d0e2e2a3a0f2ca9503ca04dc3289309281651cc1069307145d079654a86710682250449c880d224a079454581df14e251ac0c041ff87ea51520fed3d10d9d03de01980f683f71f0c3e740a38f82028a069c0d31c9507de37c82c683df199420641dba0f60ada0d4c1a92c8d075602d8bf0801f1cb400741cd83d628a20e5c79327ad0726243886c838f1bf41f241c5a29e0f9c143959f0c02562c0c28def0bed070e0888ef083831af409b412d87ce04b20c0c137030206220cec037266e1b520cdcc6f06022cba0c0c6bf0032066c31786bd033a1aac35e83411276250449c889f101a449496e8471038244a4820922d07ee26bc6348f5f0302505a0e0c4710e0e1c3c4de95e7076631a20cec47107b21fb431283a70d5626f4aa1419b8d7a331423883390f0a1c0408d8b2f0bfa337c3e194e118de08ec18081b5256e33ec455865f049e227c1db418982da04da0c1c3d913b905b635e86bf0d5611c460b8c1106824db44a0880d02d9060606c84fb03fd05b6387811b15ee519ca0b8bf30c6658ba09bc1370301059e3f588cf05060c6c1f0816a826f059c09b8c6707ce060c678878b2a624dd4405820d05060bdc1508773164d04de0b386c5026e059c3f58cf10f161ec4a98816d1276083444f9603119d04de0b38b27030633c41da878b0f6224ec48a86b119d604dcad08cec826f059c4e6813683071b140b3c04919c2059c0ef8c6682cf059c00c4181800a2e820bcc5c522bd05b61f083f5181e05ae1d38ea082cf11c41f38167164e0c0495b872b115a1c3c49e8ceb06821ad4678416787ce11c414f816719e200148948ba10e2a1c2ca989375245e4dc20b3c3e7202233b400286b5174233ac19c87932a6a195c9ff8953109a063c2f18cd682c7193c7d741538f361c3c1f694d682a31ec449d894110f62034889838328cd04de3f58136827b157410d4043842e194419c82871ce24cb47a288911116010c306891106124b4cacd86d30dae0c6c06882df0a0206ac93641398aba085c6fa4137874e0cb41044131830a51e2092d2212256249447f91250e1e4c64288935124ce57e2090c3e7196904265208af302222cfa082c8e30ad5033e3608d6e81630f5c17a40a7800a012a026c70f074a51943a0404b809a029c52b86c9148e02c45288a4908aa4b1402540b1816229243648a472a1a1a9c52986791496029c52b8a4d206219ac2a540cd8cbe049205fc7e5003102c60268783149200642fe85c50fca1ccc52640a7814e1b1452c40af8e164d02053c7ad009b013481d8a58813f2924539881b14bd02760028ba8812f0f9c58e40938f0a3e9a042c5370031007e3858705003d019e0028b80802f005c61f405b976e53b402d87010f861e145db85ff17b6538481d8b9480b72edc4cb899917c6019c5e285990a8a1e3c931893b127244ac48a81c30bba021410d805b0ca241b4421845908a6236457881ef050e57ec1a194990dad02160e18069172a019c5e28bb70b320f9c0c8406983be0062033cbe3218a2f6c5db803d00ce16cc52b85e529d9) (ReplayFast.packedGroup 6 0x62409b8341127644ac44f89150162070410d878b0ca22e645ce951f10862b8c1f984712bf6071437e85370e0e4abc5c240b1813a05b400c8189026e1e2c9ea940b068224e40588b2b08ae2c7a058c20d026e0d044a0880d127602c41a0894511620284382932b270231aa058c705024e02c42384189813a05b400c81890ce2077c15180108313077c002811b15c6086c35e8471170a0c0498b818882db00640ef809d000a05b481d8b8482db02740b681372816076c09b93d5041a0d0449d889f111a097a0bdca17179e19940bd41db813a40ec585419b83b201ba0b6c16d06da19c40c086bd08e205b4002819b0bbe2e120cdc09d068224e4892953503131aac5d1416d8d7a02740c494a902d906260c48939224a006423886250d5631a4b15931883130274338937b0311027604e835103b601a4637847107ce1efc597819b256e3b0445482170462449409b81230121076e80f809d0032076c59786bd026e085c0ef8c6f2ace4ddc989834919f5076e0ed86bd000a2ea419c813719f6557486941db83b631bc0028437175108a606882a7060d022611a8228810f021c0448e3c8433536c0264017802e316a105c9d104ba3f047e8413383d60a92024c0491a96046c0994049800a2f040248c8504161e7c9ea820d0682251445893810265082e68281330bfe350c2fe8d3907be1f0c38293828267082c05b8d4b168a085c0248c85026635540c3c3011d8104ce36280b71a962d143cf800528162f0205bcb450d7e1e7c05b820a809301240ef8d42816f341436080b70b5e1c046828785003217f469c87c329c2427c642404d800a01340c38c76809b2e1c00c821918fa0a6463f83411282203449d888d049e01342268133041a39c2026c24f01420f7c14c8c7f068224ec895804d18f226d433d913f041a31ec0fb800f801e3b1214cc04d0d6a31e2127c04d18f21ad40c38c77161a31fca05824e830f1c4c026c21918fa1c3c0c3804d18fd061e18b83411282203449d889f111a44a410c8c7d26da06cc1b689b107ee0a645868f5f282e0c0c27d800505660ac45c391f5245654c49b883392bea1b5410782a1003a0f4432c80f1030e062a14cc3411276227c0028b872a6208340b1c0df26e1013602686bf18ed013610c8c7d0e1e193c4d8800502c6036c5c39351036600640268c7f068200747af940b12820b6c40682df282d013610c8c7d0e1e0c5c0028b870fca3d1c2e28c71258a013414c844d0a32489c5864317864631dc18b8c79043231f417980da86470c7435f8c7e863b086463e831718f24bac5fa43178d6a31fc355803d18ed086600c82190d7a0c5c3628c7e862f00141dc8c76862b4c9c8df430d84ae4ef4ac3968a828f0eb40a342f5858a4a7203cc07916fd06f603c81bc85d701e447742e980f2596a170c07910450b7e03c95ca85b301e491242d580f24732166c0790fe10b2e03c9044858f01e470242c580f21fd2158c07905610b0603c92cc857b01e446242b780f2496a159c0791d110abe03c87f8854b01e449b425984b23c52151c36d0301095639882550a16136c8d1429bad0a1e7a14cc799095d0a3610b90b085131afc55b42858d7e35b213cc6b5179909be0198d4084cf2f445aa940b1ad9097e06f860e8047042c011919f270109764e882a3054a419212cc0951c3d094634986ca83f7253c1b08e2e837f05cc2c1958683431e5c977404380f2010a03dc01900f6077c541407b80f62afa06fc10b004501ee002804b00f629040d08add0d7a037c98993772ace06141418ee115b50686520800500960c0495b8ec11152037c8929535012101ee1f380050f7e012a03cc07900f63cca03ec6f7099a1554374407b913e01ec03e4081a9c2006203ec06900f901fe35d801880fb01fc49d889f00f901fe1a0807880fb001496e898080f301e443c830900d206844e2807b80fa01fc7964079834201e44be8069138a01ec03f89f5144a1af450992d304a101e60d083df00d2271403c808100f60974451891103f627ec1f380a10236284c7568a2109a608ac7ef81bf1f7107ee12f81a1834200620eec1110e3106863c187e5034240449b5808100f601fc3e19259014237c40fd8e00834301ec03f81a124b2233477641a180d2001412c86c304de07643f281a1050a1f5413341a184de1f9412c85cd03ba14c492f81d91eea1acc4bb878300fa01ec03f938324fe06640d082791f6e000c90281111f7e1c3c4f1426f84b226044b882890d86266212cc7e50f060a3412c89811316260c4b8938304de0a244cc426f80fa01ec29b819924fe07640ee8fbb09ea3ef43a6848f1ec109660ec827904b209ba146c5cf0b8a0a341378984851b01f403f82851302261c4b8828913321af44c685fd13121e5479683cf2896228c300870712224ae4968428980fa01ec03f89f510f20c24796428584b209e603d807f12ba256c96e88a30c1a4b4c4fa89650d7a25b212cc11104b109be03e807f12e64cb410b86bf13ad099e133897283f74e440fd42678dee3b6c4f089d700f601fc75e425f8bfa27a212ed2dd04a1096677e92dc84a300144cd424f800a2e1a122ce2b1c361cfc718423b8bb64fe478a42398dfa0a1211bc087011203040618dd4846306045d4422f8b860062116ce1f1c421f5a113c1bb22a5089612f93b6842b42a4910402d8902))) (q (ReplayFast.packedGroup 6 0x3b9c7458ed300ae006c78e80758d9a1cc2009c7850f061b2c243806d04a63b9c74588f7103e235c00982a11da6006431785251e3a340427b851e802723dc40f88d7006e01b4773807500da3b9c3b387d10e7e3c7400985151a0101d690580b30a4101463c287d10f0e585402884f480af00dc3c187870e7e075416987852416578c10b881f1a4e235c2ff8524804f0064298807501ae01b43c2878301d21b2c34180571b7a36cc0138dc90a0e1a4c34c8ddb1b6a4b0c3fe88651b4a4bd407084df1b9602a489d8db8804f36cc6e9806d1b7a01bc3c287d30f061f4427380270592369400c82a7107e14ac29c81c9104a074493b80cb25860bbc6da405781ae03a4037850701aa3a742468e9325fe03f42b6805702d903563c2878301d201b436586830d321a4c283807501aa05a497f80fd29a215b402b80950306386a0b4c06f00ea03a43c287830d961a0c349869901aa12343b387d103123adc0b492c309be487c374881503010356283805d00da3bec7ab8ec301aa0b4c0e687fd10ca49dc70392f501c2137ca688f431e6e02a42808edf056e069c7ec407580ea12d407440ff84d23702074c0e90c8a28e203cc78302e6592a03ac0d70f0a141c24f806f00ea36cc74e848d1d264bfc21d8fa90ada05b203ac0ff093e1a64349807500f106260368dbd091a3bba03ac06f01fe1a0c036878500ea36f47818eab091a47b4777921f09ce10ec7d488151be616a470d407581fe01bc34187850fa201d4236856d08f202540c18fa902d212346da87fd1b49060e70a87fd000505a675b87fd1bfd01d603680d714c201bc26f94d100ea05a475b848d1b6905a63e887670dd21a0c3b5878700c207ac7a78865243e4bd445b8815030237246e28ddb1b9610cc28082c5098603b40b485af0b46117404a86a31b524ef402741698f06298c2b385b10b2e36a4224884902d236b20c0c783091a59ec79e85bb0b62052e5318d3280f301b407f849f0d261a643418dd31df63ca47ab8ec300ba035416891ed0ffa219493b91f51c0e4bd426f94d11e863cdc219850109820b2c15b80790bba3d4c0d38e530b164cea07fc7850f0603fc365407580ea37240228db281af09d406b40fd8f0a125420e40d781ae03ae08a8f0a81cf0b3c89395e281af03a46e08507093e01bc2a0848d052901b603680d70fa211b4a688a171cea01b406b87d1142e11b4a6884ed01ae01b43c1827b04ca1d4c45c80e702ae2f9cae140e783be03ac3c183330306076403d4075807200dc749406d81ce03f40ab848701ae1d8c3b5878304f601d413282711b82002474581eb006e01b440a921f1cde3c1c46382731c8605bc0b28f1504b20bcc2cc944c81cf03f40f181cf0ec610842148157090e035c3b587691e0e129c6e0826504e2231c0048e8b03d600dc0368815243e09cc7218f730f92188c0738f1881fb035c17b878304fa09ec36386b71b82128c78a80fd05262ab47af807a81fb1f4c3e587d102ba057c72181650459039e3c2878301f9035e07387630ed6035c0a596a10842039a0a5c0d704ae060206bc265030211ec07380d7134609b206bc1810d6e09f40a580e70312055c1de81e323f6035c788418983021adc07381d30f0609ec11d416d812a384a0a5c32d01cf060435880e70f0a1e0c0a5827b031203ac734816c81af09c43418dc100123a2c06b92f9102a1a4c90f91ed1e3906260c086b700de09f4132827b0296039c341856d1e22370400480d7091e062478a8f070d26160c78e8e4309fa3f0a0c4c4231fe1052e0a580e703720c4c205414b84f6039c3c2878302d9039e073814b03021dac0c440e78ec61dac07382e505c64ac2073c1810ed61f4c3c380e704ae5174a71847b0195062613d837e830306240eb827b04ca08240e28181003107163b387630ed61e0c3e882e52b1e0b9c1ca944d1fde3cba0c0c7830f0a062413881d70302071436542098f061e140c4827103ae0604132827b0d96060c00c81c58b86186c0e2914883071d9c3b1876b0fa20b940c141d78f061e140c486cb0fa61e1c18c81d70032538c19d41c586420c4c1f4419b8e2e066a0e1cd910e16364a0cdc70f1b2d062613e827b0fa237043a986c71e2201bc247848b1e2a3c2c91494d109e1060eac78395002106063e987d104261fda0b6c7911e0d028e147958f1bb1027638280a1099e117c279406f800a01a40c480a318d205b40c180a3197e02740e1806e813b00640c0809c8307028c65f816d003202743d18c110e3204440cd418187821c920b6c0a303122e8a093c10b071902fe1d78f1e81630fb47cf40a38162049c0518fa11616071404e81830f8615247d081df1615028e387873d0d06071404e8783017e0f7c0a487d70e623cc478f83af013a028cb1540bf817e0272093c16d024e1c740c0416d800a05b4238870f0f2608c409bc3012b65049e1048127026e00149f0823180d22e12104c09d02a608220e2c705024e04dc03481c5000a2e1457183e7046a11c4180841311561bdc48a813c838b08c40e242358faa1f1c505809c84631c14034823116161bdcaf08c6a84631f1c04e87d50462282c23842318e0a08c404e86b516521e4c11887050dee2cac385890c8463085c0c341db8e1e1c6a0e2c701026d062635a809c82db1b1404e41278d7e0272058c209013b02740b680050032) (q (ReplayFast.packedGroup 6 0x1f443aa87630ed23d5c77d8e530b22192c7a98f4b05a6140c02f81b10e7e03642db85f3142e121c1634037800609fc78a4027804e00ce13f8002804f006401980270f0a1e0c1284033894e000a013c5370006009c25d837500423e3a013cf111e2a000c16b84a71e16006e244806e800f1e0c08040038006021400340138f063ecc78a40078fa201b400186c70d623d443e5875505ae13b2001c1c700ae009c00980071d7e00dc03c80030f0609d40548e98800f000c03786b700ae001c39f803700da009c03c880500ba000c00987650f0609d4019806b102a207490f880300363b2c75182cf03d606741b681251346103c20f82291e5e01540de96b5048a3d6c72c81bb01ca35242b680951ead006e036880500d6205c75c881504b6014473f801b107e00e200dce7f2d2a20fc6f680dd032e398407880831d4e01d400d408385da1b941138ebb1d8e06b409d405180da2014035881500ba0b3c02880b31bd20374041921f032e39740658e8305da1b941138e951d3e06b482540cb8f060dcc1e3836d1d1e107c09240b38f0602a60ce836d00d20492028c06b102e3ae40694037800e01b40138079100a000c037805700261e143b1876b0f0e0a0435b81c71e22002439f82cf1e3a02a40288815102e48c475c80371e322aec1ca80b31296067c11f89191bed02ce3e987cb0fa208b405995e51a9215b412c403789f600da059c0090ec61dac721839901de056472f8f0703722152028c027000601e403688050fa61f2c3e88050815301bc03687d30f961f442178abb1e3213ec01b881500a33ec40358df7006a067c116403780ba373415e8e6b0362065472195870ada128c12c400780da009c03c88050006015c00987850f061e1c0288037081e0e9c20f817d01520a7c0038eb305a20c3c442924f1f6201ac01a8038800f1e143c382cf061e2214927927711ee3ec40358007006a01547098e23047e0dc44bc8e0e815301b44028311110a493c93b88f71f6201ac00380350072015413a8e1280ab0ae40cf8de304e637ea01ccded033e385201bc05100da009c03c88050006015c0098055007200cc0358d412416207c75f80b32a9100ce01a8033006e384c0cf8de8807301b440287850f061e1c14f80a90196366ca6e803881970b3c3c1878703aa1e141a0940b127625146938ca7111a22c40f99107033a518cb6040a98f061e1c0ea806d100a1e1475f8e7f11ee085c40f8d2711ae17fc293405584ea014201cc7830f0e07543c28d9b00aa00e4af180e7102a0a3490f86551e9d00e601a803924b901563c287831b361e1c0ea864f1bfa0a344848c5d11260eb447c835a80a31e0c3c381d500da009c03c8805000601bc02b80130f0a0a0410686b700120b3c02a815725f6205440e921f10060c2c14f80a91b361e7c028864f03d20a34b6040a98ce6091c1a091ad03e501563c1878703aa1e143e987cb0fa20154116803511f23504a0585b9159d01563c2878700aa04a411f819f053e09bc6fb40798152009c3e884ed000601bc01386b701521f4427a84a32c4a374c2b680788153000c24c806e80f302540cf8da88007015c00987850f06121c0018db500f237240548db30d961a0c3fe94d11b4902a600193da80f3000c9ed80270006373c3c28783090e1b2c3498ddb09fa1a0c2448dd300ae03640098db500da0a046d9807905b236b40d88dd70c76455a001c48700ae004c013806d0f0a1e0c40280031d7e02a40fa8f4b0d961a0c788827500f23a6472792c30ffa487c701881525f205640cf8e2a8153000c2438785004e004c75f80570fa210eca6893ef228e380c74c86830ff9000e24380570026122c0018eb729a2045416b8ded1cfe3b2c1698f788007122c001827501d5000e02b82cf091e122c2438013004e01b43c2878305021b2c0018e931d3a10eca6882d725aa01e47d48de91d463a7c71b8e1309fa06c47f340038d060b3c247848b00da201424387832586219490f91f51d72205497c815700063cdc34985d700f23cf42be8e4909fa0b5479c4003907e055c3c3878518761f44a68846d0006381c2c181591bc5015e009802700da1e143c18ef71b7a3aac4028057102a487c054848709163bbc08a82d70d963a1caf796328153009c0368ef71b7a201402b8815243e004c75587850fa61e0c3e887870152032c773817700f6035474381eb0032077c70e819f06da0b2412592bd0ca612b206ac06d04ea3b9a065c02700da3bdc6de80131d56201405480cb00da03dc6f940cb80da009c77b8dbd00263aac40281c701521e0c03d806d1c3600d402b8817080e205412d9231249e01740658e3f01de045c06a80d7176a065c73340d780da3bec3c1856d0baa065c31d8e671dfe182c0d440d58b320252065c06d1dce386c0659587037e15b404a8efa819701b47738e6701ba06dc8f28eeb05b606ac0de83c705d23bfc76792051e0502a602b88171d72205402e806d0fa6055c77380a91c36057c0ac8efb1c7e06fc8f28eeb05b606f477f8d490c760e9ca1040a980da067c7258df280af01b43c2805711ee3ec403592fb1d0e37cc01a81571c363b9c05081fa80af01b40f88eef0f0a1f44243848f1df610eca688fa908da386c36d858302b238fa009c027002609a4788401384d20984036802701fe201434c87850f061b2c2438013222e) (ReplayFast.packedGroup 6 0x1d4012834112762454895878b108501fe034807f162101d60128069015201d481d8b1080eb00941a08059015a1af405586f30f8201a400c940b275e01d2056c02500d240ec64940ab80d2394464740a9810600941a0893b111a0164040ce71047a183a03ad03b1715016603a811b015201d40128059068224ec48a912b000a086c040954d179502a60128075012b0d04048c93b0117227c44680859ce2183c10680de80eb0094034805900ea0214045809116222d4c385904081230094034940b191e51846b5408b811600941a0893b111a39c4042408b804a01d402c8069068224e48928941101a24ec48a878b01161aac360806f01222c444ba8b5316d22d4417e8305131e507438682110d1a0fbc175409186020a8464994511921022e0128f5f28e61aac6b8408580ea00940348059000a2e2c10d946115d102060e08bca80eb01d40028bd080eb0064034802500b20d441338d7700220d0449c91251282242c49d891506da18bc3558d730ff64b3ca2887171fa64fb427f8373225206cc453861480b30094002805900ea099c002807517a201a464a8025068224ec446833906aa0834011407580d200940408083281601fc58883411276227c03a816281070014034807f1715020602c8005179601a464786cd004a001e1f3800726e901d6106807500ff40ec0124075804a01640028069191e4f545c5405980d201d464a8069004a26dc00286ab0d823244037804d0f1a16bc1a09365201e4db43878f5f1276250406c851b03660b44446890b05661a3c02c91f507ea1b5203ac0250236001403a8bd116aa1b040378d150b5e427a03cc6c100dd01d6012811b0d560d0449c8945224a22c4940953516a101660348e71171500ee75c82c0804b00946bd803b0d7a35ba01dc03b187e016464b807916ae0a7403a407980b2325c01d8c3f004a35ec03c82c3223235e414190a50f3e193c002828d17a501e64508331276e01d202cc003007630fc1fa80251af60f644138d7900b22d5c161800d11421e7c47e86af00de05345e98217260a345a02cc0030fd61bf41ec87d701422fb4193921704ee02d201dc003004a35ec37e803b07b21fac3eb805916ae0284193921702d50166001803b004a35ec1ec88271af21fac37e87d7050e57845e980ab073e3b5201dcc9707ce00ec5ab800517a60ce4609403b87ce1efc03a4025807635bc03c811b00b211843808d790e162d5c39e828700fe1aac39880ad004a3b9203fc0030e160064a708c9700db0f9c0da875929ad016600180791af200ec6b7811b16ae1c0402c87750cc219749ce879f01162354143891b10fe00644fa94e1192d016601d8d6f00f235e408d8b570e021a0402c80c9052e0a1c13b858d00da02f40648b570e7a325c0f0833306020f9c850405980fe00ec6b7811b16ae01e46bc82870e021a04ac2820d000a016413a91bb07b201bc01d8d6f0e7a09dc2c686bb1ace150428e90aa80ff00ec067407980061f0401d8d6f02362d5c380801929c2325c18083e70e561c3c048406d87b201fa02cc06d17a500ee02c8915007635e42ae801f16ad00ee02c889f111a44ac01d8b57000a043c5e9403b807601d4106833900f100ee05083df0dee27f401d86770cf62f4c326844d06b2028c093407981424a6c4d4828325fa325a01dc0a107be1bdc33b867b0c9a1134051803b071901b60c38c9680b3000c02c806d07be007c73a92271af21344266935b2a1e192400c406d800625444928b57000a2f4c10b833900da52147388d7911221f0437b890500d619dc3a094670eae325c3ed863329c2359a036cbd316ae0a0c0018339042e52149bb8d79192e1f0437b808080b3113402c8b572b6e01d202cc07905062494036801f040a35e4373829101061c3c3cf805925c600145e9831f0046325a02cc20509a213349ad80a107be11344fe820d00b257c433d88ff0612021461f833d07ea0c6c1e98bd3030a047c0d2408580061e9c1b280fb020e0692041c00300f2007c6bc828f0522249403682050dce1344266935b12a227f40ff8743187e0bdc97180592a9e1a1c69f87951d8a07e203cc44d00f208340028d0b17a501e62268951124a4a6c5ab80af1af21bdc035807903fe519c3a184e1187e325c17b83a7041501e64a8892500d638f43a094670cca325c3d281df26a218cc6b34075800a2f4a036c44d0a32136ca2d87410a2235e438396d10f3d01ae383870f0535008e011844a80af0fb4447405588aa01ba028cc370d7a30f201cc6c900dd00de35e8bca806717f40264027800a2e3a009c00516f9001e3c5912926e254c4405871500820a843bb40038006129c0198013000e1e0c7058003000e164c2b6817504b1004e003859300061e0c5f3856d22c60962003c027000601b43e587d1000e00e43aa827f006e05c42c180128073001c00187850f0600e4365827f04d609dc341805102e23c5201cc003097600da003c0370072000c3e884a5000e4b54b3f863909d900e601c800309721e143c180550d96009c3e5806d0472006202ac683000600e413b84b904fe09ac028807122aa3c5201cc027000601b43c287cb0f061f443aa803909761b2c13f826b04ee1a0c013806d1d163c747218f191e223b9c00482d30a0606c406c813280a3000c03680471d163b9c00487fd1bed00e6013806d0f96)))) (q (q (ReplayFast.packedGroup 6 0x40ec256405b868224ec446860f005f0064002807f023600bc572809d00b6033c10d9473060203560ef804c819f001404e805b00fe046c0178ae50c4a093c1808f5f0d56059a017c037003201fc002809d00b600bc30094c30436197c8e3807f00320274aa5802f800a016c05d821b005e04e42d785b303be154c037804b217e004205dd5331fc6046c37a865f0c4a1b0404482f9044650b435580130b6a1f14178811d0b92134c1f587710bee38641ce88c72b0d00be8d08941101a24ec48a889f2a663f8c00286cd0e161d0428c81df00224c5409786ab005e198c141966d1d4a1d7497e8b9080ff0064019821f000a027402d80bb00fe2e3c1f3833f17be17f401280dd23a101fe05d87ed00fd02ee002805b0066086c385912903be0f9c5c7409d8066006435e821f0fd200142fe80250dfa035481d8b8e810f199404380bb018a0a3c1974083a0c25adc76b8082813355940124095841a054203ec70509e2026427640338066025403e409b88ca0274148809b005d01f60028341127644ac03e81c1041a245410d80330ca2114203ec0330f82033c3d6807d0396028e05f801880fb0d044a0880d127644ac39e80330f8202ac05083df0e0a1eb411b87ef00fa083497181f705ee1d1428c91311d8901f605083df0e0a19dc33d864d089a028c03e8ec4819f00141a0893b225600cc382867107ae0c7c19492e3041a14b40e0407f87b2033a01ec5f3004900ce03480050066037c03f834128162514a49805a8067037c00c807f01c20d0449d89150066009401e8f3f000a04f402d403d800a037c019802501c200f41a08939224a24ec48a807f00b60d4c2ae8b91043619948e884d3082e1c1c3bf922d225218041f0830d0bed0386a0580dfa076086481d800515c200f41a0893b111a183c03f893916361e2c1a98b1704ae01340708b750aca19945168191082e0eb4119407f81be01fc1a08939000a40ec070cae1163201343c5845681bf001400c8f33021e01fc48a912b043644fc2269053097a57aa03fc0190de61f0403f853702c103763839040807f213c0028be501ba32a4b0b87bf16ca0374654800517ca0f9c19c803f1b3206d40c78d9b0d621e7a01fc03f1aa21e5406e8ca907ce037c6e187de81bf00145f2833901ba32a41f387950bba2844300861301be223444f835706aa4bf41e680f1008207b40c2818b0bea17dc4298543055e24c432d84d31b31037e06e95db195103760ef94b080eb1c1403a40dba1da439c2f59048810b085c0fe4049809232243628084809300640428091190603741d886b501b6012206eca75010a1f9406e806f000a2e240488c83009a237c10b85fd161e00943e180aa81b7218406d40dd8d920212048c6bf010b024403780051712322c06e8a7501be24ec49c888d224a021464186bd0e02046c6448b0f009a0afc2fe80251ce217841068c870d56004c1d6865f1e46064408e8232810b322c06f893b113e22340028b892816021458740df812201bc64582bf2341024664586c1190600145c4940b0682024458740dd800a2e241a0893b111a56ac02640038006462206cc0031f45035e001814881ab000c11040d3800622ba067c003127d033600194e08197000c9bf40bf80063f2205ac003070102ce0018686815f000c41840ab80064daa054c00324fd020e0018fce8103000c07d407f80063c9203ac00322b10166001863c8087010c39a401d8cae0d044a0880d06da404c3848439262e007406c8192804f0f1461240138026079400c401380b20094009811b004e17f41a08941101a01d46128af90032189418e95190d56308203ac01300b200942fe80190f16189436c831c80b3004c35580270026197c1be84d300321c047d5861910b2095423b80cc804f1af4009c03d038e01a4037918700b2004c034806f230e0164013806f230e4e4a02cc78b00b22dd460f939300990166533939314f500de2fe802580d20094041806f006e02a464886c5192a0a6435f8201191d00de002803700b201d45e54059800a00dc0128279006e009436280ab17a10146385821a80730ec400c40378032076401b805900fe1cf435e80510072343a03fc025006e020403f86a7015d01fe040807f006e077401286a71a1d020601b8059010202cc68a8d1102a6306a059c03700b2020401c805106d630e201cc1dd00fd00de040807f004a085c01b80a90166237c01c40b3810234540ed8d1080af015c9db40af80b230da056c33707da55ca040c01900ea02045a780a916a200dc5aa80ab87ce036a054c6b50049020601280830d6a020401287e502f2000c0408059015200943f281490d8a01bc6bb8d731a7a124c68a40a9800600943f281490e7a1cc4054801f1ae102a600180250e1e02fc9b540838d920092040c003004a1f94207936b10c6101407c407f886e28d4012807f042e3b0418086c5157901fe144802480eb1afc0124059804a1afc02c8437169d016600c8037004a0a1401286bf0602009401b829f081e016401c80250fca05e42438025075e1ad46b4870f2066432a02cc02507622adc1a883af0d6a1b2486b8d690812343c3878111200e4e2c24040378d8a0096012803700b2502c041405980b21af401b8075050e00940348c8f000a4dd45e5403780fe00941a0893b111a016404080a9000a00dc02c40a980fe) (q (ReplayFast.packedGroup 6 0x5e04b80050066001c0a380a301ca03e40988012801f021c007400d80f6072c03d80dd005e03ec006802706721bdc00b92fd2b3a0a0c0c285fd022e1c9c02d40178f7e0034013833906a222841988e710bfa03bc03e814d007d003619c83510f7e020cab3958b050e03bc451803f1222514403c4007815e01ec19c80e7001a00bc02680910f2e005c1ef805105ee022c1418053000e2432045d5dd25f9014e37c871100d62f82028d3cd252e014ca09802705060f5407b4017813a0222006c0e700f602bc19c808b012a005c02880830f2e17f403e8027001a03f4084407d86a202cc37b81170792016c0c281070fe603bc01f405b822e1bdc099811f0ef6023200bc07b015e0ce4073808b00fa016c0da85fd002d01f619c80e7012a17f403e956c812b037404a807f0f2e06d401386f70bfa02cc08b80f70e1e4f840d0803f030a197c04681328117039c03d80af067202dc06e80950f2e022c4a88123131e03dc01385fd016502de07387bf015d02764338301013a00fa057c005015d02ce37b81170cca5b443778707050618b203ec797115622a444f91252c7242dc4c781850c0201f2057c07b03aa035405d80cf0bfa01d409c80330f2e04da03dc019017e001403d80bb015e10dc04440af80f6001405d86bd007e02dcadb407b817e001403d807500660f9c2fe80af01d6180407280df0a8a1e5405987df12a6239c2b940eb8a6e1bf435e803f03460664ab684f1026622ac25e8027122a57aa03dc0bf00f62234aed407b8c1e044403d40bf800a035402680b700321af401f85fd013602fcadb807e816f03ac05b807f02ba013205bc0eb000a0354026844d016e052444889110bfa006437e853320a61af40a884bd007e57ac013414982b239c2075c005029202ec1f3843701121af401f82170dfa39c49bb889111160a0c0758905224a0aea05bc055016d057600c80bf0bfa026a0acc217016d052635e86c7029102ce2cd807a815f17f400c809b015d01f6099802680b3045c09987c10166016403e40938cbe1f0408b809910fa28340468207012504b608b8ef30cbe1bbc176902f0d01036e06d812d0d35024e051809282a3045c276414d8f2601e20a5c3370f2e3d92087d02921ea05748b18f82820f197c0c28117022a38f477982830e0e48143c4944b01325112066c0bb03aa00cc06680d506020f9c2fe81390e550336019801d0dee041c0668018816702cc087811e827704ec877414980aa00fa09ec0a3007904ee87b85eb2099041e01987c1003b0074083413983aa1c1c00e870f01ee045cb684133822e0092037c49100dd04be28d806e825b122c037406580ca01ba094c48d00dd049e2d8806e824b147403741218b4a01ba012c5f70049047e2fc8024822f134c0124115831a0092087c4d70049039630b80248167156401240a38aa6009204dc7c3004901d603a81d501461f0c05940758166039408a86f9021e1c1c3e1873d023600fc05084d32272081422685190a16144407b88cb01361d0449289232256227c892867b0cea083409692e301aa01d48eb410f821e0456013801f8236007c01f410f87be02cc072822a816702cc0124107804e041c00c410980f200fa083c1d500da077c06a4101909a254c4c740d981b2477207ed55724e102de35e803e816717f405d407b83b201ea04ec05300f31aac07b402781fa01e40598025004e02dc00c83e70f86009c05b8101013a1af4057803f07ba086c10b95a88203009c05b8301082622a4892931901ee001410d8ec1042e03fe355803e81fb1e040138437016d02ce2fe80b2800f001c0a5403f800e00fa035c00700d5005e003801680f7001c03d40fb800e048207cc0070211025e003809681ef001c3cf40f1800e568a077c00729b903ae003875a81d3001c7f740e7800e5132072c0071339038600389c281bf001c5e340dd800e32d206ac007172d033e0038b828177001c5dc40b7800e32ca059c0071a6502760038da2812b001c6024091800e309a044c007167d020e0038b7080ff001c58e4079800e2dba02dc007161101460038c5c806f001c5a54033800e2bca017c0071a69009e00381df0b39007602881d4802717d401240118336070a003c0110236001a008c02f038e01a4019801114f610dc0034011805e1e2c5ba806920760132003c019000e00dc00986010022016c35e80ba8027016c008865f238e4c6a008c00700b600740098010803b001c02d8013000e17f40128341127624e4446878b00b61af40178e710c1e2dd481d820d0ac2159436086ab2b9a01bc380864d01121a042308083012201e40138b19003a2c5a03cccad0cae32c2013c5e1195629fc1d682fe80271fb42fe80250f860932003c0d500b61af4003805b0d5629dc820400780b61af401780330d9a1f0437a865f13ce022403c91a1127223940098027041a1aac1be80cf0b6a02cc50684d3004a001c696854b1a11009e726802e8027016c017878b002608341e2802702a22be203cc05b0d7a01fc03c805b0dea197c04489e70f821e2c2d1809506822504406809d041a1aac1be85b5019e02cc59880b72a323422067c05b005e0ecc331409d868224ec4468e71005d025602d8c250026025457c407f805e0db42de80138d82004a02dc06900b600cc81d8c7680b700640ef802f0032016c088800503b2) (ReplayFast.packedGroup 6 0x6c420a88ab115a223449888c106ae46fc2a180f3008208742c8885b0b2608bc91882bd059a55f4032843500dd01b619b870f001a005c0e383ed0ea22b3a028c00d002e353a01fc03f0f261c841f693e100a21d2cab782430c9e0cdc38b8415246e22ac0d8888d113e24c41ab80f30bd20a2a028c3ed0295000e13f8002808b0114001404f84f6000a026c2750005008e0118002808f09a4001401f803e000a012d2210c9e2022001c01900da0144027800f29ee01b432280030c76011c028804f009a065c50b80db00490136036864500a2013c4ed4047808e12c4036404780da1914036804d009e011c02889da80db006403680490a56144c325406d80da014400c406d803a003c241406b80920062034c0491cae55c43254007814e001a030c069013d0176034858480b701a486e405980d20bca029d011000d014686b8006809f1734003404d8b9e001a024c7e5000d01163dc800680871e84003403f80d2012201ec069009900ee0348ca6807301a453d403780d22a0201ac069172100ce0348b94806301a45c7402f80d229f2016c069194500ae0348bfe805301a452d402780d22ff2011c7bd000d00860348b16802b01a458d401180d20f9ca97400980d21012001c0070d92001c00480390005002600380110012000c00a85cb0d6a120a008c2710021002603484f7218e00244bf90de8013009c0118009059e018400a8003004200ac15b82ab005100ae00a8003035e00a60b79028804f0054001817f0a75008e1308011800e1b140038069000600542e580230482009c14086b50d7e109424194f721f2030c06480bd018e43a419980110df205ea013c01502fe000a011c00904d6001c837801500423e0c02e87b704ca1ad4863853b2cf620540038003002a172c7899033142e00b406990f921de094c101838905a63a3481481af21bd005600386b521ea000c7a880151f0604a4874862729ee144c09e813b000e37843e682b4802b01a4135800904ee41bc013836d002a120c24080c712fe00ac0aa8a2a802b001c7a880031bc200543e6807300e21afc0118e17005243a487c80110dd208dc34f814303dd009e00380030d8a01cc0388023005243e401794f721d21afc0138010805f001c011802921f20b74939886922c200bc06380c303d601847a890ef00061afc83e841d0f9a43a4219804500220bd45e780ed0d3d00be00180210906098c2b68145034e04fc81440298a2a1ce2013c0031ea2009c9298480804f001c5d2907c8047001c7a8800301820314064848308fe189c35f907d088e43a43e68bcf0e6243e4008c01100aa29da001c00700d2003c00180231f06011c20090d720b2458c1a64023800e01a4007800321ea04a4874862729ee02f406390d703cd000e00380030d6a3d447b7802309dd000e001900309623e0c01a800709623e0c78980210f76009c9448fda804f13ac0544023832e00ba001c007000a3c4c01187b70d7e1ad47a884ef09da1bdc001804e804300740138a170041008ead28c3b000e1edc33e80808043007401180210bda043c014863b032a00be09d80248053009c00e8023004217b408781570ba5009e0348007000a007401180210bda055c86b938b2a764002011c0070046435c00c4023836e00847c181572b0e05940a790030206057c87a801d02ae174c31d8013142e04ea010c00701c6055c01190d70d9201dc01086b50901008e003815701c6008c01886c900ed008e011826b0011008e03480071f3240a401190f502b6400c364810e804701a47cc902902ae58a40dc90df2a76038c9978bc9209a03d40d3802320de1294813402386e20b84b5a843110d24584252847d0ada050200fc3af000d00763648006802f1afc003400f8d6a001a006c6c5000f00640ef807b000a003c066800f003a1bdc03d8339002e001c044807f012e17f408b809310fa3bcc01b82830e0e1e5497692fc800f005c007801d0dee01ec00680071ce22244445888d0c1a449418488ab003e4a042fe80e1022e024c360812d10fa3bcc02480f1089a0a0c38385450f2a041415682a906361f6c08980d1011e0bec1fc86110075001e00e80170cbe003c03d86f7046e1f040068007041a0df42da8023009a17f435581170126047402d808d10fa04549c7803d0ee24a4446380ca80470f9c18092810e5622ac035889f2c05005e007803f0046085c04b808900f60ce400e800d0bfa005c07b805b08e606142b49478802f003c04485fd0032025c00e8017021a02ca011c00f007e0ce400e86f7000e39c4906888b111a03dc18488ab0f4e199412b801f0bfa045c71e8a0d016a0a0c014834b01464cb418d818507c204cc94893bd2d7d007e007800d009a4a04044400f803a01ec37b8237000a01d408d80d7067200fc3f7801f041a483400780f6803f028408d83df0dee008c0fb804d0bfa045c10280b90a62045402c401d801a009c00f8027000a0034003836d00f600bc00e80330086194407f4043801a1c2c03680e1008603fa019c339004e0a1c07b80e90cae235408c88c920f2245c48a803f0662240c4928e71041e1b043a18741060604bc7398fd2805f009c002800d011201fc0198339005e03dc32b87932a6a254444689310ac2183a017c00d0112001401985fd0672025c0178017003100be3558037007e15143ca86510201))) (q (q (ReplayFast.packedGroup 5 0x1c0058001189e30940888055010a02ac5834001800e008c001801b1112003400e806b002e0044000803d0076015411280ab0029000600094ce8017001c026804f001a007400b801f038e00445518a6d159e01549dd92e3147d001e00e8017003e071c0088001001600940148a670e36001c00c4025804a002c00e8017003e071c0088033003e071c02a93e108e61444003812500b9009600580010046000c00d888900d6005c00f81c70022018454e8217015628c2005c0230006006c444801d00d6007c0088025004e01540054027800200f438d80ab299e2be2012c00100d6008c00b801f00220064012803d004e526c448888b101a44943a093ab26a1009600d804d009e005c00f8683004a307c9718153166d0096026804f003a005c00f81c7002204440ee802506024b8c58040258032008c7fe938b00d1002e088846f0ebe002a00dc00d003a004400d81270062007400d8127002e007c0e38025006700e402d8f9e804b00043c98055004900c600b801f038e004401b8a6c80370134027800d002e007c00d8d27184a193c14692e31679006e01e801d002e007c00d80b1183d006e02c801a8023003c01a8010803711cc00d8ffa8023004400e8167038e049c0254011804600c400f800d001e013c0088009219e00cc01a8aed06022fa201ac01f002200c40008dc3207900ce00f8011008e008c0049097009a41d40f5804f219e0b3c0018f8b1112003c022801d053e410c42d921f0492000406c910c8063005c0188019009200fc00680330046003c01a8511275610fa01fc017006200f400e8054806f00dc14e8acf006e015c51f4001803a007c00087170e1e071c006801700ce29b462c8c4f184a044402a8085160e004e02980188003001400980010e1e0034019401380021c5c002821b0e1e00fc0068019176e17f4009403f800200140e3804b003a0fb4387800d178a04d409092930e75004e072809880031e4c19b80010c9e008c022801307da1d2cab7812b246e105430088ab1262150c2b88591007d004e01180010c9e0cdc1b6870f0f2601042e089311116225c1fa83770006004c09591910012042c2bd4041807a000419b800a8027071c0068036801715842af821506ad0006387800b00020cdc009804122e9004e1f6889d0f26000434280ad07da370c970860107da0cdc94a9327030a22ac49885e90a86004a020c8971132223444f88ad0629000638780010017005c006803a80030cdc38787210f260fb4020805f0002002c0529623100e226410e88ad10be45b420940418e1e01b4028804307da0cdc38f87210f261d2c8ba956f0d0a090c09592370c02) (ReplayFast.packedGroup 2 0x1cadb8b0280130154008800924ae46fa004c011042e083400183ed038e0024005800700c64b8a005c0010022077451d400780d602aa001c06b000e00f400080110046003c0e3801f003a000c017802b00aa049c112888901560082003c001001e00b2000c017003e0044011806b003a0034001801b1112)) (q (ReplayFast.packedGroup 1 0x7c61094cf001a000c0008c2107da348c0088d2d14ee219c0098b38800f007c0e38011000600040038acb03ba312a003c0110002015400485fd0136) (ReplayFast.packedGroup 0 0xe8005002e003c00380010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42471 : (runProg 6 (evenMask 217) (s42471,get4 s42471 0) p42471).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h63 h64 h78 h80 h84 h93 h99 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s42471 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3325,(R Z7131 u28 28),(R u1 Z3 1)⟩,⟨(R u65 Z849 65),Z4655,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1585,Z5439,Z1585,Z1585⟩,⟨Z2401,Z6080,Z2401,Z2401⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3545,Z7572,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1017 84),Z4835,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5618,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2611,Z6352,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z427 65),Z3776,Z7772,(R u65 Z427 65)⟩,⟨Z1197,Z5216,Z1197,Z1197⟩,⟨(R u7 Z1993 7),(R Z5754 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6524,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u80 Z591 80),Z4263,(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1373,Z5324,Z1373,Z1373⟩,⟨(R u99 Z2223 99),Z5840,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u121 Z2964 121),(R Z6842 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3372,Z7232,(R u65 Z23 65)⟩,⟨(R u84 Z892 84),Z4715,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u80 Z1640 80),(R Z5468 u106 106),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2440,(R Z6132 u28 28),Z2440,Z2440⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z3593,Z7634,(R u102 (R u78 Z293 78) 102)⟩,⟨Z1077,(R Z4864 u106 106),Z1077,Z1077⟩,⟨(R u99 Z1851 99),Z5636,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u99 Z2658 99),Z6392,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u78 Z477 78),Z3824,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u84 Z1220 84),Z5249,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2053 u38 38),(R Z5772 u106 106),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u63 Z2843 63),Z6572,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R Z4331 u106 106),(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨(R u84 Z1422 84),Z5357,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2249,Z5866,Z2249,Z2249⟩,⟨(R u121 Z3047 121),Z6889,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3420,Z7326,(R u1 Z43 1)⟩,⟨Z917,Z4782,Z917,Z917⟩,⟨(R u65 Z1695 65),Z5488,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u80 Z2490 80),Z6192,(R u80 Z2490 80),(R u80 Z2490 80)⟩⟩,⟨⟨(R u71 Z325 71),Z3654,Z7682,(R u71 Z325 71)⟩,⟨Z1124,Z4883,Z1124,Z1124⟩,⟨(R Z1893 u38 38),(R Z5668 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6432,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨Z519,Z3862,Z519,Z519⟩,⟨(R u57 (R u29 Z1253 29) 57),Z5278,(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨Z2081,Z5796,Z2081,Z2081⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6656,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),Z4456,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u84 Z1440 84),Z5385,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2266,(R Z5990 u28 28),Z2266,Z2266⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6949 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3495,Z7506,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4804,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u102 Z1744 102),Z5589,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2541 121),Z6242,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z364 71),Z3713,(R Z7737 u28 28),(R u71 Z364 71)⟩,⟨(R u71 Z1158 71),Z5195,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z1957 102),Z5687,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2757,Z6480,Z2757,Z2757⟩⟩,⟨⟨(R Z570 u28 28),Z4003,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1328,Z5296,Z1328,Z1328⟩,⟨(R u46 Z2143 46),Z5818,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6715,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u80 Z802 80),(R Z4575 u106 106),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1553,Z5404,Z1553,Z1553⟩,⟨(R u46 Z2299 46),Z6032,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7005,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3331,Z7139,(R u1 Z7 1)⟩,⟨(R u65 Z856 65),Z4667,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5445,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u63 Z2411 63),Z6092,(R u63 Z2411 63),(R u63 Z2411 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3550,(R Z7589 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u29 Z1038 29),Z4841,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z1829,Z5622,Z1829,Z1829⟩,⟨(R (R Z2634 u35 35) u52 52),Z6360,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩⟩,⟨⟨Z436,Z3783,Z7787,Z436⟩,⟨(R Z1204 u20 20),Z5220,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u71 Z2012 71),(R Z5758 u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2826,(R Z6536 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u29 Z618 29),Z4283,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1378,Z5343,Z1378,Z1378⟩,⟨(R u99 Z2232 99),Z5845,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3018,Z6850,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3378,(R Z7252 u28 28),(R u65 Z31 65)⟩,⟨Z899,Z4768,Z899,Z899⟩,⟨(R u80 Z1649 80),Z5474,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2451 u127 127),Z6148,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u7 Z306 7),Z3614,(R Z7646 u28 28),(R u7 Z306 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4869,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1855,Z5641,Z1855,Z1855⟩,⟨(R u116 Z2695 116),Z6404,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R Z490 u106 106),Z3829,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1224,Z5253,Z1224,Z1224⟩,⟨(R u102 Z2057 102),(R Z5777 u106 106),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z2855,Z6586,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z716 7),Z4357,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1426,Z5361,Z1426,Z1426⟩,⟨Z2253,Z5958,Z2253,Z2253⟩,⟨(R u121 Z3060 121),Z6893,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3427,(R Z7354 u28 28),(R u65 Z63 65)⟩,⟨(R Z940 u20 20),(R Z4789 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1703 65),Z5492,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u80 Z2500 80),Z6202,(R u80 Z2500 80),(R u80 Z2500 80)⟩⟩,⟨⟨(R u71 Z332 71),Z3665,(R Z7693 u28 28),(R u71 Z332 71)⟩,⟨Z1128,Z4887,Z1128,Z1128⟩,⟨(R u102 Z1898 102),Z5673,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6440,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨Z535,Z3868,Z535,Z535⟩,⟨(R u121 Z1271 121),Z5282,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2091 57),Z5800,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u116 Z2911 116),Z6672,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),Z4477,(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨(R u29 Z1464 29),Z5390,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨Z2277,Z5998,Z2277,Z2277⟩,⟨(R u126 Z3199 126),Z6965,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨Z163,Z3503,Z7518,Z163⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4808,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1762 u106 106),Z5593,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 Z2548 121),Z6252,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z3722,(R Z7743 u28 28),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u71 Z1167 71),Z5200,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 Z1966 102),Z5691,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2766,(R Z6496 u28 28),Z2766,Z2766⟩⟩,⟨⟨Z575,Z4032,Z575,Z575⟩,⟨Z1339,Z5304,Z1339,Z1339⟩,⟨(R u46 Z2154 46),Z5823,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2952 121),Z6742,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z811,(R Z4583 u106 106),Z811,Z811⟩,⟨Z1558,Z5409,Z1558,Z1558⟩,⟨Z2308,Z6046,Z2308,Z2308⟩,⟨(R u126 Z3304 126),Z7031,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3339,Z7159,(R u1 Z13 1)⟩,⟨Z871,Z4685,Z871,Z871⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),Z5449,(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R u63 Z2418 63),Z6104,(R u63 Z2418 63),(R u63 Z2418 63)⟩⟩,⟨⟨(R Z270 u38 38),Z3568,(R Z7594 u28 28),(R Z270 u38 38)⟩,⟨Z1056,Z4845,Z1056,Z1056⟩,⟨(R (R Z1842 u35 35) u52 52),Z5627,(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨(R u116 (R u99 Z2642 99) 116),Z6368,(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩⟩,⟨⟨Z456,Z3789,Z7850,Z456⟩,⟨(R Z1208 u20 20),Z5239,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u71 Z2019 71),(R Z5763 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2831,(R Z6550 u28 28),Z2831,Z2831⟩⟩,⟨⟨Z638,Z4297,Z638,Z638⟩,⟨Z1386,Z5347,Z1386,Z1386⟩,⟨Z2238,Z5853,Z2238,Z2238⟩,⟨(R u57 Z3022 57),Z6869,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨Z35,Z3385,Z7261,Z35⟩,⟨(R u84 Z904 84),(R Z4774 u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1659,Z5478,Z1659,Z1659⟩,⟨(R u46 Z2455 46),Z6166,(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨(R u7 Z315 7),Z3619,Z7654,(R u7 Z315 7)⟩,⟨Z1105,Z4873,Z1105,Z1105⟩,⟨Z1859,Z5647,Z1859,Z1859⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6412 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨Z499,Z3835,Z499,Z499⟩,⟨Z1228,(R Z5268 u106 106),Z1228,Z1228⟩,⟨(R u102 Z2067 102),(R Z5783 u106 106),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R Z2872 u127 127),Z6600,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4429 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1430,(R Z5376 u106 106),Z1430,Z1430⟩,⟨Z2257,Z5968,Z2257,Z2257⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6898,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3443,Z7364,(R u65 Z67 65)⟩,⟨(R u84 Z945 84),Z4793,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1715,Z5497,Z1715,Z1715⟩,⟨(R u57 Z2512 57),Z6216,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z337 7),Z3689,Z7704,(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),Z4892,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z1903 102),Z5677,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6452,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z543 u67 67),Z3882,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1288,Z5287,Z1288,Z1288⟩,⟨Z2105,Z5805,Z2105,Z2105⟩,⟨(R u116 Z2921 116),Z6688,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u80 Z791 80),(R Z4556 u106 106),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5394,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R Z2289 u106 106),Z6012,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u126 Z3204 126),(R Z6982 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3519,(R Z7527 u28 28),(R u84 Z181 84)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4826,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u99 Z1796 99),(R Z5608 u106 106),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2560,Z6264,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z392 1),Z3732,(R Z7755 u28 28),(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),Z5205,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u102 Z1974 102) u110 110),Z5696,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2771,Z6504,Z2771,Z2771⟩⟩,⟨⟨Z581,Z4191,Z581,Z581⟩,⟨Z1358,Z5310,Z1358,Z1358⟩,⟨Z2202,Z5828,Z2202,Z2202⟩,⟨(R u121 Z2956 121),(R Z6769 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4604,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u29 Z1564 29),Z5415,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2339,Z6056,Z2339,Z2339⟩,⟨Z3317,Z7062,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3353,Z7182,(R u1 Z18 1)⟩,⟨Z883,Z4695,Z883,Z883⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5464 u106 106),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2429,Z6124,Z2429,Z2429⟩⟩,⟨⟨(R u102 Z289 102),Z3575,Z7604,(R u102 Z289 102)⟩,⟨(R Z1073 u93 93),(R Z4860 u106 106),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u116 (R u99 Z1847 99) 116),Z5632,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u116 (R u99 Z2649 99) 116),Z6382,(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩⟩,⟨⟨Z464,Z3806,Z464,Z464⟩,⟨(R u84 Z1213 84),Z5243,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2030,(R Z5768 u106 106),Z2030,Z2030⟩,⟨Z2837,(R Z6558 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),Z4303,(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨Z1391,(R Z5353 u106 106),Z1391,Z1391⟩,⟨Z2245,Z5858,Z2245,Z2245⟩,⟨(R u57 Z3032 57),Z6884,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3412,Z7279,(R u1 Z39 1)⟩,⟨Z908,Z4778,Z908,Z908⟩,⟨(R u1 Z1678 1),Z5483,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2485,Z6180,Z2485,Z2485⟩⟩,⟨⟨(R u71 Z320 71),Z3635,Z7673,(R u71 Z320 71)⟩,⟨Z1114,Z4878,Z1114,Z1114⟩,⟨(R u116 Z1863 116),(R Z5664 u106 106),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2703 116),Z6420,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z514,Z3858,Z514,Z514⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z5272 u106 106),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u102 Z2071 102),Z5791,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z2876 u127 127),Z6618,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4444,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u84 Z1434 84),(R Z5380 u106 106),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2261,Z5982,Z2261,Z2261⟩,⟨(R u116 Z3106 116),Z6926,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3449,Z7385,(R u65 Z71 65)⟩,⟨(R Z969 u67 67),Z4797,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1732,Z5503,Z1732,Z1732⟩,⟨(R u57 Z2521 57),Z6230,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z344 7),Z3699,Z7727,(R u7 Z344 7)⟩,⟨(R u7 Z1145 7),Z4898,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1923,Z5682,Z1923,Z1923⟩,⟨(R Z2745 u61 61),Z6464,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z548,Z3886,Z548,Z548⟩,⟨(R (R Z1312 u28 28) u58 58),Z5292,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2126 121),Z5811,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2941 57),Z6700,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),(R Z4568 u106 106),(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5399,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2293,Z6020,Z2293,Z2293⟩,⟨(R u63 Z3231 63),(R Z6995 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨Z194,Z3527,Z7540,Z194⟩,⟨(R u84 Z1013 84),Z4831,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u99 Z1805 99),(R Z5612 u106 106),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6280,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z418 65),Z3756,(R Z7762 u28 28),(R u65 Z418 65)⟩,⟨Z1184,(R Z5212 u106 106),Z1184,Z1184⟩,⟨(R u7 Z1981 7),Z5702,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2807 126),Z6516,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u80 Z585 80),Z4236,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R Z1365 u28 28),Z5318,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u99 Z2217 99),Z5833,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u121 Z2960 121),Z6812,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4636,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5435,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R Z2346 u110 110),(R Z6064 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3321,Z7112,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3326,(R Z7132 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),Z4656,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1600 u93 93),Z5440,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2402,Z6082,Z2402,Z2402⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3546,(R Z7578 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,Z4836,Z1023,Z1023⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5619,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2613,Z6354,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z428 65),Z3778,Z7775,(R u65 Z428 65)⟩,⟨Z1198,Z5217,Z1198,Z1198⟩,⟨(R u7 Z1997 7),(R Z5755 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2816 126),Z6530,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z596,Z4267,Z596,Z596⟩,⟨Z1375,Z5325,Z1375,Z1375⟩,⟨(R u99 Z2224 99),Z5841,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6843 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3373,Z7242,(R u65 Z28 65)⟩,⟨(R u84 Z894 84),Z4716,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u80 Z1642 80),(R Z5469 u106 106),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2448 u127 127),Z6134,(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R u7 Z302 7),Z3594,Z7637,(R u7 Z302 7)⟩,⟨Z1079,(R Z4865 u106 106),Z1079,Z1079⟩,⟨(R u116 (R u99 Z1852 99) 116),Z5638,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R u99 Z2659 99),Z6398,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u78 Z478 78),Z3826,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u84 Z1221 84),Z5250,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2054 u38 38),(R Z5774 u106 106),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2848,Z6578,Z2848,Z2848⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),(R Z4332 u106 106),(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨Z1423,Z5358,Z1423,Z1423⟩,⟨Z2250,Z5869,Z2250,Z2250⟩,⟨(R u121 Z3048 121),Z6890,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3422,Z7337,(R u1 Z44 1)⟩,⟨Z932,Z4784,Z932,Z932⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5489,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2497,(R Z6194 u28 28),Z2497,Z2497⟩⟩,⟨⟨(R u71 Z326 71),Z3656,(R Z7688 u28 28),(R u71 Z326 71)⟩,⟨Z1125,Z4884,Z1125,Z1125⟩,⟨(R Z1894 u38 38),(R Z5669 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u116 Z2709 116),Z6434,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨Z523,Z3863,Z523,Z523⟩,⟨(R u57 (R u29 Z1254 29) 57),Z5279,(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨Z2083,Z5797,Z2083,Z2083⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6658,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z748 71),Z4461,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1443,Z5386,Z1443,Z1443⟩,⟨Z2273,(R Z5992 u28 28),Z2273,Z2273⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6953,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩⟩,⟨⟨⟨Z141,Z3498,Z7508,Z141⟩,⟨(R u84 Z1001 84),Z4805,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u102 Z1750 102),Z5590,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u121 Z2542 121),Z6244,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z3715,(R Z7738 u28 28),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1161 71),Z5196,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u102 Z1960 102),Z5688,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2758,Z6484,Z2758,Z2758⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4020,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1336,Z5300,Z1336,Z1336⟩,⟨(R u46 Z2147 46),Z5819,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2949 121),Z6725,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u80 Z803 80),(R Z4579 u106 106),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u29 Z1554 29),Z5405,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u46 Z2300 46),Z6034,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u126 Z3301 126),Z7022,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3333,Z7141,(R u1 Z10 1)⟩,⟨Z859,Z4675,Z859,Z859⟩,⟨(R Z1604 u127 127),Z5446,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u63 Z2413 63),Z6098,(R u63 Z2413 63),(R u63 Z2413 63)⟩⟩,⟨⟨Z247,Z3563,(R Z7591 u28 28),Z247⟩,⟨Z1046,Z4842,Z1046,Z1046⟩,⟨Z1831,Z5623,Z1831,Z1831⟩,⟨(R Z2635 u52 52),(R Z6362 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z440,Z3784,Z7791,Z440⟩,⟨(R Z1205 u20 20),Z5235,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2013 71),(R Z5759 u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 Z2827 63),(R Z6538 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R Z621 u14 14),Z4287,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1379,Z5344,Z1379,Z1379⟩,⟨(R u99 Z2233 99),Z5847,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6852,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3380,(R Z7253 u28 28),(R u65 Z32 65)⟩,⟨(R u84 Z901 84),Z4769,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u80 Z1651 80),Z5475,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2452 u127 127),Z6150,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u7 Z308 7),Z3615,(R Z7647 u28 28),(R u7 Z308 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4870,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u116 Z1856 116),Z5643,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6406,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨Z493,Z3830,Z493,Z493⟩,⟨(R u84 Z1225 84),Z5254,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u102 Z2058 102),(R Z5779 u106 106),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2858,Z6588,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z719 7),Z4359,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1427,(R Z5373 u106 106),Z1427,Z1427⟩,⟨Z2254,Z5960,Z2254,Z2254⟩,⟨(R Z3069 u127 127),Z6895,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3428,(R Z7356 u28 28),(R u65 Z64 65)⟩,⟨(R Z941 u20 20),Z4790,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u65 Z1704 65),Z5494,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2501 u110 110),Z6210,(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3666,(R Z7696 u28 28),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1129,Z4889,Z1129,Z1129⟩,⟨(R u102 Z1899 102),Z5674,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u116 Z2713 116),Z6446,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨Z538,Z3875,Z538,Z538⟩,⟨(R u121 Z1276 121),Z5283,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),Z5802,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2912,Z6674,Z2912,Z2912⟩⟩,⟨⟨(R u80 (R u78 Z787 78) 80),Z4479,(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z5391,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨Z2278,Z6006,Z2278,Z2278⟩,⟨(R u126 Z3200 126),(R Z6972 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3505,(R Z7522 u28 28),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4809,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u99 Z1792 99),Z5594,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R u121 Z2550 121),(R Z6254 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z370 71),Z3725,(R Z7744 u28 28),(R u71 Z370 71)⟩,⟨(R u71 Z1169 71),Z5201,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u102 Z1969 102),Z5693,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2767,Z6498,Z2767,Z2767⟩⟩,⟨⟨(R u80 Z577 80),Z4036,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1340,Z5305,Z1340,Z1340⟩,⟨(R Z2160 u58 58),Z5824,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z2953 121),(R Z6754 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4584 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1559,Z5410,Z1559,Z1559⟩,⟨Z2310,Z6048,Z2310,Z2310⟩,⟨(R u126 Z3305 126),(R Z7043 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3341,Z7160,(R u1 Z15 1)⟩,⟨Z873,Z4687,Z873,Z873⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5450,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u63 Z2420 63),Z6114,(R u63 Z2420 63),(R u63 Z2420 63)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3570,(R Z7596 u28 28),(R (R Z272 u14 14) u38 38)⟩,⟨Z1062,Z4846,Z1062,Z1062⟩,⟨(R (R Z1843 u35 35) u52 52),Z5628,(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R u116 (R u99 Z2645 99) 116),Z6370,(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩⟩,⟨⟨Z460,Z3801,Z460,Z460⟩,⟨(R u84 Z1209 84),Z5240,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5764 u106 106),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u63 Z2833 63),(R Z6552 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R Z651 u93 93),Z4299,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1388,Z5348,Z1388,Z1388⟩,⟨Z2242,Z5854,Z2242,Z2242⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6870,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3386,Z7262,(R u1 Z36 1)⟩,⟨(R u84 Z905 84),Z4775,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u1 Z1666 1),Z5479,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u46 Z2456 46),Z6168,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R u7 Z316 7),Z3620,Z7656,(R u7 Z316 7)⟩,⟨Z1106,Z4874,Z1106,Z1106⟩,⟨(R u116 Z1860 116),Z5648,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2700 116),Z6414,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z500,Z3837,Z500,Z500⟩,⟨Z1232,(R Z5269 u106 106),Z1232,Z1232⟩,⟨(R u102 Z2068 102),(R Z5784 u106 106),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R Z2873 u127 127),Z6608,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4431 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u84 Z1431 84),(R Z5377 u106 106),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2258,Z5974,Z2258,Z2258⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6900,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3445,Z7367,(R u65 Z68 65)⟩,⟨(R u84 Z948 84),Z4794,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1720,Z5499,Z1720,Z1720⟩,⟨(R u57 Z2515 57),Z6218,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z338 7),Z3690,Z7718,(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),Z4894,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z1905 102),Z5678,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6454 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z544 u67 67),Z3883,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1296,Z5288,Z1296,Z1296⟩,⟨(R u121 Z2121 121),Z5807,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u116 Z2923 116),Z6690,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u80 Z794 80),(R Z4560 u106 106),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R (R u29 Z1473 29) u61 61),Z5395,(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨(R Z2290 u106 106),Z6014,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u126 Z3206 126),Z6986,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3521,Z7533,(R u84 Z184 84)⟩,⟨(R u84 Z1010 84),(R Z4828 u106 106),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u99 Z1799 99),(R Z5609 u106 106),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2570,Z6270,Z2570,Z2570⟩⟩,⟨⟨(R u1 Z396 1),Z3752,(R Z7756 u28 28),(R u1 Z396 1)⟩,⟨(R u71 Z1175 71),Z5206,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5698,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u126 Z2800 126),Z6510,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z582,(R Z4215 u106 106),Z582,Z582⟩,⟨Z1361,Z5314,Z1361,Z1361⟩,⟨(R Z2210 u35 35),Z5829,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u121 Z2957 121),Z6773,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z825 1),Z4624,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u29 Z1565 29),Z5431,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2342 u110 110),Z6058,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3318,Z7089,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3355,Z7185,(R u65 Z20 65)⟩,⟨(R Z885 u20 20),Z4699,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u80 Z1635 80),(R Z5465 u106 106),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2432,Z6126,Z2432,Z2432⟩⟩,⟨⟨(R u78 Z290 78),Z3579,Z7618,(R u78 Z290 78)⟩,⟨(R Z1074 u93 93),(R Z4861 u106 106),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u99 Z1848 99),Z5633,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u99 Z2651 99),Z6384,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u78 Z467 78),Z3809,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u84 Z1215 84),Z5244,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2036,(R Z5769 u106 106),Z2036,Z2036⟩,⟨Z2838,(R Z6560 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u78 Z683 78),Z4307,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1392,Z5354,Z1392,Z1392⟩,⟨Z2246,Z5860,Z2246,Z2246⟩,⟨(R u57 Z3033 57),Z6885,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3413,Z7280,(R u1 Z40 1)⟩,⟨Z909,Z4779,Z909,Z909⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5484,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u80 Z2487 80),Z6184,(R u80 Z2487 80),(R u80 Z2487 80)⟩⟩,⟨⟨(R u71 Z321 71),Z3637,Z7674,(R u71 Z321 71)⟩,⟨Z1116,Z4879,Z1116,Z1116⟩,⟨(R u116 Z1864 116),(R Z5665 u106 106),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2704 116),Z6426,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨Z515,Z3859,Z515,Z515⟩,⟨(R u57 Z1244 57),(R Z5273 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u102 Z2072 102),Z5792,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z2877 u127 127),Z6620,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4451,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u84 Z1435 84),Z5382,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2262,Z5984,Z2262,Z2262⟩,⟨(R u116 Z3114 116),Z6927,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩⟩,⟨⟨⟨Z87,Z3488,(R Z7491 u28 28),Z87⟩,⟨(R u84 Z997 84),Z4800,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1734 u38 38),Z5504,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2524 57),Z6232,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z361 71),Z3703,Z7729,(R u71 Z361 71)⟩,⟨(R u7 Z1146 7),Z4899,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u102 Z1951 102),Z5683,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2746,Z6472,Z2746,Z2746⟩⟩,⟨⟨Z550,Z3983,Z550,Z550⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5293,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2128 121),Z5812,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2945 57),Z6706,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u80 (R u78 Z798 78) 80),(R Z4569 u106 106),(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨(R u126 Z1544 126),Z5400,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2294 u106 106),Z6026,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6996 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3528,Z7552,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4832,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u99 Z1808 99),(R Z5613 u106 106),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6284,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z421 65),Z3757,(R Z7763 u28 28),(R u65 Z421 65)⟩,⟨Z1186,Z5213,Z1186,Z1186⟩,⟨(R u7 Z1986 7),Z5703,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2809 126),Z6518,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z587,Z4240,Z587,Z587⟩,⟨Z1369,Z5320,Z1369,Z1369⟩,⟨Z2219,Z5835,Z2219,Z2219⟩,⟨(R u121 Z2961 121),Z6823,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4643,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u63 Z1571 63),Z5436,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6066,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3322,Z7122,Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3327,(R Z7133 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),Z4664,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5441,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u63 Z2404 63),Z6084,(R u63 Z2404 63),(R u63 Z2404 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3547,Z7582,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u29 Z1025 29),(R Z4839 u106 106),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5620,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2626,Z6356,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z430 65),Z3780,Z7783,(R u65 Z430 65)⟩,⟨Z1202,Z5218,Z1202,Z1202⟩,⟨(R u71 Z2007 71),(R Z5756 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6532,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z599,(R Z4275 u106 106),Z599,Z599⟩,⟨Z1376,Z5340,Z1376,Z1376⟩,⟨(R u99 Z2226 99),Z5843,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6844 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3375,(R Z7248 u28 28),(R u65 Z29 65)⟩,⟨Z895,Z4723,Z895,Z895⟩,⟨(R u80 Z1644 80),(R Z5470 u106 106),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2449,Z6136,Z2449,Z2449⟩⟩,⟨⟨(R u7 Z303 7),Z3596,Z7639,(R u7 Z303 7)⟩,⟨Z1082,(R Z4866 u106 106),Z1082,Z1082⟩,⟨(R u99 Z1853 99),Z5639,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u116 Z2693 116),Z6400,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z480,Z3827,Z480,Z480⟩,⟨Z1222,Z5251,Z1222,Z1222⟩,⟨Z2055,(R Z5775 u106 106),Z2055,Z2055⟩,⟨Z2852,Z6580,Z2852,Z2852⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4344,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1424,Z5359,Z1424,Z1424⟩,⟨Z2251,Z5954,Z2251,Z2251⟩,⟨(R u121 Z3058 121),(R Z6891 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3424,Z7347,(R u1 Z45 1)⟩,⟨Z935,Z4786,Z935,Z935⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5490,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u80 Z2498 80),(R Z6196 u28 28),(R u80 Z2498 80),(R u80 Z2498 80)⟩⟩,⟨⟨(R u71 Z330 71),Z3661,(R Z7691 u28 28),(R u71 Z330 71)⟩,⟨Z1126,Z4885,Z1126,Z1126⟩,⟨(R Z1895 u38 38),(R Z5670 u106 106),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6436,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z526,Z3864,Z526,Z526⟩,⟨(R u121 Z1265 121),Z5280,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2086 57),Z5798,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6660,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z749 71),Z4463,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u29 Z1458 29),Z5387,(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨Z2274,Z5994,Z2274,Z2274⟩,⟨(R u126 Z3195 126),Z6955,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨Z159,Z3500,(R Z7512 u28 28),Z159⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4806,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u102 Z1751 102),Z5591,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u121 Z2544 121),Z6248,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z367 71),Z3716,(R Z7740 u28 28),(R u71 Z367 71)⟩,⟨(R u71 Z1163 71),(R Z5198 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u102 Z1962 102),Z5689,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2761,Z6492,Z2761,Z2761⟩⟩,⟨⟨(R u80 Z573 80),Z4027,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1337,Z5301,Z1337,Z1337⟩,⟨(R u46 Z2149 46),Z5820,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2950 121),(R Z6738 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u80 Z804 80),(R Z4580 u106 106),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u29 Z1556 29),Z5406,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u46 Z2302 46),Z6036,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u126 Z3302 126),Z7023,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3335,Z7146,(R u1 Z11 1)⟩,⟨Z864,Z4683,Z864,Z864⟩,⟨(R (R Z1605 u93 93) u127 127),Z5447,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u63 Z2415 63),Z6100,(R u63 Z2415 63),(R u63 Z2415 63)⟩⟩,⟨⟨(R Z268 u14 14),Z3564,(R Z7592 u28 28),(R Z268 u14 14)⟩,⟨Z1050,Z4843,Z1050,Z1050⟩,⟨Z1833,Z5625,Z1833,Z1833⟩,⟨(R (R Z2637 u35 35) u52 52),(R Z6364 u28 28),(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩⟩,⟨⟨Z443,Z3786,Z7793,Z443⟩,⟨Z1206,(R Z5237 u106 106),Z1206,Z1206⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5761 u106 106),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z2828,(R Z6546 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u78 Z629 78),Z4291,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1381,Z5345,Z1381,Z1381⟩,⟨Z2234,Z5848,Z2234,Z2234⟩,⟨(R u57 Z3020 57),Z6855,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3382,(R Z7254 u28 28),(R u65 Z33 65)⟩,⟨(R u84 Z902 84),Z4771,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u80 Z1652 80),Z5476,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R Z2453 u127 127),Z6152,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u7 Z311 7),Z3616,(R Z7648 u28 28),(R u7 Z311 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4871,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1857,Z5644,Z1857,Z1857⟩,⟨(R u116 Z2697 116),Z6408,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z496,Z3832,Z496,Z496⟩,⟨(R u84 Z1226 84),Z5255,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u102 Z2059 102),(R Z5780 u106 106),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2863,Z6592,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z720 7),Z4364,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u84 Z1428 84),(R Z5374 u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2255,Z5962,Z2255,Z2255⟩,⟨Z3071,Z6896,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3437,(R Z7357 u28 28),(R u65 Z65 65)⟩,⟨(R Z942 u20 20),Z4791,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1712,Z5495,Z1712,Z1712⟩,⟨Z2507,Z6212,Z2507,Z2507⟩⟩,⟨⟨Z334,Z3668,Z7699,Z334⟩,⟨(R u7 Z1132 7),Z4890,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z1900 102),Z5675,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2719,Z6448,Z2719,Z2719⟩⟩,⟨⟨(R Z540 u67 67),Z3880,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u121 Z1277 121),Z5285,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2097 57),Z5803,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2914,Z6680,Z2914,Z2914⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),Z4492,(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z5392,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨Z2285,Z6008,Z2285,Z2285⟩,⟨(R u126 Z3201 126),Z6976,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3506,(R Z7525 u28 28),(R Z165 u20 20)⟩,⟨(R u84 Z1007 84),Z4810,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u99 Z1793 99),Z5595,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u121 Z2551 121),(R Z6256 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z387,Z3726,(R Z7745 u28 28),Z387⟩,⟨(R u71 Z1171 71),Z5203,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5694,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2769,Z6500,Z2769,Z2769⟩⟩,⟨⟨(R u80 Z578 80),Z4039,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1341,Z5307,Z1341,Z1341⟩,⟨Z2189,Z5825,Z2189,Z2189⟩,⟨(R u121 Z2954 121),Z6755,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4596,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u63 Z1560 63),Z5412,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2334,Z6050,Z2334,Z2334⟩,⟨(R u126 Z3306 126),Z7044,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3351,Z7162,(R u1 Z16 1)⟩,⟨Z881,Z4688,Z881,Z881⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5451,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2423,Z6118,Z2423,Z2423⟩⟩,⟨⟨(R u78 Z287 78),Z3572,Z7599,(R u78 Z287 78)⟩,⟨(R Z1070 u93 93),Z4847,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u99 Z1845 99),Z5629,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u116 Z2646 116),Z6378,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R Z461 u14 14),Z3803,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1210,Z5241,Z1210,Z1210⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5765 u106 106),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u63 Z2834 63),(R Z6554 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z4300,(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1389,Z5349,Z1389,Z1389⟩,⟨Z2243,Z5855,Z2243,Z2243⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6871,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3388,Z7266,(R u1 Z37 1)⟩,⟨(R u84 Z906 84),Z4776,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u1 Z1668 1),Z5481,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2459,Z6172,Z2459,Z2459⟩⟩,⟨⟨(R u7 Z317 7),Z3632,Z7659,(R u7 Z317 7)⟩,⟨Z1108,Z4876,Z1108,Z1108⟩,⟨(R u116 Z1861 116),Z5650,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6416,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z503,Z3841,Z503,Z503⟩,⟨Z1235,(R Z5270 u106 106),Z1235,Z1235⟩,⟨(R u102 Z2069 102),(R Z5786 u106 106),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z2874,Z6610,Z2874,Z2874⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4432 u106 106),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1432,(R Z5378 u106 106),Z1432,Z1432⟩,⟨Z2259,Z5978,Z2259,Z2259⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6911,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3446,Z7383,(R u65 Z69 65)⟩,⟨(R u84 Z950 84),Z4795,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1726,Z5500,Z1726,Z1726⟩,⟨(R u57 Z2516 57),Z6220,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z340 7),Z3691,Z7720,(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),Z4895,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1911,Z5680,Z1911,Z1911⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6456 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z545 u67 67),Z3884,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5289,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2123 121),Z5808,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2928,Z6692,Z2928,Z2928⟩⟩,⟨⟨(R u80 (R u78 Z795 78) 80),(R Z4564 u106 106),(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨(R u126 Z1539 126),Z5397,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2291 u106 106),Z6016,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u126 Z3208 126),Z6988,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3522,Z7535,(R u84 Z187 84)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4829,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u99 Z1802 99),(R Z5610 u106 106),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6272,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z398 1),Z3754,(R Z7759 u28 28),(R u1 Z398 1)⟩,⟨Z1177,Z5209,Z1177,Z1177⟩,⟨(R (R u102 Z1976 102) u110 110),Z5699,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u126 Z2803 126),Z6512,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u80 Z583 80),Z4221,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R Z1363 u28 28),Z5315,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2213 u35 35),Z5830,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u121 Z2958 121),Z6800,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z827 1),Z4631,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5433 u106 106),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R Z2344 u110 110),Z6060,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3319,(R Z7097 u28 28),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3357,(R Z7217 u28 28),(R u65 Z21 65)⟩,⟨(R Z887 u20 20),Z4703,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1637,(R Z5466 u106 106),Z1637,Z1637⟩,⟨Z2434,Z6128,Z2434,Z2434⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z3589,Z7619,(R u102 (R u78 Z291 78) 102)⟩,⟨(R Z1075 u93 93),(R Z4862 u106 106),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u99 Z1849 99),Z5634,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u99 Z2655 99),Z6386,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨Z469,Z3821,Z469,Z469⟩,⟨Z1217,Z5245,Z1217,Z1217⟩,⟨Z2047,(R Z5770 u106 106),Z2047,Z2047⟩,⟨(R u63 Z2839 63),(R Z6566 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u78 Z686 78),Z4308,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1393,Z5355,Z1393,Z1393⟩,⟨Z2247,Z5863,Z2247,Z2247⟩,⟨(R u57 Z3034 57),Z6887,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3415,Z7314,(R u1 Z41 1)⟩,⟨Z910,Z4780,Z910,Z910⟩,⟨(R u65 Z1692 65),Z5485,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2488,Z6188,Z2488,Z2488⟩⟩,⟨⟨(R u71 Z322 71),Z3641,Z7675,(R u71 Z322 71)⟩,⟨Z1121,Z4880,Z1121,Z1121⟩,⟨Z1871,(R Z5666 u106 106),Z1871,Z1871⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6428,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z517,Z3860,Z517,Z517⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5274 u106 106),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2073,Z5793,Z2073,Z2073⟩,⟨Z2878,Z6626,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z742 71),Z4453,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u84 Z1437 84),Z5383,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2263,Z5986,Z2263,Z2263⟩,⟨(R u116 Z3117 116),Z6928,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3489,Z7495,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z998 84),Z4801,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1737 u38 38),Z5506,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2535 121),Z6238,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3708,(R Z7735 u28 28),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u7 Z1148 7),Z4901,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u102 Z1953 102),Z5684,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2749,Z6476,Z2749,Z2749⟩⟩,⟨⟨Z555,Z3999,Z555,Z555⟩,⟨Z1317,Z5294,Z1317,Z1317⟩,⟨(R u46 Z2137 46),Z5814,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u57 Z2946 57),Z6708,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R Z4571 u106 106),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5401,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2295,Z6028,Z2295,Z2295⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6997 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3531,Z7553,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4833,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5614 u106 106),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u116 Z2589 116),Z6292,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u65 Z422 65),Z3763,(R Z7765 u28 28),(R u65 Z422 65)⟩,⟨Z1191,Z5214,Z1191,Z1191⟩,⟨(R u7 Z1987 7),Z5705,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6520,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u80 Z589 80),Z4247,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1370,Z5321,Z1370,Z1370⟩,⟨(R u99 Z2220 99),Z5838,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u121 Z2962 121),Z6833,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4644,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u63 Z1572 63),Z5437,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6068,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3323,Z7124,Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3328,(R Z7136 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),Z4665,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5444 u106 106),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u63 Z2407 63),Z6086,(R u63 Z2407 63),(R u63 Z2407 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3548,(R Z7588 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u29 Z1032 29),Z4840,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1818,Z5621,Z1818,Z1818⟩,⟨Z2631,Z6358,Z2631,Z2631⟩⟩,⟨⟨(R u65 Z431 65),Z3782,Z7784,(R u65 Z431 65)⟩,⟨(R Z1203 u20 20),Z5219,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5757 u106 106),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨Z2825,(R Z6534 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u29 Z615 29),Z4279,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1377,(R Z5342 u106 106),Z1377,Z1377⟩,⟨(R u99 Z2230 99),Z5844,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6845 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3376,(R Z7251 u28 28),(R u65 Z30 65)⟩,⟨Z897,Z4724,Z897,Z897⟩,⟨(R u80 Z1646 80),(R Z5471 u106 106),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2450 u127 127),Z6146,(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u7 Z304 7),Z3613,(R Z7643 u28 28),(R u7 Z304 7)⟩,⟨Z1088,Z4868,Z1088,Z1088⟩,⟨(R u116 (R u99 Z1854 99) 116),Z5640,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R u116 Z2694 116),Z6402,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u78 Z483 78),Z3828,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1223,Z5252,Z1223,Z1223⟩,⟨(R Z2056 u38 38),(R Z5776 u106 106),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2854,Z6584,Z2854,Z2854⟩⟩,⟨⟨Z705,Z4355,Z705,Z705⟩,⟨(R u84 Z1425 84),Z5360,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2252,Z5956,Z2252,Z2252⟩,⟨(R u121 Z3059 121),Z6892,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3425,(R Z7353 u28 28),(R u65 Z62 65)⟩,⟨(R Z938 u20 20),Z4787,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5491,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u80 Z2499 80),Z6200,(R u80 Z2499 80),(R u80 Z2499 80)⟩⟩,⟨⟨(R u71 Z331 71),Z3663,(R Z7692 u28 28),(R u71 Z331 71)⟩,⟨Z1127,Z4886,Z1127,Z1127⟩,⟨Z1897,Z5672,Z1897,Z1897⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6438,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨Z529,Z3866,Z529,Z529⟩,⟨(R u121 Z1270 121),Z5281,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2089 57),Z5799,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u116 Z2910 116),Z6664,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z751 71),Z4464,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u29 Z1461 29),Z5388,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2275,Z5996,Z2275,Z2275⟩,⟨(R u126 Z3197 126),(R Z6961 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3501,Z7516,(R Z162 u20 20)⟩,⟨(R u84 Z1004 84),Z4807,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1757 102),Z5592,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u121 Z2547 121),Z6250,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z3719,(R Z7742 u28 28),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u71 Z1165 71),Z5199,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u102 Z1963 102),Z5690,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2764,(R Z6494 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z574,Z4028,Z574,Z574⟩,⟨Z1338,Z5303,Z1338,Z1338⟩,⟨Z2151,Z5821,Z2151,Z2151⟩,⟨(R u121 Z2951 121),Z6739,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u80 Z809 80),(R Z4581 u106 106),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5408,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u46 Z2304 46),Z6040,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u126 Z3303 126),Z7024,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3337,Z7158,(R u1 Z12 1)⟩,⟨Z869,Z4684,Z869,Z869⟩,⟨Z1606,Z5448,Z1606,Z1606⟩,⟨(R u63 Z2417 63),Z6102,(R u63 Z2417 63),(R u63 Z2417 63)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3566,(R Z7593 u28 28),(R (R Z269 u14 14) u38 38)⟩,⟨Z1053,Z4844,Z1053,Z1053⟩,⟨Z1836,Z5626,Z1836,Z1836⟩,⟨(R (R Z2638 u35 35) u52 52),Z6366,(R (R Z2638 u35 35) u52 52),(R (R Z2638 u35 35) u52 52)⟩⟩,⟨⟨Z454,Z3787,Z7837,Z454⟩,⟨(R Z1207 u20 20),Z5238,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2018 71),(R Z5762 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 Z2830 63),(R Z6548 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u78 Z632 78),Z4295,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1384,Z5346,Z1384,Z1384⟩,⟨(R u99 Z2235 99),Z5850,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u57 Z3021 57),Z6857,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3384,Z7259,(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z903 84),Z4772,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1654,Z5477,Z1654,Z1654⟩,⟨Z2454,Z6160,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z314 7),Z3617,(R Z7651 u28 28),(R u7 Z314 7)⟩,⟨Z1103,Z4872,Z1103,Z1103⟩,⟨(R u116 Z1858 116),Z5645,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2698 116),(R Z6410 u28 28),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z497,Z3833,Z497,Z497⟩,⟨(R u84 Z1227 84),Z5256,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2061,(R Z5781 u106 106),Z2061,Z2061⟩,⟨Z2864,Z6598,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z722 7),Z4421,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u84 Z1429 84),(R Z5375 u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2256,Z5964,Z2256,Z2256⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6897,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3441,(R Z7358 u28 28),(R u65 Z66 65)⟩,⟨Z943,Z4792,Z943,Z943⟩,⟨Z1714,Z5496,Z1714,Z1714⟩,⟨(R u57 Z2509 57),Z6214,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z335 7),Z3670,Z7701,(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),Z4891,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z1902 102),Z5676,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2735,Z6450,Z2735,Z2735⟩⟩,⟨⟨(R Z541 u67 67),Z3881,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R Z1282 u93 93),Z5286,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u57 Z2099 57),Z5804,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u116 Z2916 116),Z6686,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u80 Z790 80),Z4500,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5393,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2287,Z6010,Z2287,Z2287⟩,⟨(R u126 Z3203 126),Z6978,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3517,(R Z7526 u28 28),(R Z166 u20 20)⟩,⟨(R u84 Z1008 84),Z4811,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u99 Z1794 99),Z5596,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2556,Z6260,Z2556,Z2556⟩⟩,⟨⟨(R u1 Z389 1),Z3729,(R Z7754 u28 28),(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),Z5204,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5695,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2770,Z6502,Z2770,Z2770⟩⟩,⟨⟨(R u80 Z579 80),Z4040,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1355,Z5308,Z1355,Z1355⟩,⟨Z2196,Z5826,Z2196,Z2196⟩,⟨(R u121 Z2955 121),Z6758,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z819 1),Z4600,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u63 Z1563 63),Z5413,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2336,Z6052,Z2336,Z2336⟩,⟨(R Z3315 u127 127),Z7047,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3352,Z7179,(R u1 Z17 1)⟩,⟨Z882,Z4693,Z882,Z882⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5452,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2428,Z6120,Z2428,Z2428⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z3574,Z7601,(R u102 (R u78 Z288 78) 102)⟩,⟨Z1072,(R Z4859 u106 106),Z1072,Z1072⟩,⟨(R u99 Z1846 99),Z5630,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u116 (R u99 Z2647 99) 116),Z6380,(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩⟩,⟨⟨(R Z462 u14 14),Z3805,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1212,Z5242,Z1212,Z1212⟩,⟨(R u71 Z2023 71),(R Z5766 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 Z2836 63),(R Z6556 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z4301,(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1390,Z5350,Z1390,Z1390⟩,⟨Z2244,Z5857,Z2244,Z2244⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6873,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3390,Z7278,(R u1 Z38 1)⟩,⟨Z907,Z4777,Z907,Z907⟩,⟨(R u1 Z1677 1),Z5482,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u46 Z2465 46),Z6178,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u71 Z318 71),Z3633,Z7661,(R u71 Z318 71)⟩,⟨Z1110,Z4877,Z1110,Z1110⟩,⟨Z1862,(R Z5663 u106 106),Z1862,Z1862⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6418,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨Z505,Z3854,Z505,Z505⟩,⟨(R u57 Z1239 57),(R Z5271 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u102 Z2070 102),Z5790,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R Z2875 u127 127),Z6614,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4437,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1433,(R Z5379 u106 106),Z1433,Z1433⟩,⟨Z2260,Z5980,Z2260,Z2260⟩,⟨(R u116 Z3105 116),Z6920,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3447,Z7384,(R u65 Z70 65)⟩,⟨(R u84 Z952 84),Z4796,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1728,Z5501,Z1728,Z1728⟩,⟨(R u57 Z2518 57),Z6224,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z341 7),Z3696,Z7722,(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),Z4896,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1914,Z5681,Z1914,Z1914⟩,⟨(R (R Z2744 u54 54) u61 61),Z6460,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z546,Z3885,Z546,Z546⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5290,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2125 121),Z5809,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2939 57),Z6698,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u80 (R u78 Z796 78) 80),(R Z4567 u106 106),(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨(R u126 Z1541 126),Z5398,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2292 u106 106),Z6018,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6992 u28 28),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3524,Z7538,(R Z189 u67 67)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4830,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u99 Z1803 99),(R Z5611 u106 106),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6276,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z415 65),Z3755,(R Z7760 u28 28),(R u65 Z415 65)⟩,⟨Z1182,Z5210,Z1182,Z1182⟩,⟨Z1977,Z5700,Z1977,Z1977⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6514,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u80 Z584 80),Z4235,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R Z1364 u28 28),(R Z5317 u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2214 u35 35),Z5832,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u121 Z2959 121),(R Z6808 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z828 1),Z4633,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5434,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R Z2345 u110 110),(R Z6062 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3320,Z7101,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3359,Z7221,(R u65 Z22 65)⟩,⟨(R u84 Z891 84),Z4709,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u80 Z1638 80),(R Z5467 u106 106),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2438,(R Z6130 u28 28),Z2438,Z2438⟩⟩,⟨⟨(R u102 Z292 102),Z3591,(R Z7633 u28 28),(R u102 Z292 102)⟩,⟨Z1076,(R Z4863 u106 106),Z1076,Z1076⟩,⟨(R u116 (R u99 Z1850 99) 116),Z5635,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R u99 Z2656 99),Z6390,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u78 Z472 78),Z3823,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u84 Z1219 84),(R Z5248 u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2052 u38 38),(R Z5771 u106 106),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u63 Z2842 63),(R Z6568 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R Z4329 u106 106),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1421,Z5356,Z1421,Z1421⟩,⟨Z2248,Z5864,Z2248,Z2248⟩,⟨(R u121 Z3046 121),Z6888,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3417,(R Z7322 u28 28),(R u1 Z42 1)⟩,⟨Z915,Z4781,Z915,Z915⟩,⟨(R u65 Z1694 65),Z5486,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u80 Z2489 80),Z6190,(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨(R u71 Z324 71),Z3653,Z7677,(R u71 Z324 71)⟩,⟨Z1123,Z4881,Z1123,Z1123⟩,⟨Z1885,(R Z5667 u106 106),Z1885,Z1885⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6430,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z518,Z3861,Z518,Z518⟩,⟨(R u57 Z1250 57),(R Z5275 u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2074,Z5794,Z2074,Z2074⟩,⟨Z2888,Z6628,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z745 71),Z4455,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u84 Z1438 84),Z5384,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2264,Z5988,Z2264,Z2264⟩,⟨Z3120,Z6931,Z3120,Z3120⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3491,(R Z7502 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z999 84),(R Z4803 u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 Z1739 102),(R Z5588 u106 106),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u121 Z2538 121),Z6240,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z363 71),Z3712,(R Z7736 u28 28),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),Z5193,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u102 Z1954 102),Z5685,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2755,Z6478,Z2755,Z2755⟩⟩,⟨⟨Z561,Z4001,Z561,Z561⟩,⟨Z1322,Z5295,Z1322,Z1322⟩,⟨(R u46 Z2141 46),Z5817,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u57 Z2947 57),Z6713,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R Z4572 u106 106),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5403,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u46 Z2297 46),Z6030,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7003,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3534,(R Z7568 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z4834,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5615 u106 106),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u116 Z2602 116),Z6350,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u65 Z424 65),Z3775,Z7770,(R u65 Z424 65)⟩,⟨Z1196,Z5215,Z1196,Z1196⟩,⟨(R u7 Z1992 7),(R Z5753 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2813 126),Z6522,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u80 Z590 80),Z4248,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1372,Z5323,Z1372,Z1372⟩,⟨Z2222,Z5839,Z2222,Z2222⟩,⟨(R u121 Z2963 121),(R Z6839 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z847 65),Z4652,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1584,Z5438,Z1584,Z1584⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6070,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3324,(R Z7128 u28 28),Z3324,Z3324⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42471 ok42471)
