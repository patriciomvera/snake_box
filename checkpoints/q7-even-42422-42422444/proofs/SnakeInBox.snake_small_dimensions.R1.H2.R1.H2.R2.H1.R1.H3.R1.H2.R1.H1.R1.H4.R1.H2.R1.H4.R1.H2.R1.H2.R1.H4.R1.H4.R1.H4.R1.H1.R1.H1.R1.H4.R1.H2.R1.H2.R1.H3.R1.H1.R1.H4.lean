import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s15641 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 118760006991880) (lf 286739) (lf 286739)) (lf 16040714443) (lf 3424537) (lf 1144042958682570858)) (node (node (lf 1269787) (lf 14497021988) (lf 1269787) (lf 1269787)) (lf 1117015867454554264) (lf 3441009) (lf 1144042959756312682)) (node (lf 128655344124075) (lf 13208400242012121219142) (lf 128650377510923) (lf 1117015864970772576)) (node (lf 140200551866551) (lf 8523817079) (lf 123156846313568) (lf 9150611993433217990732))) (node (node (node (lf 81605370723245044590002182) (lf 909811792090447884) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 1728595) (lf 3178801) (lf 102266796605494)) (node (node (lf 10805829787) (lf 114361557975108) (lf 10805829787) (lf 10805829787)) (lf 53332690034767) (lf 3219847) (lf 112162669756492)) (node (lf 16040468655) (lf 136904835916005) (lf 981879286968041496) (lf 1144050656874578040)) (node (lf 6778691653) (lf 16577781975) (lf 136351522717816) (lf 1053958868554301524))) (node (node (node (lf 14027071633) (lf 1044926383081701398) (lf 14027071633) (lf 14027071633)) (lf 1761367) (lf 3473749) (lf 963886880033259604)) (node (node (lf 123705863938193) (lf 1071961172301348926) (lf 123705863938193) (lf 123705863938193)) (lf 53332689952801) (lf 119858310889483) (lf 1053954475071193164)) (node (lf 12416622771) (lf 62129856929895) (lf 98966247964696) (lf 9371909859828724056118)) (node (lf 58829979623499) (lf 1720444884563640382) (lf 1008918477186793548) (lf 1144039658134306916))) (node (node (node (lf 47832447000599) (lf 972891879056736282) (lf 47832447000599) (lf 47832447000599)) (lf 9076798002144061571222) (lf 3514795) (lf 1008926174841929818)) (node (node (lf 15503646887) (lf 127558247759940) (lf 15503646887) (lf 15503646887)) (lf 6778806339) (lf 12483166219) (lf 1035945574119817302)) (node (lf 136901614297241) (lf 1657386792661942320) (lf 8265123213309972791320) (lf 125356808732772)) (node (lf 1495239061920055308) (lf 3482023) (lf 1117010365802020950) (lf 14495809544)))) (node (node (node (node (lf 319495) (lf 15569813512) (lf 319495) (lf 319495)) (lf 1712209) (lf 3277083) (lf 12483723436)) (node (node (lf 120409073885339) (lf 891803990382641190) (lf 120409073885339) (lf 120409073885339)) (lf 1558297154224275482) (lf 3359091) (lf 102266796671030)) (node (lf 1441965) (lf 131407277777095) (lf 102265051611160) (lf 125356406079588)) (node (lf 1144019321196298398) (lf 8523800679) (lf 11544002672) (lf 8634040113371674230868))) (node (node (node (lf 1433759) (lf 909820588183601164) (lf 1433759) (lf 1433759)) (lf 6107619411) (lf 3522881) (lf 1008906383632629814)) (node (node (lf 12819095707) (lf 118760544862278) (lf 12819095707) (lf 12819095707)) (lf 69825364451415) (lf 3408255) (lf 125356809289828)) (node (lf 16040583343) (lf 136355080093924) (lf 1116987275789402136) (lf 1026922981836488758)) (node (lf 127008023109831) (lf 25233924214) (lf 1026920781068402742) (lf 1008923971792142422))) (node (node (node (lf 12147990681) (lf 891813891356016662) (lf 12147990681) (lf 12147990681)) (lf 12618104419007622332438) (lf 3490135) (lf 1035944474071318612)) (node (node (lf 1008894837687255184) (lf 972891881472655422) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 193520556703776) (lf 112162266251275) (lf 963886880570130516)) (node (lf 65424633159703) (lf 61030076833839) (lf 1026922979823222808) (lf 9371981917422762115126)) (node (lf 129207314784459) (lf 17114718399) (lf 1144026466008154188) (lf 9372063008604333998182))) (node (node (node (lf 100066162573463) (lf 972868789714862112) (lf 100066162573463) (lf 100066162573463)) (lf 123709622509781) (lf 3457381) (lf 1117012565899018330)) (node (node (lf 15637880999) (lf 127557845958726) (lf 15637880999) (lf 15637880999)) (lf 15772459235) (lf 112157702848523) (lf 1144031965176905814)) (node (lf 1116994424628740248) (lf 811091) (lf 8486529178191163850776) (lf 7896161338824648720460)) (node (lf 1679562) (lf 3293449) (lf 1053965468576858208) (lf 118759067353096)))) (node (node (node (node (lf 106507) (lf 118761215098888) (lf 106507) (lf 106507)) (lf 62128917192781) (lf 3309861) (lf 119858848432218)) (node (node (lf 119859250954395) (lf 127557845696550) (lf 119859250954395) (lf 119859250954395)) (lf 122610245066907) (lf 3375481) (lf 981884786405228598)) (node (lf 7449485359) (lf 135805726941383) (lf 1026906487148806168) (lf 126455917707366)) (node (lf 4228259873) (lf 7986667575) (lf 12483723420) (lf 8634085149367948017748))) (node (node (node (lf 1140957193) (lf 909835981346619404) (lf 1140957193) (lf 1140957193)) (lf 14698602707) (lf 3457353) (lf 1116992774689718326)) (node (node (lf 14966841503) (lf 122060287705182) (lf 14966841503) (lf 14966841503)) (lf 122610245099679) (lf 102264782127115) (lf 136351925567608)) (node (lf 11879686289) (lf 1630363545428901930) (lf 918833290231250968) (lf 8634031089679745056822)) (node (lf 126458200178887) (lf 16712016089) (lf 1116992773615976502) (lf 1053962167089184858))) (node (node (node (lf 14295670937) (lf 891795194289618966) (lf 14295670937) (lf 14295670937)) (lf 122610110881991) (lf 3473755) (lf 1144030865128407124)) (node (node (lf 19596091426) (lf 127557845893182) (lf 19596091426) (lf 19596091426)) (lf 15101321377) (lf 125356405981195) (lf 1035944474608189524)) (node (lf 101717107859607) (lf 131407411994799) (lf 918817894384107544) (lf 1144026468021420108)) (node (lf 128657491853515) (lf 1148553160883421374) (lf 1053958871507091540) (lf 111055640559624))) (node (node (node (lf 18143619768329) (lf 118759605141536) (lf 18143619768329) (lf 18143619768329)) (lf 136903762043033) (lf 3457383) (lf 1117015864433901664)) (node (node (lf 15570763952) (lf 999917878491463760) (lf 15570763952) (lf 15570763952)) (lf 195719848542276) (lf 1008923970718318603) (lf 1053962171652587610)) (node (lf 104466155389082) (lf 2023651) (lf 1116976278525575192) (lf 8634031101774372962380)) (node (lf 6376005711) (lf 3293453) (lf 1053967667600113764) (lf 114361557975048)))) (node (node (node (node (lf 147335631970314) (lf 130857453862920) (lf 147335631970314) (lf 147335631970314)) (lf 1008921229322190992) (lf 3309863) (lf 128654941454442)) (node (node (lf 6375612447) (lf 104465953226814) (lf 6375612447) (lf 6375612447)) (lf 122060489179290) (lf 3473785) (lf 1053942380443287606)) (node (lf 7449468967) (lf 8781695141208057757862) (lf 1116978479696379928) (lf 1117021362528911466)) (node (lf 55530505150531) (lf 16712130743) (lf 125356406440036) (lf 9371972926716181774420))) (node (node (node (lf 3288473609) (lf 15571025932) (lf 3288473609) (lf 3288473609)) (lf 22817710162) (lf 3457357) (lf 125356809224292)) (node (node (lf 10625756950164884619280) (lf 891817184522174526) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 9371954918371161194654) (lf 12081004551) (lf 981896881033134156)) (node (lf 12282405043) (lf 130857656139946) (lf 1008905282778824728) (lf 8412679167994082541622)) (node (lf 5436399625) (lf 1121531562716496056) (lf 125356809093220) (lf 1035953266137808996))) (node (node (node (lf 1745077) (lf 1044949472826228758) (lf 1745077) (lf 1745077)) (lf 122609976631495) (lf 3408225) (lf 1053959972092461142)) (node (node (lf 56628540203047) (lf 127556905418820) (lf 56628540203047) (lf 56628540203047)) (lf 15101206689) (lf 139650057355275) (lf 1144030865665278036)) (node (lf 9076653868811560468630) (lf 1144045712428351662) (lf 954846691403137048) (lf 1144030866067931220)) (node (lf 44535388872717) (lf 17047683296) (lf 1026938373254447190) (lf 936831191234035720))) (node (node (node (lf 12416393367) (lf 936836688792551456) (lf 12416393367) (lf 12416393367)) (lf 1008925627905638552) (lf 3457387) (lf 1144039661221429348)) (node (node (lf 102816082665643) (lf 1071984268622544976) (lf 102816082665643) (lf 102816082665643)) (lf 15571132642) (lf 1053965465221333003) (lf 1026943872423198816)) (node (lf 4228309023) (lf 1859763) (lf 12483657884) (lf 8412679180088710447180)) (node (lf 14966989007) (lf 3260687) (lf 1053968767111741542) (lf 130854232637448))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 127556100014088) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 14966972615) (lf 3473689) (lf 136349911810160)) (node (node (lf 1270031589404983306) (lf 15571025956) (lf 1270031589404983306) (lf 1270031589404983306)) (lf 52232909905995) (lf 3457393) (lf 136350985551984)) (node (lf 11812577450) (lf 13208400242012121219110) (lf 139646433361931) (lf 1144037462735044704)) (node (lf 140200551866527) (lf 8121147495) (lf 125355869569124) (lf 1117004865827897420))) (node (node (node (lf 1302673) (lf 936833390257324044) (lf 1302673) (lf 1302673)) (lf 5839167571) (lf 3244337) (lf 954863188104085558)) (node (node (lf 12819112095) (lf 14497022020) (lf 12819112095) (lf 12819112095)) (lf 69825498701915) (lf 3416479) (lf 116560716267604)) (node (lf 11745452199) (lf 15638257893) (lf 1026915283241828376) (lf 918836590779400246)) (node (lf 55531042086981) (lf 16577781943) (lf 139650057601150) (lf 9371999948313946046548))) (node (node (node (lf 14027202705) (lf 972874286601994262) (lf 14027202705) (lf 14027202705)) (lf 52232641372183) (lf 3490133) (lf 981901278542774356)) (node (node (lf 1008894837821505688) (lf 7674737351848366751806) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 193520556818512) (lf 128654404042763) (lf 112162266546252)) (node (lf 12349513906) (lf 69826572574827) (lf 1116991673835913240) (lf 8486529194683838267446)) (node (lf 99739700883462732043010058) (lf 1720444884563509310) (lf 1026932875696308300) (lf 9150639029324633423974))) (node (node (node (lf 84022336846697872777953286) (lf 1044949473094664218) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 9076770979996205891734) (lf 3375461) (lf 1026940573351444570)) (node (node (lf 126456052433063) (lf 130857453862980) (lf 126456052433063) (lf 126456052433063)) (lf 6778806307) (lf 139650460008459) (lf 1053959972629332054)) (node (lf 12416622745) (lf 202317723467824) (lf 9371927857734559154200) (lf 1144039662160953444)) (node (lf 13960323274) (lf 3514795) (lf 1008926173768187994) (lf 91264028819464)))) (node (node (node (node (lf 581639) (lf 118760543928328) (lf 581639) (lf 581639)) (lf 62128917192783) (lf 3244321) (lf 112162267037772)) (node (node (lf 120409073901723) (lf 936839987327434790) (lf 120409073901723) (lf 120409073901723)) (lf 1558297154224209946) (lf 3391859) (lf 918834391621926966)) (node (lf 1433647) (lf 135805324288199) (lf 918820096091717656) (lf 1117018063994028132)) (node (lf 1144019320927797406) (lf 8523800663) (lf 136350985846904) (lf 963886876006727764))) (node (node (node (lf 1695903) (lf 111063023042572) (lf 1695903) (lf 1695903)) (lf 6107586579) (lf 3547567) (lf 1026920782142144566)) (node (node (lf 14966579355) (lf 127556637884486) (lf 14966579355) (lf 14966579355)) (lf 123710025195735) (lf 3441023) (lf 126456320917606)) (node (lf 1450033) (lf 1925227) (lf 1144008873553674264) (lf 1116994974384062518)) (node (lf 14362984647) (lf 25233924214) (lf 1035927980323160118) (lf 1026938370301657174))) (node (node (node (lf 14295474329) (lf 118759605059606) (lf 14295474329) (lf 14295474329)) (lf 122610110882003) (lf 3359067) (lf 1053958872580833364)) (node (node (lf 2617548835) (lf 1044949475510583358) (lf 2617548835) (lf 2617548835)) (lf 123710025179297) (lf 116560312827915) (lf 981901279079645268)) (node (lf 11437512784544503578662) (lf 69826438324303) (lf 1053944577587494936) (lf 1116992771199991862)) (node (lf 129207314800843) (lf 17114587327) (lf 963886878959517780) (lf 1117021358502314090))) (node (node (node (lf 117658348617879) (lf 972874287273082912) (lf 117658348617879) (lf 117658348617879)) (lf 136903762043093) (lf 3506533) (lf 1144034163663290458)) (node (node (lf 15637881009) (lf 1071975471858434118) (lf 15637881009) (lf 15637881009)) (lf 15772475619) (lf 1144026463994478603) (lf 1008926175378800730)) (node (lf 105015911211163) (lf 811059) (lf 1026904285441196056) (lf 8265096220299510841420)) (node (lf 1704141) (lf 3178765) (lf 123155772211296) (lf 104465953177608)))) (node (node (node (node (lf 221195) (lf 127557308121096) (lf 221195) (lf 221195)) (lf 7584096337) (lf 3162407) (lf 123157383315552)) (node (node (lf 10805813403) (lf 1044939578563608618) (lf 10805813403) (lf 10805813403)) (lf 120410684874907) (lf 3408249) (lf 1008906384169500726)) (node (lf 3154468903) (lf 135805189808295) (lf 1035913686403563544) (lf 1117019163505655910)) (node (lf 401441) (lf 17114800375) (lf 112162266906700) (lf 8486529211176512684116))) (node (node (node (lf 2214731789) (lf 936859778536783884) (lf 2214731789) (lf 2214731789)) (lf 119861130461395) (lf 3195211) (lf 1144014372453990454)) (node (node (lf 8191210140627843104918) (lf 15571026104) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140202699612367) (lf 12080873483) (lf 139650460450942)) (node (lf 97318457409680) (lf 1630361895557480490) (lf 954862087250280472) (lf 954863184077553718)) (node (lf 126458200178887) (lf 16712016057) (lf 112162669559884) (lf 1035951067114553440))) (node (node (node (lf 1482909) (lf 936831191234412566) (lf 1482909) (lf 1482909)) (lf 122610110881943) (lf 3490139) (lf 981902378054402134)) (node (node (lf 160535408844834) (lf 1044957172092092478) (lf 160535408844834) (lf 160535408844834)) (lf 15101272273) (lf 126455917625355) (lf 1053958873117704276)) (node (lf 9076653869361651925158) (lf 1144045712696983758) (lf 8412670144302153367576) (lf 1026937275756085332)) (node (lf 128657491869899) (lf 2089209) (lf 116558702444628) (lf 14495612936))) (node (node (node (lf 153933775577110) (lf 999900283084193824) (lf 153933775577110) (lf 153933775577110)) (lf 136903762026649) (lf 3359083) (lf 1053967668673855588)) (node (node (lf 1400875) (lf 127557846040656) (lf 1400875) (lf 1400875)) (lf 195719848542244) (lf 117655261069323) (lf 119858847940698)) (node (lf 102816283967642) (lf 2023635) (lf 9372062965723380514840) (lf 954875278705459276)) (node (lf 6375989323) (lf 3162383) (lf 125354795466852) (lf 14497021960)))) (node (node (node (node (lf 1207006482650996746) (lf 909809593067159564) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 114912791199888) (lf 3195179) (lf 12081004656)) (node (node (lf 2080595991) (lf 891817192172601406) (lf 2080595991) (lf 2080595991)) (lf 120410617757850) (lf 3506553) (lf 100067638640694)) (node (lf 11879702699) (lf 9076843046387410583718) (lf 98967590469656) (lf 1144042960293183594)) (node (lf 55531042021443) (lf 17114783975) (lf 126455918067814) (lf 8634112170965712289876))) (node (node (node (lf 5436088337) (lf 828750302432985110) (lf 5436088337) (lf 5436088337)) (lf 186922681647172) (lf 3375445) (lf 128655344107626)) (node (node (lf 123705863954589) (lf 936853181466968126) (lf 123705863954589) (lf 123705863954589)) (lf 9371954918371161129118) (lf 12081004555) (lf 1008918478797406284)) (node (lf 12550840499) (lf 130857655943338) (lf 1026919681288339480) (lf 8486466144289054965814)) (node (lf 5436383241) (lf 2089087) (lf 128655343976554) (lf 9371981942711529554020))) (node (node (node (lf 116560313417880) (lf 999917874599149590) (lf 116560313417880) (lf 116560313417880)) (lf 118211661586583) (lf 3440993) (lf 117659287814230)) (node (node (lf 10846928735012479320070) (lf 118761215098948) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1859683) (lf 112162668904459) (lf 981902378591273046)) (node (lf 12416639157) (lf 62129856716849) (lf 8043744270026546003992) (lf 1026943872825852000)) (node (lf 1495239061920104516) (lf 3162371) (lf 1035945572509204566) (lf 118757322309640))) (node (node (node (lf 14563877015) (lf 127554086797344) (lf 14563877015) (lf 14563877015)) (lf 9150593986187843240088) (lf 3285391) (lf 1117019162968784998)) (node (node (lf 129204361732267) (lf 1071978771601277022) (lf 129204361732267) (lf 129204361732267)) (lf 1876194) (lf 1053967664244621323) (lf 1035951071677956192)) (node (lf 8523341879) (lf 1728691) (lf 112161730035788) (lf 9150593979034708475980)) (node (lf 16040730831) (lf 3293455) (lf 1117019161895043174) (lf 104458168549384))))) (node (node (node (node (node (lf 73735) (lf 1071961172301299720) (lf 73735) (lf 73735)) (lf 16040714439) (lf 3490073) (lf 1144050655263965304)) (node (node (lf 102815008792731) (lf 118759605190694) (lf 102815008792731) (lf 102815008792731)) (lf 52232909840411) (lf 3482023) (lf 139649520484464)) (node (lf 11812577450) (lf 128108608643271) (lf 94568470216728) (lf 1035953270701211748)) (node (lf 860289795624386718) (lf 8121147479) (lf 126455381196902) (lf 8412679184486756958292))) (node (node (node (lf 1433745) (lf 909815090625380364) (lf 1433745) (lf 1433745)) (lf 6107603027) (lf 3359031) (lf 963870387358842934)) (node (node (lf 14966595743) (lf 15570763844) (lf 14966595743) (lf 14966595743)) (lf 53332690034719) (lf 3359103) (lf 119859251150938)) (node (lf 12819226795) (lf 16712016103) (lf 1053936881006100504) (lf 954865387798429750)) (node (lf 6912925767) (lf 16577650871) (lf 102266796474422) (lf 1117009263874408532))) (node (node (node (lf 1812127763) (lf 855785094336987158) (lf 1812127763) (lf 1812127763)) (lf 12618104422856248672326) (lf 3359063) (lf 1008922876307046484)) (node (node (lf 1008894837821505680) (lf 972886383914434622) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 193520556818464) (lf 100067638165515) (lf 1117004869854494796)) (node (lf 1499191) (lf 69826572574823) (lf 1144013271600185368) (lf 1026920778115612726)) (node (lf 120410416455883) (lf 1720444884026638398) (lf 1053954473460580428) (lf 1117019159479058534))) (node (node (node (lf 84023517546408279781031942) (lf 999917874867585050) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 9076798002144061472918) (lf 3391845) (lf 1053962171115716698)) (node (node (lf 12416589991) (lf 972891882009526342) (lf 12416589991) (lf 12416589991)) (lf 7181492323) (lf 981896874993221643) (lf 117659824685142)) (node (lf 16711622837) (lf 974947) (lf 1008889886931681304) (lf 136351925076080)) (node (lf 13960323274) (lf 3178761) (lf 1026943870812586080) (lf 891803990382395400)))) (node (node (node (node (lf 1677860873) (lf 127556636950536) (lf 1677860873) (lf 1677860873)) (lf 6510223437) (lf 3178789) (lf 116560313548884)) (node (node (lf 102265185861787) (lf 127554489450534) (lf 102265185861787) (lf 102265185861787)) (lf 1558295504352788506) (lf 3424627) (lf 954863188640956470)) (node (lf 3288719403) (lf 131407143526599) (lf 954848893110747160) (lf 1144039661758300260)) (node (lf 516145) (lf 8523800631) (lf 139649520730238) (lf 8265123246295321624660))) (node (node (node (lf 1695919) (lf 14497021964) (lf 1695919) (lf 1695919)) (lf 14430150867) (lf 3211591) (lf 1053942379906416694)) (node (node (lf 12819095703) (lf 118761215950928) (lf 12819095703) (lf 12819095703)) (lf 122610245099727) (lf 3473791) (lf 128655344173162)) (node (lf 1369155862660497424) (lf 1630363545429098570) (lf 819754098428919832) (lf 7896161326730020814902)) (node (lf 15436726471) (lf 25233924214) (lf 1053942378832674870) (lf 1144031961552912470))) (node (node (node (lf 1482905) (lf 999900282413105174) (lf 1482905) (lf 1482905)) (lf 119311441748167) (lf 3391835) (lf 116559776186452)) (node (node (lf 2885984291) (lf 8781587032269226901566) (lf 2885984291) (lf 2885984291)) (lf 15101321425) (lf 117659824472075) (lf 1008922876843917396)) (node (lf 11437512784544503578646) (lf 140203773485287) (lf 1144016570135068696) (lf 954875283671515212)) (node (lf 119860593524939) (lf 140204310388959) (lf 1008922875233304660) (lf 9372063010803357253738))) (node (node (node (lf 117659959230615) (lf 855785095008075808) (lf 117659959230615) (lf 117659959230615)) (lf 119311441764505) (lf 3359079) (lf 1026943871886327904)) (node (node (lf 15570698406) (lf 1071984267951456326) (lf 15570698406) (lf 15570698406)) (lf 128658297356515) (lf 116555749425163) (lf 1026940573888315482)) (node (lf 104466155454634) (lf 679987) (lf 9371972893730832941080) (lf 8412670172889455689804)) (node (lf 1695823) (lf 3195149) (lf 1117015863360159840) (lf 12348588040)))) (node (node (node (node (lf 352267) (lf 15571025928) (lf 352267) (lf 352267)) (lf 62128917192721) (lf 3211559) (lf 125356406571108)) (node (node (lf 10738704538) (lf 118759605272624) (lf 10738704538) (lf 10738704538)) (lf 122060489244874) (lf 3424633) (lf 1026920782679015478)) (node (lf 7449468971) (lf 9076870068535266394310) (lf 1053928084913078296) (lf 1144040761269928038)) (node (lf 175926021586976) (lf 16712130791) (lf 116560313417812) (lf 1026937270790029396))) (node (node (node (lf 3288473613) (lf 999910174259494924) (lf 3288473613) (lf 3288473613)) (lf 1744981) (lf 3375437) (lf 116560716202068)) (node (node (lf 1318945) (lf 130856380727406) (lf 1318945) (lf 1318945)) (lf 140202699612319) (lf 126454307012619) (lf 954875283268862028)) (node (lf 1466419) (lf 131407411765419) (lf 963869286505037848) (lf 9371900852629469298742)) (node (lf 5436399685) (lf 16711884985) (lf 116560716070996) (lf 1117015860944175200))) (node (node (node (lf 1745053) (lf 127553415708694) (lf 1745053) (lf 1745053)) (lf 135804250415303) (lf 3318163) (lf 1026938374328189014)) (node (node (lf 19596607525) (lf 118760543928388) (lf 19596607525) (lf 19596607525)) (lf 123709622460577) (lf 12080513035) (lf 116560313057364)) (node (lf 9076653869361651925142) (lf 1144045712696983726) (lf 8486457120597125791768) (lf 1053958873520357460)) (node (lf 1679437) (lf 2089185) (lf 1117009266290393172) (lf 82467935666184))) (node (node (node (lf 153933305790472) (lf 1071957877122252832) (lf 153933305790472) (lf 153933305790472)) (lf 136904298930329) (lf 3391851) (lf 125355869208676)) (node (node (lf 1342097980609806346) (lf 1044957173300052048) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 195719848296484) (lf 1026940568519524363) (lf 1117012566435889242)) (node (lf 1564735) (lf 2023603) (lf 12081004700) (lf 9150539935839179931724)) (node (lf 14027448523) (lf 3211535) (lf 1117018062383415396) (lf 122058139484168)))) (node (node (node (node (lf 1207006482650996746) (lf 118757322309644) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 123159329751184) (lf 3244331) (lf 136351522848888)) (node (node (lf 4228112407) (lf 118760007991358) (lf 4228112407) (lf 4228112407)) (lf 1826911) (lf 3539321) (lf 1116992775226589238)) (node (lf 11879702695) (lf 9076870068535266164902) (lf 954857689203769368) (lf 136351522422896)) (node (lf 5704884293) (lf 17114783959) (lf 128654941323370) (lf 1035944470044786772))) (node (node (node (lf 5436219409) (lf 118757322424342) (lf 5436219409) (lf 5436219409)) (lf 22817710148) (lf 3391829) (lf 139650460385406)) (node (node (lf 88521223381137) (lf 118760007041086) (lf 88521223381137) (lf 88521223381137)) (lf 9371954918370892693662) (lf 116559775956999) (lf 1026932877306921036)) (node (lf 12550856883) (lf 129207784521898) (lf 1035926880543096856) (lf 8634040096878999814198)) (node (lf 180325276237892) (lf 69826438225983) (lf 136351925371000) (lf 1053967664647323748))) (node (node (node (lf 1237015) (lf 127557845565462) (lf 1237015) (lf 1237015)) (lf 9076798002144061571270) (lf 3473761) (lf 1117010366875762774)) (node (node (lf 10847144907794593103878) (lf 127557308121156) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 6913040483) (lf 125356808634379) (lf 1008923976355545174)) (node (lf 12416639129) (lf 202317723713616) (lf 8265105198911463276568) (lf 1053965470590124128)) (node (lf 1495239061920104460) (lf 3227907) (lf 1053959971018719318) (lf 127553415331848))) (node (node (node (lf 14563942553) (lf 999917875270238240) (lf 14563942553) (lf 14563942553)) (lf 1117012018962530456) (lf 3375473) (lf 128654404092010)) (node (lf 129205167038635) (lf 1900773) (lf 125351842578443) (lf 1053965470187470944)) (node (lf 105015911309487) (lf 135255098540210) (lf 116559776546900) (lf 8486529206778466173004)) (node (lf 13893198023) (lf 3162391) (lf 128653330350186) (lf 891817184522125320))))) (node (node (node (node (node (lf 188423) (lf 14496071688) (lf 188423) (lf 188423)) (lf 16040845519) (lf 3244315) (lf 100067639132214)) (node (node (lf 120407194837147) (lf 1044939578295173158) (lf 120407194837147) (lf 120407194837147)) (lf 1558297154224275530) (lf 3506545) (lf 1144050656337707128)) (node (lf 1417386) (lf 128108608643239) (lf 98966516727832) (lf 1053967669210726500)) (node (lf 1144019321196298414) (lf 8121147447) (lf 128654404452458) (lf 8486466160781729382484))) (node (node (node (lf 1695889) (lf 118757993480204) (lf 1695889) (lf 1695889)) (lf 5704933395) (lf 3424567) (lf 981884785868357686)) (node (node (lf 10671579287) (lf 936857586492899398) (lf 10671579287) (lf 10671579287)) (lf 69825498701911) (lf 3383707) (lf 123157786034272)) (node (lf 16040452267) (lf 16712016101) (lf 94568201453592) (lf 963872587053187126)) (node (lf 98531217821735768159698950) (lf 2039929) (lf 954863187030343734) (lf 1144030862041284692))) (node (node (node (lf 1286297) (lf 101165136642070) (lf 1286297) (lf 1286297)) (lf 12618104422856248672278) (lf 3424599) (lf 1026937274816561236)) (node (node (lf 1008894837821472912) (lf 1044943977952362558) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1585320401457250336) (lf 12483723275) (lf 1144026467618766924)) (node (lf 34638307581975) (lf 69826438324327) (lf 837769596450029592) (lf 9371972910223507357750)) (node (lf 129206509478091) (lf 17114718431) (lf 112160655933516) (lf 1144040757645934694))) (node (node (node (lf 118209782161559) (lf 118757993512992) (lf 118209782161559) (lf 118209782161559)) (lf 9076798001593970114710) (lf 3424613) (lf 119858311069786)) (node (node (lf 15637815463) (lf 1044949476047454278) (lf 15637815463) (lf 15637815463)) (lf 15504023779) (lf 1053954470104891403) (lf 1117010367412633686)) (node (lf 16711622809) (lf 974931) (lf 9371954879332323426328) (lf 1144050657277231224)) (node (lf 13960323274) (lf 3227913) (lf 1035951070067343456) (lf 936839987327189000)))) (node (node (node (node (lf 1188963496839159814) (lf 127556905418760) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 7583965261) (lf 3227941) (lf 117659825176662)) (node (node (lf 119857371906203) (lf 7674737338654227218470) (lf 119857371906203) (lf 119857371906203)) (lf 12765570287405265141786) (lf 3252619) (lf 963870387895713846)) (node (lf 3288719399) (lf 127008828350631) (lf 981870490875019288) (lf 1053968768722354278)) (node (lf 516129) (lf 7986798679) (lf 100067639001142) (lf 8412724220483030745172))) (node (node (node (lf 113261375897744) (lf 127556100014092) (lf 113261375897744) (lf 113261375897744)) (lf 14698586323) (lf 3408201) (lf 100067101769782)) (node (node (lf 14966579351) (lf 127557308973136) (lf 14966579351) (lf 14966579351)) (lf 140202699612375) (lf 3506559) (lf 12483723376)) (node (lf 11879702701) (lf 1630363545429098538) (lf 102266662223896) (lf 8486457137089800208438)) (node (lf 15436792007) (lf 3080313) (lf 100066028027958) (lf 8412724223781565628506))) (node (node (node (lf 1745049) (lf 1071957876451164182) (lf 1745049) (lf 1745049)) (lf 119311441748119) (lf 3440987) (lf 1117009267364134996)) (node (node (lf 2886000675) (lf 999917877283504190) (lf 2886000675) (lf 2886000675)) (lf 123710025113761) (lf 119858847760395) (lf 1026937275353432148)) (node (lf 105015777091735) (lf 131407411994831) (lf 8265060162915189489688) (lf 1053954475473846348)) (node (lf 128656686547147) (lf 140203773386943) (lf 1026937273742819412) (lf 1144050653250650224))) (node (node (node (lf 1253401) (lf 101165807730720) (lf 1253401) (lf 1253401)) (lf 136904298930391) (lf 3424615) (lf 1053965469650600032)) (node (node (lf 15570763942) (lf 1044949476315889738) (lf 15570763942) (lf 15570763942)) (lf 1876069) (lf 1144030862041055239) (lf 1035947773143072858)) (node (lf 104466155454618) (lf 1666396739890462770) (lf 9150638986443679940632) (lf 8486457149184428113996)) (node (lf 5436465223) (lf 3244301) (lf 1035953269090599012) (lf 108863999754248)))) (node (node (node (node (lf 614411) (lf 127558247759880) (lf 614411) (lf 614411)) (lf 123159329751244) (lf 3227943) (lf 126455918198886)) (node (node (lf 2214846487) (lf 127555698294832) (lf 2214846487) (lf 2214846487)) (lf 122060489244826) (lf 3449251) (lf 1035927981933772854)) (node (lf 4228243495) (lf 9076870068535266394278) (lf 85772108431384) (lf 128654940962922)) (node (lf 6778560579) (lf 16712130775) (lf 123157383184480) (lf 9150611997831264501844))) (node (node (node (lf 2214731785) (lf 127556905418764) (lf 2214731785) (lf 2214731785)) (lf 186922681647172) (lf 3391821) (lf 117660227829846)) (node (node (lf 6509830169) (lf 130857454469230) (lf 6509830169) (lf 6509830169)) (lf 9371954918371161194702) (lf 128653330300939) (lf 963882482523619404)) (node (lf 3691405347) (lf 130857656139978) (lf 981883685014552600) (lf 8265105215404137693238)) (node (lf 4765294601) (lf 136904835801273) (lf 123157785837664) (lf 8634112179761805312100))) (node (node (node (lf 14295670941) (lf 7674737329858134196246) (lf 14295670941) (lf 14295670941)) (lf 119311441649815) (lf 3375457) (lf 1035945573582946390)) (node (node (lf 1368103) (lf 127556636950596) (lf 1368103) (lf 1368103)) (lf 15101272225) (lf 136351522422795) (lf 1117009267901005908)) (node (lf 9076626847213796245654) (lf 1144045712696787118) (lf 8634031073187070640152) (lf 116560715710548)) (node (lf 44535388921925) (lf 2040033) (lf 1144030864054665300) (lf 891795194289242120))) (node (node (node (lf 153933775577096) (lf 1044939577892519968) (lf 153933775577096) (lf 153933775577096)) (lf 1117015867454570708) (lf 3441003) (lf 1117018063457157220)) (node (node (lf 10994736874783047434250) (lf 8781650092559614853200) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 15571132642) (lf 119854284357643) (lf 1144034164200161370)) (node (lf 4228309039) (lf 1859795) (lf 100067102130230) (lf 9371900864724097204300)) (node (lf 14027448519) (lf 3244303) (lf 1144039660147687524) (lf 15570763784)))) (node (node (node (node (lf 147339658502154) (lf 765696601867108364) (lf 147339658502154) (lf 147339658502154)) (lf 123159329734800) (lf 3309867) (lf 139650057732222)) (node (node (lf 6375858207) (lf 108863999754308) (lf 6375858207) (lf 6375858207)) (lf 53332690034775) (lf 3187075) (lf 1144014372990861366)) (node (lf 12819243183) (lf 9076870067985174806694) (lf 963864888458526744) (lf 139650057355376)) (node (lf 6778626117) (lf 17114783927) (lf 12080873584) (lf 9371981933915436531796))) (node (node (node (lf 11879587985) (lf 972868789043773462) (lf 11879587985) (lf 11879587985)) (lf 14497259730) (lf 3424597) (lf 1117004869317623884)) (node (node (lf 123705863938201) (lf 127556100063294) (lf 123705863938201) (lf 123705863938201)) (lf 1843297) (lf 119858310889479) (lf 1035940076561678412)) (node (lf 102266796671155) (lf 1957999) (lf 1053941279052611608) (lf 963870383332311094)) (node (lf 1663051) (lf 1720444884563640414) (lf 139650460254334) (lf 9371999957110039068772))) (node (node (node (lf 30238650343447) (lf 127553684144154) (lf 30238650343447) (lf 30238650343447)) (lf 8191327264458147414166) (lf 3490145) (lf 1144031964640034902)) (node (node (lf 10847144912192639614982) (lf 15571025988) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 7181475939) (lf 128655343566859) (lf 1026938374865059926)) (node (lf 16711622839) (lf 202317723713584) (lf 9371909843336049639448) (lf 1053967669613379684)) (node (lf 1495237412451287052) (lf 3449251) (lf 117658214072406) (lf 127553683800072))) (node (node (node (lf 972878685320454294) (lf 127557845647392) (lf 972878685320454294) (lf 972878685320454294)) (lf 1117015867454570648) (lf 3408241) (lf 1117021361992040554)) (node (lf 128654538801323) (lf 1892455) (lf 1144039658134208523) (lf 123157382824032)) (node (lf 105015911309471) (lf 2023543) (lf 117659288174678) (lf 1026932872743518284)) (node (lf 14966972619) (lf 3227927) (lf 1117021360918298730) (lf 936853181466918920))))))
set_option maxRecDepth 524288 in
private def p15641 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x107c1fd409d88be0b2204bc8d70376239a000c09d0001003e04b8037001d02e60da87d8801f01c405c800e93d312641d740db8196036a4f3c345060127961a2817b1349278e0db88de90df06e44794413882624c218ec3a906de124208bc2e705f1000608b800086330c741b88318908f211c038886e93c306dc45043f583920cda0e1c3f503851fbe43387ee913f0b741784867837206ec44f47e1907a1f84038886690e701c44394985930a115a4efc3c304bf097c25749dd92e2050a4edc9c912cd276609e816e93af032c08c80dc93ab08140d64065869e0bac18a404581360114032445188e211424e9c49308ca0bc24e8c22d074a0df24e7c1a1139b0b7c17849cb833e0bc24c4c2a313120da41b3832d09060efa4c4c2a3131227024e4c1a112dd271e23f8362938b07240f449c3838e079a4e0c2a3050d26fe1a082e5065926f621b84809377083c1ae49b9920a0f024dbc443046d0bce16f82f2936b0e1c24a49b383820cb24d8c225047112361c8848c935f070419943df87be12aa4d6c49b120126ae15182889353113422c82c487f7005408683fa85970b2c15e43db8012032c1ed49a792f2074a1fbc117013e0fda4d2c389078100fe01f80a3005d268e45181bb1159268610281b08827104c248499f844a0a224cec2f5121b24341d5499b846225924ccc35f132f0f8424c49958926264e20d82388107026c022808293230e8c1be498f84a2080c0d84185815205ac0928184931b0cbc4c5c17501e605b24c4c453095e11442388343065a0d941df4987827a05b24c2c905077d260e111823893030b144bfc45f095d25f60bd892e92f70e0424a497984620a5a4bbc343078125d6092818a92e708bc11f42f785d20c9c17b497186f20bea253c1c9094d25be20d846505e20da411b41df8346077a147c2a9051d10d621a833089a70e940338154896b12d402984d292db03f40b9433186860cc24b5c2e9066d11560e48294886b115421a496988360a9c4b3c45905852596044829692c7124c1d6496184260b224afc0b705912576117829492b7005c00a83308183030405d802e92b303f419c495781fa05b24aac13b02d9254e00b801103b9254600b8015128d253e21e847683bb08440ee494d894a252e2278949887a0eb24a3c2df06650a36112828c928b0e741e8442d87da10b220cc0a5008210624a1c2eb066d2506156893f84620a5249ec0a70119093e1278294894f08c415582948947028c0634311861a0c441be449f83ee06b224bc22d047d123e09c8142859f0b3c06340af815e01a2244c1210265121620680d087cf0ba417b43cf840e0f3a05cc3e701710f3e1e7812906b111e6056806888e7103c068446f82520f240c5425f88be0b0a10cc0410431069e06580d08037004400d411384be098207bc11301ed003e002800e8107004c04140db8012036a00fc011003d006600880188017002c0d340df8012037a032c00700c9070e00b81c2803b004400e44678422076a225c4970895118624b846e888f125c2234401892e100221bc49708cd10ae25184368007123c001440f891e103a1f4c49f07d10f6e24f83da885310ac214445f88c2117a229c46108a511262308448888711842214471890a11e2236c48508e110e62428438886312142184469890a11a21b7c4a706dd115625384728823129c23643dd88aa10421b7c48906dd000e1ee800287b70f6c001493b80820872278c2bb057a08c414d44a1854e194a1fcc011006a006206ec00901b900861fc80208917010c0fb802e8867010c20cc1f9005d101e0bd85a487eb00841fa84a108650fce08d802e8003051c00043e987e60082160c4a309160dba031c2c109e1000600283e908aa106406d800100c50fa600283e9001d0ffe1ff8406883f115420f4909805a0872252c229053e0a2207ac01501e91256112893a87c70f8c221447b843e0b12226c4a3089910f624b849487f70fec010442188921184257441b894610f220bc38b054e0f0a209c4a7094a24d20a7c0ad029e01a2205c48f082d0f9e205848f07cd0b5602082d5018d0fb625083ec87d7108409640f7802a0024067841301ee1054250841a8037008400d83f3093e0faa1fbc3f70041104e06780dc881307d401743ff891e0ffa1fec47b08110f9624f841280c7018c00783fd093e0f92241c4a908eb128c23a44218042108424f83f287c30f842414189870224220c3c1890052061a49dc2391273110c1d683e387c6126a49bc383075124d61c083c292670e3c0d2824492630e041d6492f871a0f0a212c4a7084924b6161843d09461162495c22905111236030814c889712341b7443f892e10fa202c3e30809109e253844a87bf0f7c213814c8877091421d8445894e1112494c0ff02e1249e09380fe924b0e44491c061048d048e09180fe924307240f1491f877e0d7448ec4a5094e11f210fc495092e116a10bc217004e087a48dc223046d246609d814284bf0e8412f891783fa06b248ac1fd0355244e1b8837704c10b1e1ca83b881930a8c16340c38192008c06142b983f20872132c26506e6097a15bc2b900560ada488c1f70355243e1d582f3121b124c232c4a308c9242e0e0828c92130eac1e089078922241625384a492070e141d64901870e0eb247fc12301c523f614f8229050d1dee10782130ef5) (q (ReplayFast.packedGroup 6 0xd0438a42ad87a602245668929133608c415681cf053524a60448929159d2b3604483d3159a266c15880ff027a2a9e2218047154d2b3604483d312522b32567c08912ca0a6c5488aba959b022414d8965038a2a4415e4acb83421f624edc21313b52b2610989c9145911ae0d0822508d52b1e146845188a20cb2562c1230c292b0e05b85229583148c0308654957f147432080b7053e0b1255ec20f03b52ae604480fe924f0e1455c4123924e28c40914927924e2ad604489aa94eb08444af409d84260272536c45914a302dc4b0494d870a2532493c92700a60f4c0914a2782ea03cc4aa4a1194a20a1a4e0c13b02ca050a4b8c3431531252615183811292113c2558971126a02040ba89ee935b11d44828a9e935704ec07f492794ae249c029860a924f0154029892692d325a448d49278c261844493860c925b0674106892d0fb1264e1a18a46931b057c1dc497582e625d40b74939827a03fa208c41108f908de23f847d08ea24141df83c506ca2632091c055046e0224091861307b227b43068939053a186c30582110586183c22c89678446264a49cc089052e24a61bd80fe8887062c494443f83fe073a20ec19d12350c7e079832e81eb082414e82c2819b019c5524003819a000c20e80f4851703cc53a423782460154145843f046e1b1436b86f512161c6211bc12300aa0a2c21f831f0c22182c112819d046e1f640e08443135a1a62493c225033a083411b87d90382106c55a8966887f1aec34987010d9a10fc375490b844a242a11bc19d041a08da485c19d041a070411bc23703b610e621c8440887f06741c389390fb10a2e0918055087e2a3c5458081124e0a7414586130c22089448584590586084c30d428b8d6a1b2c369828b0d9910fe09189ab0c26184421f844f0c3e186430581c1138110fe21f87d9033a182a4d5c0550d6a1b2c36981c1144d249e4938a4093230b9c4c84971844a26aa499c2af1335048e1ec8123126627b452b49338112295a18fc0550c19048e52b808914da048c1e5897102dd048e52b8a6d01122a4415e81c505360dec0b983730406081c1bb8123063e0884016892902ea0a7430e8a110826124438a86e9088a24ca55dc1ff05792ae6172834114e12ade0d58318956b1c6c15186f085170704106828a956708441b1819305912ac61728341065d109e1c383850d1d0a2e161842705152abe55786f7053e1ba247bc34311ee2abe15382a30db529364988a4c9217113430c860b12161842556ca8f154a02140354aab8cd2129432e4aa992522a9e01280c701292a16542823e94af295c0f44737870a0e1c39b4aa5827a06041cf8a8302b12a8e0e0898895430a7c52888fc84bf0e2c12f83be953f0b941a3898d13492a761d180e105ce0c8c18b4a9b8102242a54cc99912612a5e0ba8160952b08b4135823e95270d141ae4a91805202c44944161873204f40b6816f024602140b042c7864a0b1a547c13d030205ba546c0f3151704f40c0816c9513024c047416182b227dc0b0806a950f05ec20b4a85809609fa541c12302d903fe0b9816f024a03fa540c20d058529fe09e89d094fb0de40b64a6987420df2519ca331269120e1a38a690906269253dc18b02d9243648689cc94f329a42418a78936f0684235c9cf136e11aa4c3c175130d29e61a38389077d29de0d1896e94cf03845334a75826a05ca532ca6508d529c60d28a71075929ce208849094e312642368300921f0b741c1890e94df0e0c34b4a2188be1124221838b04460a9c5104a6d81120a5c1bb82fa94d7245c12e4a6985ca0d1c1964a67874627da532c4430479281e4b78a0694c7068c48d4a3994721c6a530c37b02dd297e0fa823f045e074a52ec39d06f9296e0fa821c94b30e8418f4a5783a607d40f54a558056062a529c3a707b129462268966949f08944cac995075d293649b8714949707ac095820913e127ce16f89f30665292610481ea948f0e340bd83c0948b068411d4a4386ca0ea2520c181073e0f4251fc44308d5289e3658a270da5282e5148a0b095528f61a2818882ab055451dc0a7011d28e60bd8698944f289c36c4a3788ee10f41d74a3589260eba519c175010205ba518c32705f9045e1908116889702040ba844b026a05ba517c475145b11fc1ae4a2b84260d72514c389068a0efa513c6d513121b32512ca250f410c561ca8314944b0d143cd479d86860d1c3ce4a2386860d1c38849c1844a2702510c237048a06d41614a1f834225bc2494a1d8546104a4d1c9a30fe5109e2138456943724e411e4a1985be243a50bc029018d087e164821f075d28561a0879e942706941804a1192620ea41c286e8941f068448d42f986460be2506c3430311241e4838900941710f44984a09868a2692503c49312610cc64a78330940b04c40844a038e220d1c38f4127824e0d5a4f3c38913cd0fde00483f6812f082404b49e393c623a24c4c343131100fe08f803e85970294165428f84520a3a500c089053127fe044829706f605ca4fec127005d27ee4c183e387c6240a4fcc08913d527de09e815293eb252c47e49f3929e0eb24f8c363132e0eba4f7c13b02dd27b61578978812f06e404b486f902a21bc47449eb845e0a5a1aac30913a90d4e1a9802d06a9274e07e810291af0e0c16e89d307551f661128236883f116416443fb81ea) (ReplayFast.packedGroup 6 0x187c303817b1439044611a82df027a04ec09a8611097612e4303817712020e1c05b84930936127423a82c108be10a416282c9053a0a941508283065a0cfc4a28175022206520cdc021042a066c156421580aa085215ac021027604f415682b507220f143084391856a0ab4010819b827a04ec0cd42b580420dec5678021042a0dec044896500960ad41e58aa886df0d0c109891e855b008409d844e80430ab40108612855b015c010866f07220dbc156802107850e461b782ad07220e04010820b0f190f0e4bd864487230e04044816f02e605d40798390855b0ab401080570c250dbe0108446848f0e2c030897d0842091a144c22509261244226890514660a220bbc3c30c19008602a836f02ee0084156838105461834209817502de02041e843c58c1e181c14f82291202124422289250787012c28d419b833618321c8c3ad0926124423a8905128e24d40df829d05310dbe0108ab90c2105de227802180ae0084156817702ba252433283810417082c1d4415d870202240b78175075a124c248841b120a08e40ae893482ef0dbc01082ad02ee190c1518623120e25f21b7c021055a017c3258089123205cc079838106de2a440ad897486df022414c81bf13e50ab6010805f0c3e19440bb86810c66089e480820b892611944e740218042082c30e42158112017c1bd813d159e25941588aa68417008433883910042017c02486870a5202dc55a866903870a8c1e2417782b624620aec29d04422592086c1230cd9017e086805f0246191c30a812302ba18ac4808493083605dc4d8866282ef24cc4c1865482bb06041cf82ac821b017c066c123004219da02fc177019a017c0ae8933073a19bc3308225038618a40c0810c8387033402f815d126619844da817780be1912066c44700bf0574499805f019a05dc0e1839d0c221864112820b0c0e04365478a8b010203cc0868a3484170b7c1c3890109260b0409a816f02da0204079810c838706040cdc611136a181a0bbc15d00be113c066c36f0786033433e893306de0f0c4aa89ef019a03cc040839d0cce0894086849312020ab431740cd926625540798a4f0cca05dc0668aa50a42017405b8179875e126c202807282ef0b7c25f84c10c4e089c1c3890102ee05e40c68493121a27c423a81a30336085410581c306650f0e0c081751266089c1e1862c844f293c11343db88d227a2113c62709820e1c4808a1909222434212819b132a0db4113814b07b6032c24243d19296267a1e1c387143e0ea21b7c0210cfe24cc0a6c46b0cd1017e306839102ba0e74010836f12660e7402f89ef12aa0204079864b0c86188c024851d016e2404249849b08ea043422f894705060b12086c44d08ea0a2456680cf853a0cfc1e8405f926605d4321864b097a188c16f83870092147405b89010786124424d849d084a117c21482c9058a0654150803d07d60db40a6814b00be0a0c19980cf02190fae1c382df097a02dc48083c30926126c24e82c108be10a409b82c9058a065415282a1007a0434566835b0c99043608683fa822300f41ad811107d50e46010864e86df0604156c15b055905761c8843708a6057421384430c320224547842705be181c3078901044612441b781351571114e1c8844f804218720aec181073e2ab40ae82ac886f18341c8c049156a0e4421b844f155a1cdc24a8660889f0e44223c0210ce110de3228391809210dc55a8021155a26ac04083910c62189c4a6862487230e441c38442872319a4294822515561974227839100c20a7c223824688870eb4249841b130608e41128652886f01245568ab50042193c31189010936117c55f864287fb067c46b43c388ee10f4480864e877f26e423e42ad827a2a0c4fb402180422704309428b886e116a11bc9810785058605b82c48043048c01086150042048c1e982ad00ae198c32380490cf20a8c1fe852282170efc16140218042186c1e982ad00421a1433382a30092015c29383fd0c9900860b0861902160584010834315922a54306416182160ab4024805705160a8c11b81610a4a0ff605b83c5858a0efe22c834b883626c20b0c10b00ae0ab414582a302c208de09d82370c950a2e32181610cc908de1a18237145505861a18ac882170f4c08580490c3d042e1e9861f07a6015c32889c914da14aa064c167077100860108081055a0324024810b0c3601241fe861102c2183a085c10b0193008404082ad06960ff4064865b0cce149c14584a481930ff422181610a3e196405b8343077e12bc22f821301910efe4be83c5152e18920b0c38b094a114c257897d082e0efc0ba834302c218b2221c3fd0a42194c33280b707160d0c4c282c48697008404083d3055a197c335852b094a0a7c145c0b713510086145802100922b12145c3d3055a0084145834a87fb0a8c250428b92720124557861905be1844303861b0c1e0e344be8343045212a423a82c105162b321a5c0210217012456840ff8276185204dc2a3054e156a010cad301fe04ec09e802102f6181a010c2ad07a603fc09d8aaf15a604f403682b70c322b5447b885b119e219422180070106026c0948013004a00b408583fd11f6031c10e834b10fa23c401d802095ab015413c48f78c320adc0148023005608741ab861b042623da569c0ff02762b461e9861e959b0b7c19749299446))) (q (ReplayFast.packedGroup 6 0x14fe20b8719090e265436944d3867e2a72243c487102214fa243c4170e320b8c37e80b7013b0ebc04e849a88bb04ac1048362882f0f4c20b870f0e2e0b8c37e82130e36213c1c48345123e0d7424382a70dc5107e16e8a63147e201a20bc71707a61ab42ce871b082e1b4c22e86f101120b8c37e82130b3a28c404a8707016a107a22ec2e30dfa0a8c4ed8a310e0d105e17186fd04261c6c26982e30dfa213c161845d08ae0f844828363031a105c163826b0dc5134e356859d05c61bf414e82a313f21bc2243c71b05c61bf423e8487120a117c4d282c9147202dc269853e912b0a9c4ef484f82be213a0bcc06102f111ee23d890290fb0e3443ac2a313bd21964e48a34909f1c6c17186fd109e0a7415382a310ca1b8a427c71b0d3225f425584af087a117c427853f02ce240438c487392ce124a269c17509a604f4356486d864e0322427c2e302c21bf2408c04b0b391b064278a0e82ab0e7c547813d030205521adc99907550b8e408818d07ae1c6438b881107aa1c6c43686c110e60be4383838112620624249835b08ca10ac17148738e2e28f4387481190da1b041eb871910221c5a436c3d70e321c5c52489f10256042430c48658de21fa6356899b0b390fe60da87e886c30f0448e836085c7067c4e581e1133a0b8c1fc847388e60fba42dc34507120efa427ca3f05e11fa616e83008f9b1fa447247c38f861f141a387ca8f870d0c1a287c28f931f243e783410f991a0634087ea894b21d442780710ff1111e0fd821c856312940e5802f0562111a429c34d128504361a1810d13990efe1df835c8c630d143184665845a1992260c345141213041814851855e08c422a484d84a6029a423c1a1033e1dca3e9c0710fa521161a18acc9023083c4f8480b84220d72403c1a305e11fa63a381bb101518c616e86308cb3196443847d586820d722a6c1bf03d10fa607e833c83e3072419e40a181422a220a9c37906e2054a04fc1f1013e0fa22a3c54702f615323c6c35306b2080419e4767922e0cda1ffc2e905f50cd6187831306f90b2e1758335062d020e12882ca808b01141ff80828e8f1d1c40381b911b51d1e0da81b7102118f60bd872884ab0954126837c857b0af431e43eb87d61d9a39bc9010e8d0a1e11482868e57211c3f6468782e602a40b64685837206d44044451845a29a2143c1c108a20a1a340c86d00e2211216ac399131907d6084804303d501f60f581e914be07d40e981eb13f2022404a807d014a0b5233ec67d0dad107e4e4841e8cfb068c36244138196037a17ac46505e90fb619f8958803b0fb400e409b8136104c2b3467185d60ce2238c12b08e10f0e46e83c311b519be4b789628cd707245004669833a281a242c0ab0909199e11881cc8ccb09a411f443b9236088c21d466386860cba32fc15b091d19761a28389123d148e0fb81b084930db412443f18a460d8a1eec3dd07e119663f98071109519563f4807110850236054816b0119194e021821a8ca3008c015821a8a27179c05b85128c9714e429a82a70a8906ce0fe81b285f30b9c17c464583920a6a03cc07900d901fe033807e87c70f8c48d464386f60dd41304633841e067c318c35d137a0bc2317c0e10c5b0e8c1758316898311b4256447188e21302314ca2f0659158e157893e8873119c21c891a824f0cd4093456185d20ce2217c41b085d157e175895887bf0e2c1ef84168ab7022453040d981b20c0a295c84d10e61fd2294c1bf066d149e19a81ce848b088c1224525836e2372144c2a30511148e4cb83aa8a430de41b8815689832b340798102897f256407e8a7c806b00d400e44bd838a0a52014c02900560d5a25cc9e31029129614a829b128202ac01744a1804a285a051c0a312e912561558978890b02c40b742bd82f618820fcc1f905790a861508ab688d7046c0908338814f029c0354469814e01a2092c125020102b60ab8153015a01aa229cabb0535113e10181ac888f021c14b4443816e10de10682c88843227444a819110e1026e04d856105521572209c56307f70a7c2af43eb82f61caa1e8c0270056031a1e2c0a5057901f603e809487870edc45042d1841a0b421c8c2a312590c7610686c285a3067446d42c181fa041a15ac21d03d50ab61a1891e8337066c4bb42a582f60622150c3a1062d097642987d503722142057c263015e097202fc05500bd085616f89ca829b03cc0a6417781120a6a0a6c1bf066504d60128023031503fe16f832c819b0aa407f405f80be04ec30c814d00be04f409d8135019a05dc16f86110c0e089410a417782ee017a141c061109508561c3831c829b053402f419b93162b3202fc0cd1572066c02f82150d0a25ec333421585060854340428388d6060c3354215943e24c20cdc64b00be19343288183868628340c68a9881ff08a449140cd81fe033409d861c82ef0dec010808912ca05761688094829b04ec30641238682284a088c2ab133503fe06680fe821b119451640ff8cfe193c55c814c819b0f5c0104085830602140b7405f87aa0086010810d0042048c07f80210246185402b805f019a008409181110c2a198c32389490cf1044602f80cd0042048c323815d0cf1017e01081230c2a015c02f40cd819a008608880210276184a088c021022204ec30c4111856a0ab40108215033604f409d81110c22) (q (ReplayFast.packedGroup 6 0x294437c42e187aa044a124c2df042a082c0a686b482af055c2a08531156614e20abc0610dca1adc53a86dc80eb0be4170805100ea055a0bcc3d50df101d621383af093610142488445084a0d9c38486950a761b7c0308179031e01d40c98249037227c21b3c3af092611d423282df042a1234237814d06cd123602f860886cf1adc1b3853102f202dc35d414d820e05340f4446f8d360d3c345436787aa0172170c05105c5065e0cb82e105e10d3e525810882af01440ab805a8473144405b85e482af01442ba8051074e0be42ce83af092611942cc821502ae164c13f897314ad055e1d7849905f2167c2cc83d5069e168a089c70d0d2a0a94384405d8d861a2c15286c680a3017417c8049079e01442dd85b50b72082c1b389b680bb197c02e811302ae0084310838700ba044c0ab80210c76015c31a820b05f218e202ec11300ba0be41d7849b08be08e43ad8549016e0b2417c82130ec108e602e83af0936117c24984650472044c2a589cd0efa238211cc05702af01742dd82f90b72044c32f85090dc616dc2d283af070e126c486840508be055a089c05d00b2197c17c83af0926124448281130ebe1ca43b0838707aa1232089c65f13921d543ab83d5094d017609c805308de0e9c1d784930936101422f841b00a6016409d82f90742044c2f285cf0a2208e4110805d06f9044e20d846500b2014c09d865f0742143453b89b1047208841be849500ba142c089850e80bb058405b829d00e6017447b449580b2014c32f85c10bc6044e08984948a1b17442e6850d0ac62732237c3af0926106c17c865f00b2155c23785f10b5217cc15283d50bed155e1b383870472169a237c3a702720be432f80590aae0f54237455787aa12522a5c75d0eaa152c3a380b70f861d3a09cc05302710dae3c8873106d6155a2b1c0b702af0b240dd807682730ebc249841b0cbe0be409c80590bb2106c0ab89830b9a169c286836b816e05e20abc9c90b9504e61b581570ac60e8c09c80e102b602b22b1c5790ac6015c1d484930c6a259c31b415782ae0dac2e482f90b8e017c2e187950c560a941ea86788b93015c2e3c36b0b0e16240ab8577054a0f542c645c385f219ca0abc13b074603840ad89f702ae05fc0354563870a0e1c393436b86d620e2253c759054a1c92246c63d12ee1d8a1b5c3d500b20be4029836a88df0eac237848d121a174c0d185c6891b129c2e484870bad11be2f885c5090e17421b5c65f059e0eac249848d08de0daa246c7951392174a1b5c3ab0922109424c83e1092611941b5848d0b8626ec1a185f6891b0eac253890d033e17221b5c5f10b5a171428a86010bba272c0bd836b0919044e11882af0ac6044c4f648f78502244a24ac3a102760f6452b8231055612541be84691226239e16981ea88df04240f5812b08dd23960cf8770918f1a1c53d4803918e200c0db88be9073041c084812f020111ce0ea883908e6007a470c1a1033e1d3246cc75902f61c9246ac8b300f301e442e424980c20924246447b8dfe150437280b7058a11ec14e89f90de50a961a182a4914f0b8c4c9871491271ef43dc87c1068e0a923d5ca0305c51e563ca89fb0f5517662e789830bb10f8e0d183e291170d0c3dd486d811621b414c837b090921b6045829a90d70e1c53748418706210242fc60900be1852427c0210c1121061c283870e751f663ec86f28eff06743bf4497804e04ca136c13d153d031613684968057009c01580c4857708b413340238046009c15d4821845e0df20bec17d02fe00ba0aec15d13f1129e2488905092611d44228a2712ed0986155826082270a04234811287bf01841ef4351894e0b8a1a7c34308e107f61a78351005d01961a7806503fa250a055c13d015605ba409ca3b02b120460978131005d203645588af036a229222ec45d03d5195632a886a8fdf0224547447b853e11ea3f4c687011d1f3607987c9825604123e1ca49059111c61f0847106bd1df60f581e90212010c52d474794ee28d23a0c8e111b20a1442f471b81fa29f41f4455b8ab605da0aec08902b913c61bd8176879f058c48c41f183e205ac3224207840e13c20f8c1c903e20cec17583ce811b11543358377039207c404682988e330d342af4717836e222a091c2e502451b0615388b08d0b068416e86c086b70e0c1a0835a88df08241f8417187ea0ddc22a40b181fa25b40b88379027a02c423789588a4b08bc0474097812e204c29288e6812f025c342880c8dd709c41cb886c83af075c1ae432d955e0cb4375466783fa199c48a470f8022005c41042cf870a0b3a293c57505821642100c2010a4d1c1e3b781a10ef916fe011802b0439101e20385be865b1c0c15486dc83af075c19640f5924203d422a4009926e253c5584007800e002442042618462098237ec32911651bc6021821c8d131f0c3e4456181fa1582217c91b085e06f201bc17b0d11000601b800081ef221c07b88928dc702dc2db46ad84a624f44bc463d8c7a1d8a167c38707021d02052c0a5059d111e02184468107080c041448980861222093c201024d0cf61c28a70819b0e2c0664205866e0cf410289fc8cdf1d1c3e688d48a7f1fbc4534487834619ba20bca8108b2116c232843d1486272a171c2e30e2d087e0c9821e85c7105c17184870da614fc11182250dc61bc41ec82af0fd1) (ReplayFast.packedGroup 6 0x14fc06989e10fe1032e06588a281ab068453289ce81a7219c0da87ec81971fcc0db88a8813f083c0ce81a5085d01f653983aa800b01f4065809f000a0f3c2d2409f80fa0014023858e80fb01f404f80d3000a0f3c2dd40d3800a012404fc2e300fb001402680cb070e0eac2488905013e01f2065c0470009027e2cf899307aa168a001c95101fe251c08a800280fb0e1c2cf85970426087c1f840758fd205ca028c3431375007e1738450800b001400f85ad00a6014202ec45d021101460028699003f0014028801f0aed0146002805d00a2007c2d5846f0b5d0176002801f0b1d00e631189b10c4d007e02980050c0e001401c801f05f20f54084812b0d3611bc4b88748807300141d78493074e05a402a803905de0424140812b1166220407388850196034c20683e501be0d6c34d403988ea119434a82df029a1a34403868a803f001434a83af09260b7c2884005807200141c383a90922241400f805102fe17f41c383a90936117c28a8a510bd100e6029801f800a0b8a006c1a1047900161c38005001a01441d4849908da0f8400f807d0b12161417287d50682017401c401f803e003403a82fc80fb01640064039943615f2006c0050aea001400f82f9091900160298005001a186c152861e801b00e4002c38707521244482801f05f2001400687ab148e1c7a006c46f114d00161d3816905f20424095838707521274214849b08be12641f0846d05de0f5402a82811166220407387f3110a032c069840d07ca0e1c002846f13ae0d7a002c00509aa150437f8711001a02dc0b080d9032a027c164407984261f5201cc3d50155007e00f807d0072160a00fc03900f2014400f8893054a11bc3dd401f80f2014401c801f046a0e9c194807d07aa0a04061823910fd01f602980798072044c38489010936117c29d8a5102f101760da83008073089c00fc01f0072191c00f80390afa017c31a40398072007c02889010926124424d8475120a117c02e85530f260b943a9813b153e1e640a6876d08860f543c7405d920212641f0846d092611d42328387121a147410a876f07f21dca00fc03900a20e1c1d484930932124423a83e1120a007c02b85b90be617bc09d8a9f0faa17dc10983d50bc9007e1c3801f00a2015c1d4849308ca2734332849b08be101424c83e108da01741fc851312c2179a02ec5eb0ac6145a01cc03910be15d201cc54b003e0e1c1d4849b08be00e4170853b06ce1c2201cc3870752126c22f849308ea119428e8665042a1b0c35d82130a62257c35d401f8072007c39e807d13f61cc201cc039003e017402985dc80bb01f400f8039027221041d48491120a21cc3c4879b06d61e841ea89e50f4500e6171801f80fa007c01c813910820ea4249841b00f2152402e4079807204e442083a9092611d420d801f00fa01744c1873f0e760d6c3e68ab08073007c03e83a704fa05a44598039064601e4312869b075e126423681230d2d01e61d3827d11660c8c17780790e7e11bc39d4079874e09f444088b30212039c44280cb01a610341f280df01b60b941a4833c80bb1cb439789270e6500e61d7849308ca01f400f868d139e259c39c401f8072007c09c805d1202126c202849907c211b4249841b070e260c32d86570a3e0b941ad83410faa064c18081b900ed017602e82fd0072007c09c805d00a62404249841b13ba03ac08180f31306177c00485da80eb2774075810880bb007c09c803912021264236838700fa0e9c13e83290416017403a8ac111a901d61d386fd065201d202ec05d0efe237a03ac883021211cc07280cb1121017646f819d0e0e048c3bc401f80fa0e9c13e8169116601d41918901093211b400f84a70c2d007e03e83a704fa05a4459807506460bbc01c8881074e05a4480849b08be12641f08493083609f402e81d5105a007c1ee80d480bb01e41ea805d083a0d8c3704079874e05a413e815700da212a03ac07d074e09f40b488b300ea0ca201cc38700fa0e9c13e82490272125423d80610a1e01e407580e9007219342aa86488073040c079806d107a210c41f87db0196043c0d38039081a103c1f2842301ba0024096424980fa0924306455585ca0d045388640849301f41d3816904fa22cc12483230daa11bc368424980fa0e9c0b48901092611d4232838704920e9c13e85530a1e1e122a5c901092611d4232838704921b3a2a4c9830c49147616f814c823b0474071450d868211c224ac78b0f0e00241ad87cd0c8111ee2aa855900120d6c3e6851c81b30b941a480d880fb01f423d850d00ea21041d4849908da125434781230d35144623a84650d2a08540a6868a88f701f424a80750d2d01f624a851100fa11ec03a88410752126423684a6892b015c24a451188f6125402b86188a1f01b4141447b80fa01d442083a9092a143402b836305ca126c22f849908da048c19e86af0f560f5423d436388de1b9203ec07510820ea424c83e10922125402b89050e221aac453807d0d7e083c1b1821f07aa1bea286c4950a17015c17144a78c1e048c30d4495894e125403a8841075212642c2858908da048c2bf44a78b0e125602c80750b3a12362cf859b08df00243e6835a87f30d041fc87d482ff17f42fc89e507aa1802055c84f0ae902960bf80aa80830104052438f80261c3a158c2310561048e1c7812286cf)))) (q (q (ReplayFast.packedGroup 6 0x26604c809a806b00ec32f80050582016404c803481370e9c19440998cbe024201dc65f007502461ff8004811f0b74181403b80020f54029803b0af1010e0ad83d5000100ee02989190aee0e1c2c481630756141424d845f14a21602016c0b70bd9006e0b2858a800301340b2802d000a00043b2803b009a0594016800500021f3c3a587cb0d121f1452382e5095211d4341831f00350006029802d000a01340b28605005a001402681650002010c0bd85b080030bf40004043809a00b40b2803b01d60424002868900860e241df8209041e07ac31f4043800a19ea01dc2f9000100b61ff8000803704ec463812f0205001e02183668003014c026816500020ca4003800506a61a2440c8001009a059400380050d120d4c19488e3000a1a241a981b7037623b424f88f8800f01340a0816500020dac00380e511fe0ca408288ff011e006c04b813702da0af4401401b835a00b40714007809a0594000832901da0dac0b180a105820ca4047809105ae0b4c02c8329012e263c0c3827d064627540d6825710ee0cf404d8887105e232c46981ed000e00ec04c811900350286194808f0122028416980968143028401381ac814304cc01681ac812312e40bf81f70ca5023e47381e9122e12e202fc05f0ced00060298059000100e609d82eb13a6256407e81310d0e07f2014c10901ca0b2a000c001030e01340b2833900520dac01c82d311a100e6047804d02ca058c1b58029014200040a08039030e0ce440182ff01720c3c18680ed067a04bc08086030c0a0d0c07b408f800215e201cc1870672037c1d0880303520bac05c837d0462096412d80910af20b6408481070166010c1f94001827601340b2816300520dac000803901520b4c1d08301097209840d481d3015e05bc04781e90ca102be0f48136815301340b28029014202bc0728142807309f40684001809a058c09d8165014200a41b5817f012e02e413e81a9049a0c4419a82eb01da05fc13e813b060205e401c81eb05ae08e4000403982fe025c128811f007e062c05489a703ca08e4471820b0071037e13e88d08143016405040d1922212e2050c04d02820014175816500520dac0b180b901a205d419c816f02da0c0405780fd05a612e4488831304c2028442e881510fe01c428240d1809a05940b18029000a0bac0a0836b01be03440c388d081a30014175804d02c600a40b2836b0282034406fc2d301710346002830105d602e415f82d9102a2174007887e817305fc04b825504f902be0a0816302ca03b40578121017212e40bf848b091203f434340b9844e09f2057c2eb0542256405740358b6a0b842dc4029809a058c1b5803502ca03ac0748059028209f40148187067208d41698160805309f40a08301046a02e41d0802906ee099c24282ab063500a61d0837d14b208c4014831a81730504180827d07420bac4e9837d14b208c419f831b11ce194406f80b901a2051c2bb40d18b1a16242bb857b0292055a01ac04d02ca058c1b580eb01d2016401a40398ade15c41a18572806b050401c818706720adc182830906160df401a81090b1500d60c38339056e00140688005030e0ce415b81d5138a08cc08481eb05b2096c01a4039828200e40a181090cfe193c06a86768287274c2c54039800a274c01c8142826f04d41aa821a81a3199c19b403983d60b640ea80050602271400289d3006b0ebc24884250926106c28287e1032a195401a83ef0072103c1c381a701a221a409b819102950dae026816507b104e609c823911b50d9e2358132856f0adc45e436382f61c8a1adca5b03d10d560168a54809b014c026434986921e745124315864a0c5204dc82f1196076445f404d809a026a1a4c7a7142a1e8a19ec805118206ec46643398c7a0fac43288d8847308e419c8796823b03c408e80ee867306740d087808473067c0d087748287160c2bd87470af9026e48c809b030e101c44e409b80b2026c16b809b07ae277404d818705a607ac11c8143064718f41f585b505c31d1c2d94239864609f20abc20f077d050e340850881b30ca4468409b85c2050c09d809b107102be016849681370b840a1837b06ea0de409d8059020e042407d813101b20ce406186590a8e061c1ba837b02ae08e405780d30136271410b4239835e113c321415782ae08e219cc0690b7e268a11cc2391001036613c833901b20cf41a482b9093e099a1a4c1e5122e034a19ec15703d50366140821701a6036419283550ecd0ce603485bf04f20c8e12b80d28637023c4ba430188d211e40b742b7900206dc462409b856e026c46742e1923215e2168c34111150a96229829684bb0a0437e4249833e06843b54001901222fc43d888d0416000211cc8c9037622f211ac30504a906e6142880e82c306e40b081b70376230a0dcc8bb0ff606e445c417982f21f72113c3a105d6095418d421f842e05fa105c87b101201c442a4195903a1f4c413417f91be23cc0dd881482f321640dd885482c31ff40da87fe81b3085c06c40dd82c21594107854e8173097406e80b90fad058610682130aa1055e2df84470812250a09cc77b0f061e9416887b4825b1e3419c411390fe2054038885c81bf037c089411583ee1bc2089c7e70fc606d43f240df81be06ec0dc888881bf1c5c44740dd837606dc42b40d9915e1fdc0dd88a481a7) (q (ReplayFast.packedGroup 6 0x28242a040518a7a079402883d30a8907962a183fd021f01d429d405183ca05d40b5817b05c614bc2968051021e04f423f847d135a14f20f2c20f03aa216c29e832505f214ec0cf83d7042e23720ecc0a10a3500e609e803883af029c426824e81ff02241a1884501fe03cc0df81d389e205ca080c34302010736000869a82a7000434740cb84d6032a07ac153150d017e03a870900be1b940e486d51206124c20d8a0e80bf1c2407a86ff03921b540d083af0926119420d8a77139e017c1a886c281eb07340e486d50e120ebc24d845f0926106c3a386c3148a068411080f500bd07360e486d50e120ebc24984750e8e1b0c17182df029a186a0e4c0550b3d05ae0ba817b0a5a04dc297414985c6052416f82e50a760be429e41498a5e001409e8931092611d4171814902ea05b407986630a8105264988491120a0e0417189770a8101f61c1807d0605049600086cc823705ac092410185be07ac10481488163022407e80b08043006c01040bf80021682050c10707fe295c084811b014202541ff8089020102f61b882fa814307ac05080bf017a050a050c0a1005a07aa081c46b020502c605889fe83670e3415182ac835f000438941a7854e097a0cac00105c5064619f818882c300145468008821f057c53340db821e036a011c26304ca08c401140ed92da0de41f440e7839219ac16681e681970e5c1dc40ad81f6041a051c0a302dd00b61e8893a803b00c41d3827f01ce22143f9814501960bfc4518881105a00740ea81d9005900c6073814501da032c17f82c7110a02b411f88a3110220b411c81d50fe600762098031003a1052065c0ed035e032a076c0e704fe0ec407740e781da03840738161031728140a14161835e2032073c0e7021103b60c5816101c206140768614831703841e9818a82c303840c2827902c2032a0c5c27f0df9061602a857482f307ec1ac4165958619b2056c3730159042e151810a82c70e2426041618366148c0f1412d85d204b20adc3e705c502ee07380ba82af0b0c4bf8a2882a72884257414b868a1efa0a4c54d0c51051e0cf80ae82870d6c10b4141814e0a9209dc1a10d6902b61bd80ac8273088c4db4137827a255a08ec11d00f104ce48a81e8823b104409140ed81da211c08e81a1033e09243bb8769025f084c090c2a70cb903b600080ec81770e7c05d411d85de067c3834105827a06044ab40f784e60b52076c6130c3e186c30b82130c61030651182e2817706044fb40a185b207aa007c11d01d203b400080a1057e00141d3811f02d2003c05d82d913860302007c09510e211a43f9800f10950306060881101f60412076c0ed01ed047647380a081ef000408e40a180020bbc1d380e9000a047c07b805502d209741ec8a05014103de08e80ed80aa03a200dc01b01ee0ddc076411f808e03a208ec3af09262724306401b8112006a08ac22f022904664d886da822b0acc25e40f7839205da076c1c907ea19ac044886d040d03a600085270009039619f855e811b07241f4871b06ee023206fc00101be038e03a859881bf037c000859281bf0004293859d07b6085206cc2a9050d03560d1823a8173000430d408d83e20232048c38b112902161a181d680eb0be404283ff0172024441c82fd030201d4084408587fe0214068c001015502e6529808587aa02141ff800110721822042c0850172024406882fd05b20b5c08480eb1345034617e8095020e04240b5807581d601d205cc091027a0ffc000861f075e1244482849308ea186454f8616815f26ec55e833f0a5102a64b9804f04fd02660008594810b024400083ff0b3a16442cd83af0926124423a8905010a2a2c07980090b3d02162ce85a30b2209b42cd407585f60bf4073815280bf1f6436a404989320f84249842b0091013600085908093119c4058043837e0cfc4b54039902605ba01ac1c10c5100b610b88ac80370724322829906ee0f1c1fa40018cbe00041e9802d00a6006a016c001009227b4000804d009200b409d823114ba0abc23483d500b223da00dc01b005a00040268035013200e402c83d505f2010a026c3cf0059012602980010092006c02c83d501320be401a80af03d204240f581c50de1012600d8001073600b409d803500b208cc1be82eb05ce17d42ff80d50ba900b605483d30059010e52b80428037197c00d402d82ca013200dc01b07a6000200dc65f00a6000401680d1015204ec00d809900920bb452e823114ad012642880fd00e900b60688001015204ec0168049010a017c502810700ae0f54063809504f6061406c818f0171017e054802d01a200d406f805e805b00d406f80a901320f3c00083d501a217fc2fd85b10c0614642f085f5068200b40308471080601ca06fc05301520b0404c40d180a602a448c8099016702cc08440a980a602a205cc32904fe21fa059c0eb05f9006e029801a8087085c14081388037006c48c801b00860136247804c815f09dc10b813880870f4c054401b82c6006c0b2804300b20a0410f401b81d6042400d40a9806a16f200dc0530035026601a858a803700d400d403b839a0cea01ac03b0cbe00040028099006a28141ea80a190a6071c15a409b81ca042204cc09b0cbe026408e409b8132197c00083d502c6016404d83a7050205fc08a84b8813700ec32f810311fe03b201ac0530069) (ReplayFast.packedGroup 6 0x23408d401380021322008c011008e005c009844d007e0a340ea8009005e01d406f84f501621372008c42b002200fa004c009005e065451b8950801300bc004807509f500260178a37001200bc0028015096a007c038895b09a613fa00fc02f000a002400a84b50746004c00b84fd0a060b9c4988493089a138409e8991017e13dc146828f09da007c27940bf805e08c441084f313f613b200ac017002a031a004c0c5017e12d4031849308ea10ac017801501da002426183d509f2254c25b80a109cd03b600b80150a02031e1728332818b02fc25a802f002a13ec00484fc817f000417c84d08023005c00881de810f004c00b8086815b0f04504833f0ce212d2053c0fd0205021e265828d099d01c60178017002a0cc44984063875e00ba023c001097500be0178001096500fe00084ca805f02fc1eb80010976046c3be802f002e004441583b3106d00be01782c103a100be01780890162025402383d101120e3c00980150022207c07c806301120e3c21f803e80c7022404a81c5007e10640f5403f8112025414b837b021200fc0b7402f805e271441c402f87a605ac017809509c2136c1c780130022031410881cb0432208a017c16b01da00bc50280ad056100be5028087002e004400a802f06ee0a441498829106a081419b80fb106207f40bc883300e2029c063881b104a090c03140718022005c0b3882a805f011c0438141018e005c00880ad005e072c40d88250fa201c4258411b8002131a076c0ed01121384062c4df018a138a076c01709d213ac273898909ca022426d40c5802e004400a843503b902fe00084d6806703a402a800b80162194092400b90ca002a00cc6a10c1602c435c400b801e031420b819f041a0ebc46b80bf0926126424d824108ca10ac218845f032e076c0f081bd086e07cc0198019085a002a075c94d01d623f2062c0010d6902fe000800f000a03a408a80bf018a1a8435b80b10d7225340f280eb810206fc07640c5884e0eac2488905000a1d1c36486a30d1a2a1c36c87190189033e00086a2818b00141d3886b03b208443a383f10256274c35140bf8c1a1d1c30540bb86ba033c161409f8e121b7c367809f0d7902ce116823f04d22a541ec804d80aa013416083d3014b00e40028055017d022e07485a080b300043854039818a02cc0fb81f5074a08b401c8109107229fc1768059066a06a40ac813102f901660fa80b3107229fc1768109020e03e401c83a5057602942198097060e03ac290403983ea20e40fb89d100aa016405981f500720bb40838665152a07d4116823f04a6022c0aa83d8811727ac08d8a66807307dc4e880b303ea0e940a8814f007227640b6897303ae095c17683190402022c093405980aa2a540fa80bb00b2295c06f85a0817725cc12986ad074a07dc4f58821016607d417681070212046c0758a66816702cc54a81f50cca0bf441c810901760f620fbc1f5027a20e20fac001058201542c84025804a242206ac80706d20352096c00103b1043e109810e82070ba4081812c83a702240e941f180021b42018c3a705aa057c193803082d300040b441e783e228220f2c38513e9076602f871c83470f7c1b6824682430b944d9411582421bec0f382e30dfe04540d181e481cb264c52380e505c504560fb81d90dfe0d3c309408b822a2a3c545808b01f207d401741f78e061bfc30981e705c6165c05081010df107b6192862e83cb0be437c412185fe079438181210e022934248890503da1a4c523897d067e0a740b58613000a03f42b084bf12b21be41aa837701d2003c4b2803a83db0bfc09081e50e02293424984750e0607b417181e783ce05aa0f6c2e5068e0cbc0c480f3130e05aa090c1e50e060bfc37f81f713ca2824349816b03da04f41718a9f08ea11fc0c6812083ef079438186ff03ee07c437c41f7895a0f84254847503ca1c0c37f834505fe184c17b82e305ca0cbc3e6812083e30b741a284a9095612b4232846107c2227c4f381b506b907b63098175026e1a9a0f2c6ff0d4e07940f3c2c10c25079617183d302c21c020ecc3d30e01068e35d81a306861c0c1e982df0d761c041ed89ca83470b7c3194171913e118c48289e482d700043534149868a2a62090c92906bd043e1a181a680cb0004028c05100ca0792028c0510a7600d60a4803480cb0f4c01ac5410a8a00d408785390426048429e8395064a05ac29a864b07160dbc48f82e3067e0bac03281ab062905ae01a8a9502d5048601a816b152a15142a0810f0a72084c0908534821f0f5c01ac543006a043a0b5c1d90a7600d42a1853302e214c40d18541041e05ac10b83c282d705ac0ecc17100a314c42a082f900a2146a0b8c1e50a66076429d81e70a82151456489db067e0d0c14e82a305c605c429b41e58a8600d429d81d983b2141a0b5c53b006a0f5c2a14149806a0f4c2a14035874e05242a0816b0a8a00d428d81050a5d00d61d38005001e00d4298416b874e05aa01ac0350a8a05ae28d816b0a5d00d62a1803507fa14f201ac543006a14dc29785070a36022454780b1000900d61ea85390422150c01a81e50a5e157c28d4035867e0d3417182df0069079e1eb85388293150c0a4854503cb0f5451a82e308ea02ac23289cd05be05340cf8530829305242a1416b8a8605ac0c48931067e12442af89050a7a))) (q (q (ReplayFast.packedGroup 6 0x33c00f800300220004171800100160ebc249847501fe1b62001c099019e007c09e800b075e124c23a844d08ca007400984ef0f460b7c4e681c1135e0664079800302e608ac54d4013875e12641f084930026014c369401d819e007400fc2c1002d00761d7849300360bd40d0846505e6239417a401b874e04b41d7849907c2017400b4019852a004200bc00105de003c1d784930836182400c8575002e002c30f860d0c36002430b801b1596004200dc13d0222008200cc0170016187c2ba860d0c1200cc30980ab075e04f43a382890022006c30540178002061200ac0010da9004e23a846505be02144e6400f8002004c01980e9074e005408f800f003224c4249841b003a06843348acb002e004200ec0150d1a0e9c009811f003200540078169001605ec01f86b511320d5409a805f0436083c45040198026003c00a800b0032219439a401980160e1c36384870db10056074804b0026003c00f860b003e004c00a801d12621244222800f01d20014059868b006a1adc0668018803f004c00a801d1262124c232849907c210ac0cf89cb05b6001405781c8802b0054009401d8026003c00e83af0926126421583e1000a1acc30f803b0d8e07241bc8146803b004c074803302ba1aca00bc3d502d2228c13e8111030e0d8c44c401587aa00ca009c0010d2a00540568013002e02cc025866d0cea059404e4017802a02b41d380010026012c036816904fe1b7c1418050802b0f540008615000216640008695002602cc1678001000a0054000817b0e1900561d58491120a1aa436f80b10e1a0044154892e802700041d3800b000a1b3c04586150d5202c400980110696124a009c9310e6d00460008013002e030400880150dda0e5419080c880271bbc00f801d0025007e04786db00221bcc097801e803b0f4c00840178182023c36d8011003a1a4413a8273022a1b2c07a80168183004400f808f003a1a440288011057e0f4c062408f8022005c00880150dda1bac008805107ae045405b80150dda1bcc109801d0d220eec16484570c2224143528a4701ca029c060401d8002007400a86ed0de60cac008832702be045c1e986ef06a60d0445b401d802a004400086ed05ee0b8a00ac001018e1a4400883d300261bcc00a833f068a0d0c37781ed05c50056063869100221bcc17780150dde0c941eb811515921b2c07b801c802b0044379801507a6004c16e808f01ae06340b1408f818e1a4400886f302be0f4c00981e700220e640654015818e1a4400886f302be0e641e98013002a1bbc1c4834506be120423e8461120a023c4d280d7019705d44fb86a4802b004437983d3002603841928015067e0d0c31682e2802b004437983d7022a0c940af8213002a22da063c0010c22000435280010de600441e9801302f60e340a280c70d72032c1eb80fd022a084401d837912b20cfc3e48360807703f40b688c706aa04a401d40cb8002031c35c86f300220f4c00982e305be0d0c31940c78582295a062c01302f61b6c19681a2817f0d0c171401d864a057c065801c805f05d40c84011802201d40178011017e0ebc249847508ca000417186ed05be08540a686b8817f0004308800105821a9205dc0010e1902b60a280e880fb01f41a383410f81021e3db82d10f7101f60a587bc80e3011c08a4049868611dc255819a8017002c000859f009201c400580010b3a16440b0859a80930e9c005804880e30be400580010b32002c00088650b290126000808b00fa15d2005c07500920f540058071010e0b04002407180ea0f54024800b00021aa2024c0ad00e20414000860d00e202b40c081050fde0f541d7849b08be12641f080490002293c33080bb0de502b60568001075e12641f0860900ba1aba056c00100ea02fa04fc0010d4101c603a800107aa02b404f87ef03020ebc24d845f09320f842498071018a1b5420d84651596273c3d840c58092272405d812480e300041ea80ad013e1fbc0c083af0936117c24c83e109260124038805f0177084c05d409f813e1aba05fc6a90d461d1c35040ad87aa034204fc3af09320f8435186a90e8e017435040878002185203ec1050b2101261ea808700920e7c005837100020bec3674049873e021c005839b073a000403e8049013e1c12024c37f010e0eb4249841b136200041bf8087015a0eb403e839f022a001402480190b2502b6043808d8002017a03ec39f010e00140468001073a0dfc1d48493083601f2043c39300021b5c0ec80bd010e1872046c37106e60fd41e68454810f0e4c1cd81af073a0004373870b083e1b143588a4900020e4c1cd81af073a1b9c1b880870882260a043c3e10a1a0d741f682e280fb260c08c40718f5e0d2c092403d80021b82004c34505ba05141d7807d1416052448781890932036c23683e10816279c54981ef007a0022010c0710aea00840738ab880e30be430a860d0c1e0f8c3054049833a0122004c00907ed018e0948178808f084c18e403f833e04ea017c0010c21007e1eb8114802f0f4c0094015912e111c457401380021bda008c0010de900260178a3500c6000425d811b00221244482844d001200bc0008013022a12cc05980b1099a03ac2674013801203f401783a70cca0f5426681d909b20e14056817502f604dc26240118022011c2268013002a000404340158012) (ReplayFast.packedGroup 6 0xd1445a8005088e108200fc06300021ba2001c02b005e00040098003009e000400f80ad01160294009852311520694364401f80c602b4045802f0b7e004c0fc80a5007a007c09286c10f3d007e009802b005e00040278002802700bc00081150026002405281f1003e004c0158073014a02b40078871016e008403f8568804306844b78193138d004e010802b005e018c009808700e6003c43880b700fe15b2010c06300260004451800903421b62009c0a5015a007c01780010026045200fc02f0012000436a811500e60294015802f015a022c007806310e202dc01088a300460684033856a8027024c0ab829d0546004c535801e8043245c01040238126008c15c82648057018c01780ad0116006c0078871031e2272013c1a51151003e057802f001e009c0a1400f914602bc031802b00e60294045804b03c6245c0e3800e809700bc0008070805702bc01783d1009600aa058c11504261c42057c02f1276268a056c7f30376228a054c1350945029e1e8893b02fd01ce03c80bd00e500de01b86b2801f0d4c0da800f11d5007600e8012806719bc11f8031840600cc0d540038062000a052c2c7000502861388002813f09bc00140998766000a049c3970005020e1ca800280ef0edc00140738772000a02ec3b50005016e1398002808b059c00140118006022c0008093000600440008091057e0eec045806f00b6057c04e8187026a005425180948023000c045815f000600040088037011623241db88ca8023000404c806f00b6024404e808b057e0eec00a816f012a0dec05a83d100220b241e2845908b6090420d840100e601dc041808f047a0174430817b0089017602e80028107000c04588c9117601761db808300b90276085868d011e21f204cc0030002022c049c16700a10246000802f0229023e0bd868c801f003c0d08348811b0ec4001408b800622b41d888ae811301bc02d408780021c0a042c15f0005020614e82a3007501f61c4838b007901e6193800280eb0a8c009406b8426055a00cc003072e0a741518267122e0062031c3d3000500860f48216803b00743a081bb0041017e00a816e80af015c1fd856680af0aa402b405d800606dc1da88e880b3024c061405785461572029c325000500be1eb8003805e000c02c404d80d614aa005c00b0031012648a81e3008704cc10b403b802a004201cc899036e226a01ac7eb03762262010c86311ea0a144774009952a014c01080570011008654a802080670964125866e804300bc001c0010005007e0098018803b205c0dc87de803704d41aa821c80230a5c00840178536004200ac0890021004e1188010800b0f2403140038026001400a83d50036013400b82c1032a028449980030272008200dc0130022006c00b8225002a0b040ca80a1136e000a00dc00503b200541ea811504260b040528021053e08a42a68a10802b0b040ca81d9003e006c08a8211002a00440e0801d014a2a84010401d803e0654008890b002d005600280151266004a00ac01d0042006c08a80150006007c0ec8035002e00cc21c403580360124009401d800a007c1608195037e070400880130ab60f2c50040158076007c0ec82c1032a005400b801b022a242c008801d137e2ac40df80f303a6004a00ec2c1032a076400d811508ea11fc03c401b87aa001200ac00503b20b040ca80a507aa008408e8114800b076400e8005002a006c001801d058204040ca4005803e006c00182c1000a017200dc1d905f2007401c8015014e00d40ca82e5068a007c00d802101b200440218441095a28a414e805f083a005a02fc95d037e083c314404388da048a00dc195006a0d1400f805f0022006c02181150cca005a02fc0350462017c0df81770025017e53c829d12ca004a021c2e5071204840e0822508ee2b1c22584828037004c00d81950142007c1088391002e02cc01081a700862a8200dcaa3003e006c01cc0a10025006e00d80170546276c001401b8426043c01080390366006a02ec20f002a26ec23e8905033e04340ca805d02ea291c00e813700350176107863306ca0efa026c04d015100be000802e80b3000400e40538002004a024c22f150900fe0bd809080770be401a40038006016201ac003035d00ce001867c805f000c30e402180061b9a00fc0030d89007600186b08037000c34e401780061b5a00ac0030e41004e00185a0800b000c39080bf03b1000e00280010006038a007c07d010d002e1178010801302cc304400580aa01d400180010d52002c0008003017600141608614800b000402f818305c5000e00b800505820ebc24c83e1092610ac23280010006067c4e582db015e1aba002c3af092611940008003042a0b8a001c0210036000c00b80b3011a007c00283af027a124c24c843d089a003c00480df00ae1b1c54787ef01020044238833f14820a7449586b6801f000c00f850b00361712001c00305de003a001c3af0926119420d800301aa004c0018015003a008600d809e803b005c1d78493089a006c09e813701fa25b40ba808103120cfc19d81bf051a004405880de802b004c005801700360b043a8401380360ebc00580030e8e10f400086a1027a0b8c02f86c700130e0402440038006006c3b9874d00161ddc004876f07020ebc21e8017027a01243b88137005e157a001c0150132)) (q (ReplayFast.packedGroup 5 0x24003801300da00bc48a801901ba00cc031802f00260024005805711e1006600c80030026044a00fc01d001200bc00980490cdd007600380090026003c03680190006018c017801b0b7e010c02a823f056e0dec29289750226151a00cc003005e004c00780a680070264001400d80a60034009c05d000500360018045001a000400c802f00c6001c05483d1094207ac02c8013003a0d5c00f8379014620e200fc0030106026c18b401d90de020c175871b027e0df40d580310039004e0018083039e00a4083400f808a000a006c003005e0034022802c801b0004479802f0c36084c3094007810a000a002c0030cde01dc04b400380060014070805301dd000e00180070fed000e006849f0006022c0dd800e801b000c00681b7001f0234452400d800602344554005800602340028003001a095c04f800f0b7e2032007c005000600340508068801b000c002807b00da0012003c08d00050016002807905f900160018001000e004c00680a1000a003c01e86e50dbe06840b88152801f00bc0098005000e000c00680a100fa000408a82a7001e04bc0d2843b048a06842248745095e2a1a007c00f0f721d0c109803e801f00040d080b112d100160098005005e04940038003001a028400086c903e204bc36a400d800201440178001022a0084009801f000a001c05b800f058a116420d802300d61cbc006874280471ccc00687448043007c0098007071a05ec04880b7001e08da00fc02f000a09e40014005800a000c02d8064800b000c02d8009000e00bc00283d10362034c001805b003300bc01640058006002400983bb000e1cac002808b01a606ec4c781b113421fd43fc8355077a00d2002c0090006001c291805b00260eec01785bf004a006c0bc81f9000a12941de804c8027018c0098007005e000c000870d0d3e0064028805b01421b6434286e880330b740438001016e006437480090db21c7c0d0821305e20a2c4af401980de09040d28061109220ec1e881b08027001c00080630e29001e029802f01220064109808b0002001c01780910efa004a00cc02f0122004c03180010b3e0734357871f071a05ec0f58209003621d44ef805f06f60202009c001042e011c045400781560bac00380f0801f01d400c400580721faa001c00300c602b4045802f0b7e004c0fc80a50a46000400288a91162003c3e381a50f59003e15386e4800b000c056808b014a004c291802f0f66009c3d4400380c602b4045802f0b7e004c0fc8073014a003c0008003000a00f443888b1003e0a9c08a401f80421eea002c0ad011602940098523000a009c00f4005815a022c01780a5001e) (ReplayFast.packedGroup 3 0x3001e0004028802f0012018c000800b0112000408a8007002600dc0ba806f002200140e1800d0e3d004e004808f0db100360378007000205d401b8005002204541098009022a0b2404e845906961b62002c05f002a0dec01d8017012a01040ff800d035a0012008c0b70229002e037800700c6002c054801b03d60024000811500c601c400886d90d8e02dc0ce88788017000400580190026062c4644019841207ac038400b80120004306800b000218540d0801311bd002e00080630172001c01781150426257c22b89050c0e187c4c9815a8013003c00e801f000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15641 : (runProg 6 (evenMask 217) (s15641,get4 s15641 0) p15641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h44 h52 h64 h66 h74 h84 h96 h100 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u74 (R u66 (R u65 Z63 65) 66) 74)
  have u70 := (R u74 (R u66 (R u65 Z66 65) 66) 74)
  have u82 := (R u74 (R u66 (R u65 Z69 65) 66) 74)
  have u98 := (R u74 (R u66 (R u65 Z70 65) 66) 74)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s15641 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6852 u44 44) u68 68),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z2019 71),Z3434,(R Z5053 u14 14)⟩,⟨⟨Z599,(R (R (R Z7527 u28 28) u44 44) u82 82),Z599,Z599⟩,(R Z2294 u100 100),Z3828,(R Z5309 u22 22)⟩,⟨(R (R Z1075 u69 69) u81 81),(R Z2634 u52 52),(R Z4711 u120 120),(R Z5401 u26 26)⟩,⟨Z1592,(R u57 Z3019 57),(R (R Z4930 u14 14) u22 22),Z5741⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z6926 u70 70),(R u7 Z317 7),(R u7 Z317 7)⟩,Z2083,Z3545,(R (R Z5208 u22 22) u29 29)⟩,⟨⟨(R u71 Z733 71),(R (R Z7743 u28 28) u98 98),(R u71 Z733 71),(R u71 Z733 71)⟩,Z2403,Z3868,(R (R Z5329 u26 26) u29 29)⟩,⟨(R u71 Z1165 71),Z2694,(R Z4776 u22 22),(R Z5417 u26 26)⟩,⟨(R u36 Z1726 36),(R u121 Z3058 121),(R (R Z4950 u14 14) u26 26),(R Z5783 u120 120)⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z7225 u52 52),(R u71 Z369 71),(R u71 Z369 71)⟩,Z2189,Z3712,(R Z5268 u22 22)⟩,⟨⟨Z799,(R Z7775 u98 98),Z799,Z799⟩,Z2463,(R Z4223 u22 22),(R Z5369 u26 26)⟩,⟨(R u74 Z1317 74),Z2826,(R (R Z4796 u26 26) u120 120),Z5480⟩,⟨Z1879,(R (R Z3233 u61 61) u64 64),(R Z5005 u14 14),(R Z5861 u120 120)⟩⟩,⟨⟨⟨Z503,(R Z7388 u44 44),Z503,Z503⟩,Z2238,Z3763,(R Z5285 u22 22)⟩,⟨⟨(R u84 Z952 84),(R (R Z7815 u52 52) u98 98),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u57 Z2515 57),(R (R Z4411 u29 29) u120 120),(R Z5385 u26 26)⟩,⟨Z1430,(R (R Z2902 u54 54) u64 64),Z4876,(R (R Z5574 u29 29) u120 120)⟩,⟨(R (R Z1950 u46 46) u54 54),Z3335,(R Z5027 u14 14),(R (R (R Z6802 u44 44) u68 68) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z6861 u52 52) u68 68) u98 98),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z2030,Z3446,(R (R (R Z5194 u22 22) u26 26) u29 29)⟩,⟨⟨Z635,(R Z7605 u98 98),Z635,Z635⟩,(R (R Z2318 u46 46) u61 61),Z3833,(R (R Z5313 u26 26) u29 29)⟩,⟨(R (R (R (R Z1128 u70 70) u82 82) u94 94) u118 118),Z2645,(R (R Z4737 u14 14) u29 29),(R (R Z5405 u26 26) u120 120)⟩,⟨(R Z1602 u96 96),(R u57 Z3029 57),(R (R (R Z4934 u14 14) u22 22) u120 120),Z5757⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6976 u70 70),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z2095 57),Z3619,(R Z5215 u22 22)⟩,⟨⟨(R u71 Z745 71),(R (R Z7750 u28 28) u44 44),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2413,Z3882,(R (R Z5334 u26 26) u29 29)⟩,⟨(R u71 Z1175 71),(R (R Z2713 u100 100) u120 120),(R Z4782 u22 22),(R Z5425 u29 29)⟩,⟨Z1808,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z4960 u14 14),(R Z5799 u120 120)⟩⟩,⟨⟨⟨(R u74 Z478 74),(R Z7250 u28 28),(R u74 Z478 74),(R u74 Z478 74)⟩,(R Z2213 u44 44),Z3722,(R Z5272 u22 22)⟩,⟨⟨(R Z810 u96 96),(R Z7787 u44 44),(R Z810 u96 96),(R Z810 u96 96)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z4271 u26 26),(R Z5373 u26 26)⟩,⟨Z1361,Z2838,(R Z4820 u29 29),Z5502⟩,⟨Z1905,(R u128 Z3246 128),(R Z5011 u14 14),Z5868⟩⟩,⟨⟨⟨(R (R Z540 u67 67) u73 73),(R Z7419 u44 44),(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,Z2269,Z3780,(R Z5290 u22 22)⟩,⟨⟨(R u84 Z1005 84),(R (R Z7828 u44 44) u52 52),(R u84 Z1005 84),(R u84 Z1005 84)⟩,(R u121 Z2538 121),(R Z4543 u120 120),(R Z5389 u26 26)⟩,⟨(R Z1443 u96 96),(R u57 Z2945 57),Z4889,Z5708⟩,⟨(R (R (R (R Z1975 u70 70) u98 98) u110 110) u118 118),Z3357,(R Z5038 u14 14),(R (R Z6835 u44 44) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z6874 u44 44) u68 68),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z2044,Z3495,(R (R Z5200 u22 22) u26 26)⟩,⟨⟨(R (R Z650 u69 69) u73 73),(R (R Z7628 u44 44) u52 52),(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,Z2334,Z3858,(R Z5319 u26 26)⟩,⟨(R u7 Z1139 7),Z2656,(R Z4745 u14 14),(R (R Z5409 u26 26) u120 120)⟩,⟨(R u32 Z1614 32),(R u57 Z3034 57),(R (R (R Z4938 u14 14) u26 26) u29 29),Z5770⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z7016 u70 70),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u121 Z2121 121),Z3656,(R Z5220 u22 22)⟩,⟨⟨(R u71 Z751 71),(R (R Z7763 u28 28) u44 44),(R u71 Z751 71),(R u71 Z751 71)⟩,Z2440,(R Z3995 u29 29),(R (R Z5338 u26 26) u29 29)⟩,⟨(R u84 Z1220 84),(R (R Z2743 u54 54) u61 61),(R Z4788 u26 26),Z5469⟩,⟨(R (R Z1816 u67 67) u100 100),(R u128 Z3114 128),(R Z4964 u14 14),(R Z5832 u120 120)⟩⟩,⟨⟨⟨(R u74 Z482 74),(R Z7265 u98 98),(R u74 Z482 74),(R u74 Z482 74)⟩,Z2220,Z3738,(R Z5276 u22 22)⟩,⟨⟨(R (R (R (R Z885 u2 2) u20 20) u22 22) u26 26),(R (R Z7792 u44 44) u52 52),(R (R (R (R Z885 u2 2) u20 20) u22 22) u26 26),(R (R (R (R Z885 u2 2) u20 20) u22 22) u26 26)⟩,(R u128 Z2490 128),(R Z4291 u26 26),(R Z5377 u26 26)⟩,⟨Z1375,Z2864,(R Z4856 u120 120),(R Z5541 u29 29)⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z3263 u125 125),(R Z5017 u14 14),(R (R Z6725 u68 68) u70 70)⟩⟩,⟨⟨⟨Z551,(R (R Z7449 u28 28) u44 44),Z551,Z551⟩,Z2278,Z3789,(R Z5296 u22 22)⟩,⟨⟨(R u84 (R (R Z1022 u68 68) u82 82) 84),(R Z7843 u44 44),(R u84 (R (R Z1022 u68 68) u82 82) 84),(R u84 (R (R Z1022 u68 68) u82 82) 84)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z4595,(R Z5393 u26 26)⟩,⟨(R (R Z1497 u94 94) u125 125),(R u121 Z2955 121),(R Z4901 u120 120),Z5713⟩,⟨(R u7 Z1986 7),Z3378,(R Z5043 u14 14),(R (R Z6843 u28 28) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z268 u2 2) u14 14) u22 22),(R (R Z6883 u52 52) u68 68),(R (R (R Z268 u2 2) u14 14) u22 22),(R (R (R Z268 u2 2) u14 14) u22 22)⟩,(R Z2078 u100 100),Z3505,(R (R Z5204 u22 22) u26 26)⟩,⟨⟨(R u7 Z714 7),(R (R Z7733 u28 28) u98 98),(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z2345 u110 110) u125 125),Z3862,(R Z5323 u26 26)⟩,⟨(R u7 Z1148 7),Z2662,(R Z4749 u14 14),(R Z5413 u26 26)⟩,⟨Z1718,(R u121 Z3048 121),(R (R Z4946 u14 14) u26 26),Z5778⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R (R Z7032 u44 44) u52 52) u70 70),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),Z3675,(R (R Z5229 u22 22) u29 29)⟩,⟨⟨(R Z780 u14 14),(R Z7769 u98 98),(R Z780 u14 14),(R Z780 u14 14)⟩,Z2450,(R (R Z4189 u22 22) u26 26),(R Z5365 u26 26)⟩,⟨(R u121 Z1265 121),(R (R Z2767 u118 118) u125 125),(R Z4792 u26 26),Z5475⟩,⟨(R u36 Z1825 36),(R Z3121 u122 122),(R (R Z4973 u14 14) u29 29),(R Z5854 u120 120)⟩⟩,⟨⟨⟨(R u74 (R u66 Z486 66) 74),(R Z7285 u52 52),(R u74 (R u66 Z486 66) 74),(R u74 (R u66 Z486 66) 74)⟩,Z2226,Z3759,(R Z5281 u22 22)⟩,⟨⟨Z935,(R (R Z7806 u52 52) u98 98),Z935,Z935⟩,(R u128 Z2500 128),(R Z4311 u26 26),(R Z5381 u26 26)⟩,⟨Z1393,(R Z2876 u120 120),(R Z4865 u120 120),(R Z5550 u29 29)⟩,⟨Z1937,(R u128 (R (R Z3315 u96 96) u120 120) 128),(R Z5023 u14 14),(R Z6759 u68 68)⟩⟩,⟨⟨⟨(R u74 Z575 74),(R Z7463 u98 98),(R u74 Z575 74),(R u74 Z575 74)⟩,(R Z2290 u100 100),Z3806,(R Z5302 u22 22)⟩,⟨⟨Z1051,(R Z7848 u52 52),Z1051,Z1051⟩,(R (R (R Z2608 u82 82) u118 118) u122 122),Z4659,(R Z5397 u26 26)⟩,⟨(R u32 Z1559 32),(R u121 Z2962 121),(R (R (R Z4923 u14 14) u22 22) u29 29),Z5719⟩,⟨(R u71 Z2012 71),Z3386,(R Z5047 u14 14),(R (R Z6847 u28 28) u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z6854 u52 52) u68 68),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u71 Z2021 71),Z3436,(R (R Z5054 u14 14) u120 120)⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R (R Z7562 u44 44) u52 52) u82 82),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,Z2306,Z3829,(R (R Z5310 u22 22) u120 120)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R Z2635 u52 52),(R Z4727 u120 120),(R Z5402 u26 26)⟩,⟨Z1595,(R u57 Z3020 57),(R (R Z4931 u14 14) u22 22),(R Z5750 u120 120)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6927 u70 70),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z2086 57),Z3547,(R Z5212 u22 22)⟩,⟨⟨(R u71 Z739 71),(R (R (R Z7744 u28 28) u44 44) u98 98),(R u71 Z739 71),(R u71 Z739 71)⟩,Z2404,Z3875,(R (R Z5330 u26 26) u29 29)⟩,⟨(R u71 Z1167 71),(R u84 Z2696 84),(R Z4778 u22 22),(R Z5420 u29 29)⟩,⟨Z1729,(R u121 Z3059 121),(R (R Z4951 u14 14) u26 26),Z5785⟩⟩,⟨⟨⟨(R u71 Z370 71),(R Z7244 u44 44),(R u71 Z370 71),(R u71 Z370 71)⟩,Z2207,Z3713,(R Z5269 u22 22)⟩,⟨⟨(R Z807 u96 96),Z7777,(R Z807 u96 96),(R Z807 u96 96)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z4239 u22 22),(R (R Z5370 u26 26) u120 120)⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),Z2827,(R Z4797 u26 26),Z5494⟩,⟨Z1893,(R (R Z3234 u61 61) u64 64),(R Z5006 u14 14),Z5864⟩⟩,⟨⟨⟨Z514,(R Z7390 u52 52),Z514,Z514⟩,Z2239,Z3775,(R Z5286 u22 22)⟩,⟨⟨(R (R Z969 u67 67) u81 81),(R (R Z7817 u52 52) u98 98),(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,(R u57 Z2516 57),(R Z4419 u29 29),(R Z5386 u26 26)⟩,⟨(R u84 Z1434 84),(R (R (R Z2904 u52 52) u54 54) u64 64),Z4882,(R Z5576 u29 29)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),Z3337,(R Z5029 u14 14),(R (R Z6810 u68 68) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z6865 u44 44) u68 68),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z2038,Z3471,(R (R Z5197 u22 22) u26 26)⟩,⟨⟨Z641,(R Z7607 u98 98),Z641,Z641⟩,(R (R Z2319 u46 46) u61 61),Z3835,(R Z5316 u26 26)⟩,⟨Z1129,Z2647,(R Z4740 u14 14),(R Z5406 u26 26)⟩,⟨(R Z1604 u96 96),(R u57 Z3030 57),(R (R Z4935 u14 14) u22 22),(R Z5758 u120 120)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z6995 u28 28) u70 70),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u57 Z2102 57),Z3620,(R Z5216 u22 22)⟩,⟨⟨(R u71 Z746 71),(R (R Z7752 u28 28) u52 52),(R u71 Z746 71),(R u71 Z746 71)⟩,Z2428,Z3883,(R (R Z5335 u26 26) u29 29)⟩,⟨Z1182,Z2719,(R Z4783 u22 22),(R Z5429 u29 29)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4961 u14 14),(R Z5804 u120 120)⟩⟩,⟨⟨⟨(R u74 Z479 74),(R (R Z7253 u28 28) u44 44),(R u74 Z479 74),(R u74 Z479 74)⟩,Z2216,Z3733,(R Z5273 u22 22)⟩,⟨⟨(R u1 Z814 1),(R Z7789 u52 52),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2487,(R Z4275 u26 26),(R Z5374 u26 26)⟩,⟨(R Z1363 u28 28),Z2839,(R Z4822 u29 29),(R Z5506 u120 120)⟩,⟨Z1911,(R u128 Z3247 128),(R Z5012 u14 14),(R Z5869 u120 120)⟩⟩,⟨⟨⟨(R (R Z541 u67 67) u73 73),(R Z7440 u44 44),(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,Z2271,Z3782,(R Z5291 u22 22)⟩,⟨⟨(R u84 Z1014 84),(R Z7829 u44 44),(R u84 Z1014 84),(R u84 Z1014 84)⟩,(R u121 Z2544 121),Z4551,(R Z5390 u26 26)⟩,⟨Z1487,(R u57 Z2946 57),(R Z4891 u120 120),Z5710⟩,⟨(R (R (R (R Z1976 u70 70) u98 98) u110 110) u118 118),Z3372,(R (R Z5039 u14 14) u120 120),(R (R Z6839 u28 28) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z6876 u52 52) u68 68),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u36 Z2047 36),Z3498,(R (R Z5201 u22 22) u26 26)⟩,⟨⟨(R u74 Z679 74),(R Z7658 u52 52),(R u74 Z679 74),(R u74 Z679 74)⟩,Z2339,Z3859,(R Z5320 u26 26)⟩,⟨(R u7 Z1141 7),Z2659,(R Z4746 u14 14),(R Z5410 u26 26)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R u121 Z3045 121),(R (R Z4941 u14 14) u26 26),Z5774⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z7022 u70 70),(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z2131 u73 73) u97 97),Z3663,(R Z5221 u22 22)⟩,⟨⟨Z754,(R (R (R Z7764 u28 28) u44 44) u52 52),Z754,Z754⟩,Z2441,(R (R Z4059 u14 14) u26 26),(R (R Z5339 u26 26) u29 29)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z2744 u54 54) u61 61),(R Z4789 u26 26),(R Z5470 u120 120)⟩,⟨(R (R Z1817 u67 67) u97 97),(R u128 Z3115 128),(R (R Z4968 u14 14) u29 29),(R Z5844 u120 120)⟩⟩,⟨⟨⟨(R u74 (R u66 Z483 66) 74),(R Z7267 u98 98),(R u74 (R u66 Z483 66) 74),(R u74 (R u66 Z483 66) 74)⟩,Z2222,Z3739,(R Z5277 u22 22)⟩,⟨⟨(R (R (R Z887 u2 2) u20 20) u22 22),(R Z7794 u52 52),(R (R (R Z887 u2 2) u20 20) u22 22),(R (R (R Z887 u2 2) u20 20) u22 22)⟩,(R u128 Z2497 128),(R Z4295 u26 26),(R Z5378 u26 26)⟩,⟨Z1389,(R Z2872 u120 120),Z4862,(R Z5545 u29 29)⟩,⟨(R (R Z1923 u69 69) u97 97),(R u128 (R u126 Z3291 126) 128),(R (R Z5018 u14 14) u120 120),(R (R (R Z6727 u44 44) u68 68) u70 70)⟩⟩,⟨⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R Z7450 u28 28),(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,Z2284,Z3801,(R Z5299 u22 22)⟩,⟨⟨Z1023,(R (R Z7844 u44 44) u52 52),Z1023,Z1023⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4611 u120 120),(R (R Z5394 u26 26) u120 120)⟩,⟨(R (R Z1498 u94 94) u125 125),(R u121 Z2956 121),Z4903,(R Z5714 u120 120)⟩,⟨(R u7 Z1992 7),Z3382,(R (R Z5044 u14 14) u120 120),(R (R (R Z6844 u28 28) u44 44) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R Z269 u2 2) u14 14),(R Z6911 u70 70),(R (R Z269 u2 2) u14 14),(R (R Z269 u2 2) u14 14)⟩,(R (R Z2079 u100 100) u120 120),Z3519,(R (R (R Z5205 u22 22) u26 26) u120 120)⟩,⟨⟨(R u7 Z716 7),(R Z7734 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z2346 u110 110) u125 125),Z3863,(R (R Z5324 u26 26) u120 120)⟩,⟨(R u71 Z1158 71),Z2663,(R (R Z4768 u22 22) u26 26),(R Z5414 u26 26)⟩,⟨Z1720,(R u121 Z3055 121),(R (R Z4947 u14 14) u26 26),Z5779⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z7192 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R Z2161 u10 10) u46 46) u58 58),Z3707,(R (R Z5231 u22 22) u29 29)⟩,⟨⟨Z788,(R Z7771 u98 98),Z788,Z788⟩,Z2451,(R (R Z4191 u22 22) u26 26),(R Z5366 u26 26)⟩,⟨(R u121 Z1268 121),(R (R Z2769 u118 118) u125 125),(R Z4793 u26 26),Z5476⟩,⟨(R u36 Z1831 36),Z3211,(R (R Z4975 u14 14) u29 29),Z5856⟩⟩,⟨⟨⟨(R u74 (R Z489 u73 73) 74),(R Z7287 u44 44),(R u74 (R Z489 u73 73) 74),(R u74 (R Z489 u73 73) 74)⟩,Z2230,Z3760,(R (R Z5282 u22 22) u120 120)⟩,⟨⟨(R Z938 u20 20),(R (R Z7808 u44 44) u98 98),(R Z938 u20 20),(R Z938 u20 20)⟩,Z2507,(R Z4379 u29 29),(R Z5382 u26 26)⟩,⟨(R u84 Z1422 84),Z2888,Z4868,(R Z5566 u29 29)⟩,⟨(R (R Z1945 u46 46) u54 54),Z3317,(R Z5024 u14 14),(R (R Z6760 u44 44) u68 68)⟩⟩,⟨⟨⟨(R u74 Z576 74),(R (R Z7466 u52 52) u98 98),(R u74 Z576 74),(R u74 Z576 74)⟩,Z2291,Z3823,(R Z5305 u22 22)⟩,⟨⟨Z1053,(R Z7850 u44 44),Z1053,Z1053⟩,(R (R (R (R Z2611 u82 82) u98 98) u118 118) u122 122),Z4679,(R Z5398 u26 26)⟩,⟨(R u32 Z1560 32),(R u121 Z2963 121),(R (R Z4926 u14 14) u22 22),Z5736⟩,⟨(R u71 Z2013 71),Z3388,(R Z5049 u14 14),(R (R Z6848 u68 68) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z6855 u68 68),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z2022 71),Z3437,(R Z5056 u14 14)⟩,⟨⟨Z628,(R (R Z7593 u28 28) u44 44),Z628,Z628⟩,Z2310,Z3830,(R (R Z5311 u22 22) u120 120)⟩,⟨(R (R (R Z1126 u70 70) u94 94) u118 118),Z2642,(R (R Z4734 u14 14) u22 22),(R Z5403 u26 26)⟩,⟨(R Z1600 u96 96),(R u57 Z3021 57),(R (R Z4932 u14 14) u22 22),Z5755⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z6940 u70 70),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z2089 57),Z3572,(R Z5213 u22 22)⟩,⟨⟨(R u71 Z740 71),(R (R (R Z7746 u28 28) u52 52) u98 98),(R u71 Z740 71),(R u71 Z740 71)⟩,Z2405,Z3880,(R (R Z5332 u26 26) u29 29)⟩,⟨(R u71 Z1169 71),(R u84 Z2701 84),(R Z4780 u22 22),(R Z5421 u29 29)⟩,⟨(R u36 Z1773 36),(R u121 Z3060 121),(R (R Z4952 u14 14) u29 29),(R Z5786 u120 120)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z7248 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z2210 u44 44),Z3716,(R Z5270 u22 22)⟩,⟨⟨(R Z808 u96 96),(R Z7778 u44 44),(R Z808 u96 96),(R Z808 u96 96)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z4255 u26 26),(R Z5371 u26 26)⟩,⟨Z1341,Z2830,(R Z4798 u26 26),(R Z5496 u120 120)⟩,⟨Z1899,(R (R Z3235 u61 61) u64 64),(R Z5008 u14 14),(R Z5866 u120 120)⟩⟩,⟨⟨⟨Z519,(R Z7392 u44 44),Z519,Z519⟩,Z2240,Z3776,(R Z5288 u22 22)⟩,⟨⟨(R u84 Z1001 84),(R Z7823 u44 44),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u57 Z2518 57),Z4523,(R (R Z5387 u26 26) u120 120)⟩,⟨(R u84 Z1435 84),(R u57 Z2939 57),(R Z4886 u120 120),(R (R Z5584 u29 29) u120 120)⟩,⟨(R (R (R Z1973 u70 70) u98 98) u118 118),Z3351,(R Z5036 u14 14),(R Z6811 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u36 Z159 36),(R (R Z6867 u52 52) u68 68),(R u36 Z159 36),(R u36 Z159 36)⟩,(R u36 Z2041 36),Z3488,(R (R Z5198 u22 22) u26 26)⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R (R Z7610 u52 52) u98 98),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R (R Z2320 u46 46) u61 61),Z3837,(R Z5317 u26 26)⟩,⟨(R u7 Z1132 7),Z2651,(R Z4741 u14 14),(R Z5407 u26 26)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R u57 Z3031 57),(R (R Z4936 u14 14) u22 22),Z5761⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R (R Z6997 u28 28) u44 44) u70 70),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u121 Z2112 121),Z3644,(R Z5218 u22 22)⟩,⟨⟨(R u71 Z748 71),(R (R Z7759 u28 28) u44 44),(R u71 Z748 71),(R u71 Z748 71)⟩,Z2438,Z3884,(R (R Z5336 u26 26) u29 29)⟩,⟨(R (R Z1205 u20 20) u22 22),(R (R Z2740 u54 54) u61 61),(R Z4784 u26 26),Z5464⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4962 u14 14),(R Z5815 u120 120)⟩⟩,⟨⟨⟨(R u74 (R u66 Z480 66) 74),(R Z7254 u28 28),(R u74 (R u66 Z480 66) 74),(R u74 (R u66 Z480 66) 74)⟩,Z2217,Z3735,(R (R Z5274 u22 22) u120 120)⟩,⟨⟨(R u1 Z817 1),Z7790,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u128 Z2488 128),(R Z4279 u26 26),(R Z5375 u26 26)⟩,⟨(R Z1364 u28 28),Z2862,(R Z4825 u29 29),(R Z5532 u29 29)⟩,⟨(R (R Z1919 u69 69) u97 97),Z3254,(R Z5014 u14 14),Z5871⟩⟩,⟨⟨⟨(R (R Z543 u67 67) u73 73),(R Z7444 u28 28),(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,Z2272,Z3784,(R Z5292 u22 22)⟩,⟨⟨(R u84 (R (R Z1019 u68 68) u82 82) 84),(R Z7832 u52 52),(R u84 (R (R Z1019 u68 68) u82 82) 84),(R u84 (R (R Z1019 u68 68) u82 82) 84)⟩,(R (R Z2556 u81 81) u97 97),(R Z4579 u120 120),(R Z5391 u26 26)⟩,⟨(R (R Z1495 u94 94) u125 125),(R u57 Z2947 57),Z4893,Z5711⟩,⟨Z1977,Z3373,(R Z5040 u14 14),(R (R (R Z6840 u28 28) u68 68) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z6879 u44 44) u52 52) u68 68),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z2050,Z3500,(R (R Z5202 u22 22) u26 26)⟩,⟨⟨(R (R (R Z702 u70 70) u94 94) u110 110),(R (R Z7693 u28 28) u44 44),(R (R (R Z702 u70 70) u94 94) u110 110),(R (R (R Z702 u70 70) u94 94) u110 110)⟩,(R (R Z2342 u110 110) u125 125),Z3860,(R Z5321 u26 26)⟩,⟨(R u7 Z1145 7),Z2660,(R Z4747 u14 14),(R Z5411 u26 26)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u121 Z3046 121),(R (R Z4942 u14 14) u26 26),(R Z5776 u120 120)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z7024 u70 70),(R u7 Z337 7),(R u7 Z337 7)⟩,Z2136,Z3671,(R (R Z5225 u22 22) u29 29)⟩,⟨⟨Z758,(R (R Z7765 u28 28) u44 44),Z758,Z758⟩,Z2443,(R Z4103 u14 14),(R Z5363 u26 26)⟩,⟨Z1235,Z2761,(R Z4790 u26 26),Z5472⟩,⟨(R u36 Z1819 36),(R u128 Z3116 128),(R (R Z4969 u14 14) u29 29),(R Z5850 u120 120)⟩⟩,⟨⟨⟨(R u74 (R u66 Z484 66) 74),(R (R Z7270 u52 52) u98 98),(R u74 (R u66 Z484 66) 74),(R u74 (R u66 Z484 66) 74)⟩,Z2223,Z3756,(R Z5279 u22 22)⟩,⟨⟨(R (R (R (R Z890 u2 2) u20 20) u22 22) u26 26),(R (R Z7799 u44 44) u98 98),(R (R (R (R Z890 u2 2) u20 20) u22 22) u26 26),(R (R (R (R Z890 u2 2) u20 20) u22 22) u26 26)⟩,Z2498,(R (R Z4303 u26 26) u120 120),(R (R Z5379 u26 26) u120 120)⟩,⟨Z1390,(R Z2873 u120 120),Z4863,(R Z5547 u29 29)⟩,⟨Z1924,(R u128 (R u126 Z3293 126) 128),(R Z5019 u14 14),(R (R Z6756 u68 68) u98 98)⟩⟩,⟨⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R Z7452 u28 28),(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,Z2287,Z3803,(R (R Z5300 u22 22) u120 120)⟩,⟨⟨(R (R Z1044 u22 22) u29 29),(R Z7846 u52 52),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z4627,(R Z5395 u26 26)⟩,⟨Z1553,(R u121 Z2957 121),(R (R (R Z4921 u14 14) u22 22) u26 26),Z5715⟩,⟨(R u71 Z2007 71),Z3384,(R Z5045 u14 14),(R (R Z6845 u28 28) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R Z271 u14 14) u22 22),(R (R Z6913 u44 44) u70 70),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,(R (R Z2081 u100 100) u120 120),Z3521,(R (R Z5206 u22 22) u26 26)⟩,⟨⟨(R u7 Z722 7),(R (R Z7737 u28 28) u44 44),(R u7 Z722 7),(R u7 Z722 7)⟩,Z2401,Z3864,(R Z5325 u26 26)⟩,⟨(R u71 Z1161 71),Z2664,(R Z4774 u22 22),(R (R Z5415 u26 26) u120 120)⟩,⟨(R u36 Z1723 36),(R u121 Z3056 121),(R (R Z4948 u14 14) u26 26),(R Z5780 u120 120)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R Z7211 u44 44) u82 82),(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),Z3708,(R (R Z5234 u22 22) u29 29)⟩,⟨⟨Z795,(R (R Z7772 u44 44) u98 98),Z795,Z795⟩,Z2452,(R Z4213 u22 22),(R Z5367 u26 26)⟩,⟨(R u121 Z1274 121),(R (R Z2770 u118 118) u125 125),(R Z4794 u26 26),Z5477⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z3231,(R (R Z4977 u14 14) u29 29),(R Z5857 u120 120)⟩⟩,⟨⟨⟨Z493,(R (R Z7288 u44 44) u52 52),Z493,Z493⟩,Z2236,Z3761,(R Z5283 u22 22)⟩,⟨⟨(R Z940 u20 20),(R (R Z7810 u52 52) u98 98),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u57 Z2509 57),(R Z4399 u29 29),(R Z5383 u26 26)⟩,⟨(R u84 Z1428 84),(R (R (R Z2899 u52 52) u54 54) u64 64),Z4869,(R Z5568 u29 29)⟩,⟨(R (R Z1948 u46 46) u54 54),Z3321,(R Z5025 u14 14),(R (R Z6762 u52 52) u68 68)⟩⟩,⟨⟨⟨(R u74 Z585 74),(R Z7483 u44 44),(R u74 Z585 74),(R u74 Z585 74)⟩,(R Z2292 u100 100),Z3826,(R (R Z5307 u22 22) u120 120)⟩,⟨Z1058,(R (R (R (R Z2612 u82 82) u98 98) u118 118) u122 122),(R Z4683 u120 120),(R Z5399 u26 26)⟩,⟨Z1590,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4927 u14 14) u22 22),Z5738⟩,⟨(R u71 Z2016 71),Z3422,(R (R Z5051 u14 14) u120 120),(R Z6849 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z6859 u44 44) u68 68) u98 98),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z2023 71),Z3445,(R (R Z5193 u22 22) u26 26)⟩,⟨⟨Z629,(R Z7603 u52 52),Z629,Z629⟩,(R (R Z2316 u46 46) u61 61),Z3831,(R Z5312 u22 22)⟩,⟨(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118),Z2643,(R (R Z4735 u14 14) u26 26),(R Z5404 u26 26)⟩,⟨(R Z1601 u96 96),(R u57 Z3022 57),(R (R Z4933 u14 14) u22 22),Z5756⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z6942 u44 44) u70 70),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u57 Z2093 57),Z3575,(R Z5214 u22 22)⟩,⟨⟨(R u71 Z742 71),(R Z7749 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,Z2407,Z3881,(R (R Z5333 u26 26) u29 29)⟩,⟨(R u71 Z1171 71),(R u84 Z2707 84),(R (R Z4781 u22 22) u120 120),(R Z5422 u29 29)⟩,⟨Z1791,Z3071,(R Z4956 u14 14),(R Z5787 u120 120)⟩⟩,⟨⟨⟨(R u74 (R u66 Z477 66) 74),(R (R Z7249 u28 28) u98 98),(R u74 (R u66 Z477 66) 74),(R u74 (R u66 Z477 66) 74)⟩,(R Z2212 u44 44),Z3719,(R Z5271 u22 22)⟩,⟨⟨(R Z809 u96 96),(R Z7780 u52 52),(R Z809 u96 96),(R Z809 u96 96)⟩,(R (R Z2478 u46 46) u64 64),(R (R Z4259 u26 26) u29 29),(R Z5372 u26 26)⟩,⟨Z1358,Z2836,(R Z4799 u29 29),Z5498⟩,⟨Z1900,(R u128 Z3245 128),(R (R Z5009 u14 14) u120 120),(R Z5867 u120 120)⟩⟩,⟨⟨⟨Z529,(R (R Z7407 u44 44) u82 82),Z529,Z529⟩,Z2241,Z3778,(R (R Z5289 u22 22) u120 120)⟩,⟨⟨(R u84 Z1003 84),(R Z7825 u52 52),(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u121 Z2535 121),Z4539,(R Z5388 u26 26)⟩,⟨(R u84 Z1440 84),(R u57 Z2940 57),Z4888,(R Z5586 u29 29)⟩,⟨(R (R (R Z1974 u70 70) u110 110) u118 118),Z3353,(R Z5037 u14 14),(R Z6813 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u20 20),(R (R Z6872 u52 52) u68 68),(R (R Z162 u2 2) u20 20),(R (R Z162 u2 2) u20 20)⟩,(R u36 Z2042 36),Z3491,(R (R Z5199 u22 22) u26 26)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z7613,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R Z2321 u61 61),Z3854,(R Z5318 u26 26)⟩,⟨(R u7 Z1135 7),Z2655,(R Z4743 u14 14),(R Z5408 u26 26)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R u57 Z3032 57),(R (R Z4937 u14 14) u26 26),Z5768⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z7007 u52 52) u70 70),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u121 Z2115 121),Z3653,(R (R Z5219 u22 22) u120 120)⟩,⟨⟨(R u71 Z749 71),(R (R Z7761 u28 28) u52 52),(R u71 Z749 71),(R u71 Z749 71)⟩,Z2439,Z3885,(R (R (R Z5337 u26 26) u29 29) u120 120)⟩,⟨(R u84 Z1209 84),(R (R Z2741 u54 54) u61 61),(R (R Z4785 u26 26) u29 29),Z5468⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z4963 u14 14) u120 120),Z5817⟩⟩,⟨⟨⟨(R u74 (R u66 Z481 66) 74),(R Z7256 u28 28),(R u74 (R u66 Z481 66) 74),(R u74 (R u66 Z481 66) 74)⟩,Z2219,Z3737,(R Z5275 u22 22)⟩,⟨⟨(R u1 Z823 1),(R Z7791 u44 44),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2489,(R Z4283 u26 26),(R Z5376 u26 26)⟩,⟨Z1373,Z2863,Z4852,(R Z5538 u29 29)⟩,⟨(R (R Z1920 u69 69) u97 97),Z3257,(R Z5015 u14 14),(R Z5872 u120 120)⟩⟩,⟨⟨⟨Z546,(R (R Z7445 u28 28) u98 98),Z546,Z546⟩,Z2274,Z3787,(R Z5294 u22 22)⟩,⟨⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R Z7835 u52 52),(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,Z2560,Z4585,(R Z5392 u26 26)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R u57 Z2948 57) u58 58) u61 61),Z4899,Z5712⟩,⟨(R u7 Z1984 7),Z3375,(R Z5042 u14 14),(R (R Z6841 u28 28) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z6881 u52 52) u68 68),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R Z2077 u100 100) u120 120),Z3501,(R (R Z5203 u22 22) u26 26)⟩,⟨⟨(R u7 Z710 7),(R (R Z7695 u28 28) u52 52),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z2344 u110 110) u125 125),Z3861,(R Z5322 u26 26)⟩,⟨(R u7 Z1146 7),Z2661,(R (R Z4748 u14 14) u120 120),(R (R Z5412 u26 26) u120 120)⟩,⟨(R u36 Z1715 36),(R u121 Z3047 121),(R (R Z4945 u14 14) u26 26),Z5777⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z7025 u52 52) u70 70),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3672,(R (R Z5226 u22 22) u29 29)⟩,⟨⟨(R u32 Z777 32),(R (R Z7768 u28 28) u52 52),(R u32 Z777 32),(R u32 Z777 32)⟩,Z2448,(R Z4107 u14 14),(R Z5364 u26 26)⟩,⟨(R u57 Z1250 57),(R (R Z2766 u118 118) u125 125),(R Z4791 u26 26),Z5474⟩,⟨(R u36 Z1822 36),Z3117,(R (R Z4972 u14 14) u29 29),Z5853⟩⟩,⟨⟨⟨(R u74 Z485 74),Z7273,(R u74 Z485 74),(R u74 Z485 74)⟩,Z2224,Z3758,(R Z5280 u22 22)⟩,⟨⟨Z917,(R (R Z7801 u52 52) u98 98),Z917,Z917⟩,(R u128 Z2499 128),(R Z4307 u26 26),(R Z5380 u26 26)⟩,⟨Z1391,(R Z2875 u120 120),Z4864,(R (R Z5548 u29 29) u120 120)⟩,⟨Z1925,(R u128 (R u126 Z3302 126) 128),(R Z5020 u14 14),(R Z6757 u68 68)⟩⟩,⟨⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R Z7459 u52 52),(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,(R Z2289 u100 100),Z3805,(R Z5301 u22 22)⟩,⟨⟨(R Z1046 u22 22),Z7847,(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R (R (R Z2607 u98 98) u118 118) u122 122),(R Z4639 u120 120),(R Z5396 u26 26)⟩,⟨(R u32 Z1558 32),(R u121 Z2961 121),(R (R Z4922 u14 14) u22 22),Z5716⟩,⟨(R u71 Z2010 71),Z3385,(R Z5046 u14 14),(R (R (R Z6846 u28 28) u52 52) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z272 u2 2) u14 14) u22 22),(R Z6920 u70 70),(R (R (R Z272 u2 2) u14 14) u22 22),(R (R (R Z272 u2 2) u14 14) u22 22)⟩,(R (R Z2082 u100 100) u120 120),Z3524,(R (R Z5207 u22 22) u26 26)⟩,⟨⟨(R u7 Z725 7),(R (R Z7741 u28 28) u98 98),(R u7 Z725 7),(R u7 Z725 7)⟩,Z2402,Z3866,(R Z5326 u26 26)⟩,⟨(R u71 Z1163 71),Z2665,(R Z4775 u22 22),(R (R Z5416 u26 26) u120 120)⟩,⟨(R u36 Z1724 36),(R u121 Z3057 121),(R (R (R Z4949 u14 14) u26 26) u120 120),Z5782⟩⟩,⟨⟨⟨(R u71 Z368 71),(R Z7223 u44 44),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R Z2183 u98 98) u110 110) u122 122),Z3710,(R Z5266 u22 22)⟩,⟨⟨Z797,(R (R Z7774 u52 52) u98 98),Z797,Z797⟩,Z2454,(R Z4221 u22 22),(R Z5368 u26 26)⟩,⟨(R (R Z1282 u73 73) u81 81),Z2825,(R Z4795 u26 26),(R Z5478 u120 120)⟩,⟨Z1871,(R (R Z3232 u61 61) u64 64),(R (R Z4978 u14 14) u29 29),Z5859⟩⟩,⟨⟨⟨Z499,(R (R Z7375 u52 52) u98 98),Z499,Z499⟩,Z2237,Z3762,(R Z5284 u22 22)⟩,⟨⟨(R Z941 u20 20),(R (R (R Z7813 u44 44) u52 52) u98 98),(R Z941 u20 20),(R Z941 u20 20)⟩,(R u57 Z2512 57),(R Z4407 u29 29),(R Z5384 u26 26)⟩,⟨(R u84 Z1429 84),(R (R (R Z2900 u52 52) u54 54) u64 64),Z4875,(R Z5573 u29 29)⟩,⟨(R (R Z1949 u46 46) u54 54),Z3333,(R (R Z5026 u14 14) u120 120),(R (R Z6777 u52 52) u68 68)⟩⟩,⟨⟨⟨(R Z597 u68 68),(R (R Z7484 u44 44) u52 52),(R Z597 u68 68),(R Z597 u68 68)⟩,(R Z2293 u100 100),Z3827,(R Z5308 u22 22)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2613,Z4691,(R (R Z5400 u26 26) u120 120)⟩,⟨Z1591,Z3018,(R (R Z4928 u14 14) u22 22),(R Z5740 u120 120)⟩,⟨(R u71 Z2018 71),Z3425,(R Z5052 u14 14),(R Z6851 u68 68)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15641 ok15641)
