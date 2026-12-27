import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s34536 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1116976279532273688) (lf 747678906701889556) (lf 286725)) (node (lf 99517413499013) (lf 1035913684658733084) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679437) (lf 1035947767908483130) (lf 1679437) (lf 1679437)) (node (lf 62129856716849) (lf 1103489670777962516) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 663601) (lf 1117015861950873696) (lf 7010528447911373914144) (lf 663601)) (node (lf 97318390292621) (lf 981879283881033772) (lf 97318390292621) (lf 97318390292621)) (node (lf 186922681532436) (lf 1080989262411497536) (lf 186922681532436) (lf 186922681532436)) (node (lf 16577781975) (lf 1103478676735262756) (lf 16577781975) (lf 16577781975))) (node (node (lf 7896026202252887867526) (lf 83569997774872) (lf 936853188446388286) (lf 7896026202252887867526)) (node (lf 11437260579116744491030) (lf 8855392017465150701620) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123710025162959) (lf 981902373625217110) (lf 123710025162959) (lf 123710025162959)) (node (lf 3490073) (lf 134705074077790) (lf 3490073) (lf 3490073))) (node (node (lf 10805829783) (lf 810733703289798684) (lf 10805829783) (lf 10805829783)) (node (lf 13624713411) (lf 8265105215404137693238) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526567) (lf 131949851967594) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391835) (lf 6125039683181291503624) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483101701) (lf 1035926879402246196) (lf 8191291198819703324692) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 9150395803058917769260) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707800064226900869260) (lf 1080990361923141690) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 141303419117745) (lf 138001058545686) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1220629) (lf 702645111867277336) (lf 7674755349754201849888) (lf 1220629)) (node (lf 12819226791) (lf 9150666019036560490540) (lf 12819226791) (lf 12819226791)) (node (lf 16577716439) (lf 8486466156383682871372) (lf 16577716439) (lf 16577716439)) (node (lf 2056429) (lf 1130507971215212582) (lf 2056429) (lf 2056429))) (node (node (lf 101715631349911) (lf 8412679151501408124952) (lf 1071978769453793374) (lf 101715631349911)) (node (lf 136901614297269) (lf 1008905281033994292) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101321377) (lf 9150621006130030886998) (lf 15101321377) (lf 15101321377)) (node (lf 3211559) (lf 1103496271069052996) (lf 3211559) (lf 3211559))) (node (node (lf 6509830169) (lf 981870486714007580) (lf 6509830169) (lf 6509830169)) (node (lf 13758931139) (lf 8855464076158700388406) (lf 13758931139) (lf 13758931139)) (node (lf 1621361844068098148) (lf 1103478674856214536) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3391845) (lf 101164197134344) (lf 3391845) (lf 3391845)))) (node (node (node (lf 7231862348606289805445) (lf 126452897726522) (lf 7674638250666331865110) (lf 7231862348606289805445)) (node (lf 12416589961) (lf 1080958476085575724) (lf 12416589961) (lf 12416589961)) (node (lf 132505178595533) (lf 112158642372672) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007267) (lf 1130507970409906202) (lf 2007267) (lf 2007267))) (node (node (lf 117110136283283) (lf 7822230218754297856024) (lf 882806693175001126) (lf 117110136283283)) (node (lf 3691421747) (lf 918833285130829876) (lf 3691421747) (lf 3691421747)) (node (lf 2039961) (lf 112158642618444) (lf 2039961) (lf 2039961)) (node (lf 17248952545) (lf 138000118366250) (lf 17248952545) (lf 17248952545))) (node (node (lf 1270064574820999186) (lf 1026904286380720152) (lf 1044946171204288582) (lf 1270064574820999186)) (node (lf 532533) (lf 1008906378532044854) (lf 532533) (lf 532533)) (node (lf 7181459491) (lf 1117012562409242714) (lf 7181459491) (lf 7181459491)) (node (lf 3391803) (lf 1103509466014089296) (lf 3391803) (lf 3391803))) (node (node (lf 87650737709102135901454371) (lf 1116978477548437532) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 56630687883331) (lf 126450682822714) (lf 56630687883331) (lf 56630687883331)) (node (lf 16712081641) (lf 1130531058946473992) (lf 16712081641) (lf 16712081641)) (node (lf 3408241) (lf 828753600296828940) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1302663) (lf 1008922873824018516) (lf 828753601236353050) (lf 1302663)) (node (lf 1342130966965346338) (lf 9150503889449974857772) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 6107586579) (lf 117656200593472) (lf 6107586579) (lf 6107586579)) (node (lf 2007253) (lf 138001058627616) (lf 2007253) (lf 2007253))) (node (node (lf 47830433718291) (lf 954846689523875864) (lf 8191291208715307974694) (lf 47830433718291)) (node (lf 3557072917) (lf 1026919677798383668) (lf 3557072917) (lf 3557072917)) (node (lf 15101305045) (lf 8486529211176512684116) (lf 15101305045) (lf 15101305045)) (node (lf 3547567) (lf 1103496269726875696) (lf 3547567) (lf 3547567))) (node (node (lf 2214830101) (lf 8486276978811053899804) (lf 2214830101) (lf 2214830101)) (node (lf 105015575691422) (lf 1116992771199598646) (lf 105015575691422) (lf 105015575691422)) (node (lf 9003074085041039229092) (lf 8855473108646722584676) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293511) (lf 8191020976244990836744) (lf 3293511) (lf 3293511))) (node (node (lf 10773348927599370608674) (lf 963856089278496796) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1663051) (lf 1008922871206674490) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 1130514566540247052) (lf 62129856929895) (lf 62129856929895)) (node (lf 3187075) (lf 828744804740546580) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 85770967187484) (lf 7674638249566820237332) (lf 1204357)) (node (lf 8412526040113556504708) (lf 9150666010240467468316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388872717) (lf 119855223881786) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657386792661942320) (lf 1103509461987557396) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1812127763) (lf 126452897923174) (lf 882806692772347936) (lf 1812127763)) (node (lf 792728653582860428) (lf 8486511174787770613804) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295802005) (lf 1080990361923141696) (lf 14295802005) (lf 14295802005)) (node (lf 2039929) (lf 1130507971080994852) (lf 2039929) (lf 2039929))) (node (node (lf 18143619768341) (lf 7822338305145354944536) (lf 909834889216999492) (lf 18143619768341)) (node (lf 11437512784544503480342) (lf 8265105214304626065460) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8265145767599913156766) (lf 8412724221582542372950) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3244315) (lf 134706147819630) (lf 3244315) (lf 3244315))) (node (node (lf 12819095707) (lf 7822239228152575868956) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 8855401025763917086774) (lf 15235375299) (lf 15235375299)) (node (lf 1071984270166999206) (lf 1103463281693196296) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3211615) (lf 720650711867850760) (lf 3211615) (lf 3211615)))) (node (node (node (lf 4630683653) (lf 100064618348598) (lf 828750302432985110) (lf 4630683653)) (node (lf 15637733541) (lf 7822239236948668891180) (lf 15637733541) (lf 15637733541)) (node (lf 14027448523) (lf 136347495776314) (lf 14027448523) (lf 14027448523)) (node (lf 9445818464107209818288) (lf 1130514567211335702) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 46731190542357) (lf 6641602569237720039448) (lf 828759099465662500) (lf 46731190542357)) (node (lf 1450033) (lf 819754092523339828) (lf 1450033) (lf 1450033)) (node (lf 1761493) (lf 981896877409255500) (lf 1761493) (lf 1761493)) (node (lf 2105565) (lf 1103496269055787046) (lf 2105565) (lf 2105565))) (node (node (lf 12416393367) (lf 9150566928849641881624) (lf 8191237178713918963774) (lf 12416393367)) (node (lf 16711622837) (lf 1026919679543509044) (lf 16711622837) (lf 16711622837)) (node (lf 123709890896033) (lf 1117010363788755030) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326247) (lf 134704133701702) (lf 3326247) (lf 3326247))) (node (node (lf 123705863938201) (lf 1080949679992553500) (lf 123705863938201) (lf 123705863938201)) (node (lf 125908377182403) (lf 9150620988537844842550) (lf 125908377182403) (lf 125908377182403)) (node (lf 15638257893) (lf 1103486371437723656) (lf 15638257893) (lf 15638257893)) (node (lf 3359079) (lf 1071957875511640072) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1122313) (lf 116557292929088) (lf 936849887629803542) (lf 1122313)) (node (lf 828759099600830600) (lf 954857684640202796) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16174948557) (lf 1035944469373550656) (lf 16174948557) (lf 16174948557)) (node (lf 2023651) (lf 1130517866014703642) (lf 2023651) (lf 2023651))) (node (node (lf 99516071190661) (lf 810731502924365848) (lf 999900283486847014) (lf 99516071190661)) (node (lf 3691405331) (lf 1008905279020417076) (lf 3691405331) (lf 3691405331)) (node (lf 52232909840411) (lf 8043744303011894837332) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195139) (lf 1103509463463952426) (lf 3195139) (lf 3195139))) (node (node (lf 120407194837147) (lf 1080947480969691160) (lf 1044957166320730182) (lf 120407194837147)) (node (lf 434205) (lf 1080963973643714614) (lf 434205) (lf 434205)) (node (lf 15504007363) (lf 8486529217773582450784) (lf 15504007363) (lf 15504007363)) (node (lf 3309887) (lf 1103509466953613406) (lf 3309887) (lf 3309887))) (node (node (lf 15235063971) (lf 8486421093999130017820) (lf 15235063971) (lf 15235063971)) (node (lf 179227241136199) (lf 8456241210) (lf 179227241136199) (lf 179227241136199)) (node (lf 61030076604459) (lf 1130485979237498892) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391859) (lf 8560081960708442816524) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1695903) (lf 1008923973335646294) (lf 828752502127362080) (lf 1695903)) (node (lf 11544125602) (lf 954857686116761644) (lf 11544125602) (lf 11544125602)) (node (lf 14295916691) (lf 119853881704512) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 1130511269347491872) (lf 8121147495) (lf 8121147495))) (node (node (lf 1252047977019793426) (lf 1035911484024504344) (lf 855785095679164458) (lf 1252047977019793426)) (node (lf 101716973625493) (lf 1116991671687970868) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832803997) (lf 8855473099850629562452) (lf 14832803997) (lf 14832803997)) (node (lf 3244301) (lf 1103509463866605616) (lf 3244301) (lf 3244301))) (node (node (lf 86322065875085) (lf 6715425576528734748700) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015575691422) (lf 8043699250522946633782) (lf 105015575691422) (lf 105015575691422)) (node (lf 1892455) (lf 1117018059967381604) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 6051207670890045292552) (lf 3375445) (lf 3375445))) (node (node (lf 11611185315) (lf 8412724189696705167388) (lf 11611185315) (lf 11611185315)) (node (lf 1486237360156401730) (lf 1080980466318344250) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 1648379043718709350) (lf 1130534357749841932) (lf 1648379043718709350) (lf 1648379043718709350)) (node (lf 3383707) (lf 7674539170375017906196) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335431) (lf 94567060209708) (lf 1044936278552674324) (lf 1335431)) (node (lf 161635054706722) (lf 810742494819418156) (lf 161635054706722) (lf 161635054706722)) (node (lf 121509793849485) (lf 1080987063388209210) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507192107185) (lf 1130488178931875862) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013707411) (lf 6641530511643681980440) (lf 1044936279357980704) (lf 12013707411)) (node (lf 1062946280693858444) (lf 1026915281496997932) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 47834326425623) (lf 136347495776320) (lf 47834326425623) (lf 47834326425623)) (node (lf 25233924200) (lf 1130531060825522212) (lf 25233924200) (lf 25233924200))) (node (node (lf 1261025489527685140) (lf 8412670144302153367576) (lf 127555697705030) (lf 1261025489527685140)) (node (lf 7010591510958326464662) (lf 963869284760207412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1004422578034032798) (lf 9150593984532266614870) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3522851) (lf 138001460543550) (lf 3522851) (lf 3522851))) (node (node (lf 14966841503) (lf 8486322014807327686684) (lf 14966841503) (lf 14966841503)) (node (lf 55531042021443) (lf 9150566945342316298294) (lf 55531042021443) (lf 55531042021443)) (node (lf 1908841) (lf 1130488177992351752) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 738665110377365512) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 1035927978913873974) (lf 8560009908611962896406) (lf 11074084997)) (node (lf 12416508041) (lf 918828887084318764) (lf 12416508041) (lf 12416508041)) (node (lf 16040714443) (lf 136347898544186) (lf 16040714443) (lf 16040714443)) (node (lf 974931) (lf 1130534358420930582) (lf 974931) (lf 974931))) (node (node (lf 46732801187861) (lf 8412490000317058220056) (lf 7231979450987862016036) (lf 46732801187861)) (node (lf 7583834161) (lf 8043600170231632674868) (lf 7583834161) (lf 7583834161)) (node (lf 1761433) (lf 8855464088253328293964) (lf 1761433) (lf 1761433)) (node (lf 1153058959936815324) (lf 1130531060959739942) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 101715631349897) (lf 1008889886529028120) (lf 999903577189695550) (lf 101715631349897)) (node (lf 4228341787) (lf 1035926878798266420) (lf 4228341787) (lf 4228341787)) (node (lf 141302345375905) (lf 9150593986731289870426) (lf 141302345375905) (lf 141302345375905)) (node (lf 3309867) (lf 138004279394374) (lf 3309867) (lf 3309867))) (node (node (lf 123156108132504) (lf 954848888547180572) (lf 123156108132504) (lf 123156108132504)) (node (lf 15369674949) (lf 100064014712886) (lf 15369674949) (lf 15369674949)) (node (lf 16712016103) (lf 137997836664840) (lf 16712016103) (lf 16712016103)) (node (lf 3342697) (lf 8781505937789120135176) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1155085) (lf 125353386082368) (lf 7674701301061115166742) (lf 1155085)) (node (lf 1044936280432230536) (lf 1035922479140831276) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1728595) (lf 116556688949312) (lf 1728595) (lf 1728595)) (node (lf 2056403) (lf 1103472079396962336) (lf 2056403) (lf 2056403))) (node (node (lf 117110136348821) (lf 819738698957897752) (lf 7674701309857208188966) (lf 117110136348821)) (node (lf 12148170915) (lf 1080962874132086836) (lf 12148170915) (lf 12148170915)) (node (lf 9224371956933029675210) (lf 963886875604074580) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260675) (lf 138001058758704) (lf 3260675) (lf 3260675))) (node (node (lf 119857371906203) (lf 6641602571436743295004) (lf 8560289163674697580624) (lf 119857371906203)) (node (lf 35738356244535) (lf 954863182198341686) (lf 35738356244535) (lf 35738356244535)) (node (lf 55531981545509) (lf 9150621011627589025888) (lf 55531981545509) (lf 55531981545509)) (node (lf 3547567) (lf 1103512766159634536) (lf 3547567) (lf 3547567))) (node (node (lf 12013887651) (lf 8486457122796149047324) (lf 12013887651) (lf 12013887651)) (node (lf 1908933) (lf 1008918473160097850) (lf 1908933) (lf 1908933)) (node (lf 16175177957) (lf 1130494775330652172) (lf 16175177957) (lf 16175177957)) (node (lf 3252619) (lf 936849886958714892) (lf 3252619) (lf 3252619)))) (node (node (node (lf 270349) (lf 117656804900950) (lf 7674584212968361459744) (lf 270349)) (node (lf 3288703019) (lf 8412679162496524402732) (lf 3288703019) (lf 3288703019)) (node (lf 14698569923) (lf 1026943867054456896) (lf 14698569923) (lf 14698569923)) (node (lf 8523800663) (lf 1103496268653133856) (lf 8523800663) (lf 8523800663))) (node (node (lf 100615985504407) (lf 83571339903000) (lf 8781505956480817807402) (lf 100615985504407)) (node (lf 1098977826827436180) (lf 8265060178308352278580) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 69825498701915) (lf 1117009263874359380) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277077) (lf 134702926594110) (lf 3277077) (lf 3277077))) (node (node (lf 121506840682637) (lf 7822230220953321111580) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356162593) (lf 918834387998048310) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029942616103) (lf 1117018060370149476) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490133) (lf 7010438362724686807048) (lf 3490133) (lf 3490133))) (node (node (lf 125905692565667) (lf 1008892086894460956) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416455883) (lf 1008923970718318650) (lf 120410416455883) (lf 120410416455883)) (node (lf 131957436235950) (lf 1130491477332590612) (lf 131957436235950) (lf 131957436235950)) (node (lf 3506559) (lf 7231844334202947633172) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1597603) (lf 98965106720820) (lf 8191210134026410508308) (lf 1597603)) (node (lf 15503515811) (lf 8043591158634331406380) (lf 15503515811) (lf 15503515811)) (node (lf 130306155323533) (lf 1080989262411497530) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303419363505) (lf 1130496975025029142) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14161207443) (lf 7895909108658213191704) (lf 8560145022098342395936) (lf 14161207443)) (node (lf 16040468655) (lf 1035922480751755308) (lf 16040468655) (lf 16040468655)) (node (lf 12618104419007622332438) (lf 136347898544192) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712016057) (lf 1130500274633703462) (lf 16712016057) (lf 16712016057))) (node (node (lf 88520954929301) (lf 9150539907251877609496) (lf 999913478834339920) (lf 88520954929301)) (node (lf 9076653869361651826838) (lf 981883683269722164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 193520556818464) (lf 9150611998930776129622) (lf 193520556818464) (lf 193520556818464)) (node (lf 3260709) (lf 1103509464806129726) (lf 3260709) (lf 3260709))) (node (node (lf 35736342732825) (lf 85766202408988) (lf 35736342732825) (lf 35736342732825)) (node (lf 55531042021381) (lf 9150593966940080570422) (lf 55531042021381) (lf 55531042021381)) (node (lf 66528037642341) (lf 1103473177297993736) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440993) (lf 8560036922513145774088) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221601413) (lf 116557292929082) (lf 8191102048734865047574) (lf 13221601413)) (node (lf 15637815461) (lf 1008900880973905964) (lf 15637815461) (lf 15637815461)) (node (lf 62128917192781) (lf 1026932871938015296) (lf 62128917192781) (lf 62128917192781)) (node (lf 679987) (lf 1130496975293464602) (lf 679987) (lf 679987))) (node (node (lf 86321931657363) (lf 6715425574329711493144) (lf 8781505953182282924068) (lf 86321931657363)) (node (lf 16174686383) (lf 819754095341912116) (lf 16174686383) (lf 16174686383)) (node (lf 1745049) (lf 9150621000632472748108) (lf 1745049) (lf 1745049)) (node (lf 1720444884563509310) (lf 1130500274902138922) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 6789122479188201341064) (lf 8486529178191163850776) (lf 8560226103384309628990) (lf 6789122479188201341064)) (node (lf 532539) (lf 918834384642457654) (lf 532539) (lf 532539)) (node (lf 7181475939) (lf 1035947768177016922) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 1130525565817438282) (lf 3359031) (lf 3359031))) (node (node (lf 2885984291) (lf 1026906483658850332) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 117653516058682) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175145189) (lf 1130517864806744072) (lf 16175145189) (lf 16175145189)) (node (lf 3211631) (lf 6125039685380314759180) (lf 3211631) (lf 3211631)))) (node (node (node (lf 112711552966797) (lf 136348502523968) (lf 8560226081394077073430) (lf 112711552966797)) (node (lf 58827831861283) (lf 94566456229932) (lf 58827831861283) (lf 58827831861283)) (node (lf 5704933395) (lf 1035945568885194816) (lf 5704933395) (lf 5704933395)) (node (lf 1728691) (lf 1130496975696117792) (lf 1728691) (lf 1728691))) (node (node (lf 7822230220957885309074) (lf 8264961083723387158552) (lf 999890383050162214) (lf 7822230220957885309074)) (node (lf 819754100241744018) (lf 954862082686713908) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15101305051) (lf 9150566961834990714964) (lf 15101305051) (lf 15101305051)) (node (lf 3326211) (lf 1130511270421233712) (lf 3326211) (lf 3326211))) (node (node (lf 18143888236565) (lf 7527046286976412385308) (lf 18143888236565) (lf 18143888236565)) (node (lf 1432179870104240182) (lf 1026920777310011446) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 13134550210374361710628) (lf 9150666047623862812768) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3162439) (lf 828743704423596040) (lf 3162439) (lf 3162439))) (node (node (lf 55528894275619) (lf 954848891365916700) (lf 55528894275619) (lf 55528894275619)) (node (lf 1712265) (lf 1080976068271767610) (lf 1712265) (lf 1712265)) (node (lf 15906676909) (lf 134702523580428) (lf 15906676909) (lf 15906676909)) (node (lf 3449251) (lf 8560145011103226118156) (lf 3449251) (lf 3449251)))) (node (node (node (lf 401417) (lf 119855828156506) (lf 747685503771656224) (lf 401417)) (node (lf 3020251149) (lf 963864886713696300) (lf 3020251149) (lf 3020251149)) (node (lf 186922681647172) (lf 1117015860944044096) (lf 186922681647172) (lf 186922681647172)) (node (lf 7986667575) (lf 1130531060557086752) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782145171) (lf 981868287690801176) (lf 1044936280431722544) (lf 118209782145171)) (node (lf 30239992635415) (lf 8265096207105371308084) (lf 30239992635415) (lf 30239992635415)) (node (lf 1576329145255452762) (lf 1117009264277127252) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 3277079) (lf 16845832262) (lf 3277079) (lf 3277079))) (node (node (lf 990879889489084556) (lf 8486313007608072929308) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4765294659) (lf 8855392018564662329398) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 9150666050922397696102) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424599) (lf 8781325793804024987656) (lf 3424599) (lf 3424599))) (node (node (lf 15369347237) (lf 9150611967044938924060) (lf 15369347237) (lf 15369347237)) (node (lf 113263389532354) (lf 1117010363385823290) (lf 113263389532354) (lf 113263389532354)) (node (lf 131407076245678) (lf 1130500273425743892) (lf 131407076245678) (lf 131407076245678)) (node (lf 83571943931928) (lf 8560009907512451268628) (lf 83571943931928) (lf 83571943931928)))))) (node (node (node (node (node (lf 286739) (lf 83571944439832) (lf 7674593213570546450452) (lf 286739)) (node (lf 125906229502117) (lf 1080949679992946716) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388921925) (lf 119853881704506) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129454063665) (lf 134700107087892) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1204243) (lf 123154363039840) (lf 828759099197227040) (lf 1204243)) (node (lf 95119232770189) (lf 8855419034664868462636) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916693) (lf 1117018059967332416) (lf 14295916693) (lf 14295916693)) (node (lf 16577781943) (lf 1130500274499485732) (lf 16577781943) (lf 16577781943))) (node (node (lf 7896026205551489900678) (lf 1080947480969347096) (lf 999903583229689918) (lf 7896026205551489900678)) (node (lf 11437512784544503578662) (lf 9150539922645040398388) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245099727) (lf 8855419057754612645974) (lf 122610245099727) (lf 122610245099727)) (node (lf 3522841) (lf 138003608961118) (lf 3522841) (lf 3522841))) (node (node (lf 12819112095) (lf 819740897981153308) (lf 12819112095) (lf 12819112095)) (node (lf 14161584323) (lf 8412679167994082541622) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941351) (lf 136347898544234) (lf 135805726941351) (lf 135805726941351)) (node (lf 3440987) (lf 828750301493461000) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630585349) (lf 1116991672695062580) (lf 8560226080294565445652) (lf 4630585349)) (node (lf 11879637157) (lf 810742499382820908) (lf 11879637157) (lf 11879637157)) (node (lf 8707854109071898132620) (lf 1117019159478976570) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9445818464107210014928) (lf 1130507970141470742) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 15944596496403) (lf 8855139800492854706200) (lf 828753601907441700) (lf 15944596496403)) (node (lf 16040452263) (lf 1080958477025542188) (lf 16040452263) (lf 16040452263)) (node (lf 14967038103) (lf 963882477557563468) (lf 14967038103) (lf 14967038103)) (node (lf 2056413) (lf 134701315047462) (lf 2056413) (lf 2056413))) (node (node (lf 10805780631) (lf 9150548914451132366872) (lf 1071984267011932264) (lf 10805780631)) (node (lf 12416639129) (lf 8486529193584326639668) (lf 12416639129) (lf 12416639129)) (node (lf 123710025113761) (lf 1035945570495938646) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227943) (lf 1130517868833275972) (lf 3227943) (lf 3227943))) (node (node (lf 53330676293657) (lf 1008892084880883740) (lf 53330676293657) (lf 53330676293657)) (node (lf 14295802051) (lf 1026920779055136822) (lf 14295802051) (lf 14295802051)) (node (lf 132506789404901) (lf 1130500272620437512) (lf 132506789404901) (lf 132506789404901)) (node (lf 3424613) (lf 936849886690279432) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1122439) (lf 136348502523962) (lf 855785094336987158) (lf 1122439)) (node (lf 15637881009) (lf 1116987273641410604) (lf 15637881009) (lf 15637881009)) (node (lf 15101206735) (lf 963886874261880896) (lf 15101206735) (lf 15101206735)) (node (lf 2007251) (lf 1130511268944838682) (lf 2007251) (lf 2007251))) (node (node (lf 86321931657349) (lf 8264952076524132401176) (lf 101166210400294) (lf 86321931657349)) (node (lf 3959857203) (lf 954862082686664756) (lf 3959857203) (lf 3959857203)) (node (lf 1117015867253227672) (lf 9150666036628746534988) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 141303889133792) (lf 1130514568553513002) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 1270064576834273307) (lf 1035911484293300248) (lf 1071967769371164742) (lf 1270064576834273307)) (node (lf 532525) (lf 1026920777309962294) (lf 532525) (lf 532525)) (node (lf 15504023779) (lf 119855224012890) (lf 15504023779) (lf 15504023779)) (node (lf 3277117) (lf 1130531063778312272) (lf 3277117) (lf 3277117))) (node (node (lf 11208532131) (lf 85770363207708) (lf 11208532131) (lf 11208532131)) (node (lf 179226167271490) (lf 7114063930) (lf 179226167271490) (lf 179226167271490)) (node (lf 1974505) (lf 1103512759717183496) (lf 1974505) (lf 1974505)) (node (lf 3457393) (lf 747674508655378444) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1433735) (lf 1035944471588290644) (lf 1044936278955327514) (lf 1433735)) (node (lf 96218878664867) (lf 7896161321232462676012) (lf 96218878664867) (lf 96218878664867)) (node (lf 14430150867) (lf 1008926169741606976) (lf 14430150867) (lf 14430150867)) (node (lf 2007221) (lf 1103486373048336416) (lf 2007221) (lf 2007221))) (node (node (lf 47832447000599) (lf 981868287690752024) (lf 8560289140584953397286) (lf 47832447000599)) (node (lf 1387137825643986964) (lf 1035926877187342388) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101305037) (lf 8855464092651374805076) (lf 15101305037) (lf 15101305037)) (node (lf 3383707) (lf 1130517867491098672) (lf 3383707) (lf 3383707))) (node (node (lf 2214830093) (lf 774704904928591900) (lf 2214830093) (lf 2214830093)) (node (lf 12819284142) (lf 100064014368822) (lf 12819284142) (lf 12819284142)) (node (lf 9003056068993060733092) (lf 9150621013826612281444) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342663) (lf 8559955857719852957704) (lf 3342663) (lf 3342663))) (node (node (lf 10773348923200854310916) (lf 8855401011470265925660) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 50032947060803) (lf 1026937269984591930) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826572574827) (lf 1130517865075179532) (lf 69826572574827) (lf 69826572574827)) (node (lf 3219847) (lf 7010438369321756573716) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 963856091224653852) (lf 855785094202769428) (lf 1335429)) (node (lf 1368103) (lf 1080949680932519964) (lf 1368103) (lf 1368103)) (node (lf 1495239061920104460) (lf 1026943867054456890) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 13577312605488242360368) (lf 1130531059751780372) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5570224147) (lf 136348502524010) (lf 101165807747104) (lf 5570224147)) (node (lf 1062946280693907620) (lf 1008900882987483180) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9003002017000365523092) (lf 1117019159478976576) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 206716307161192) (lf 1130514568150859812) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 13745439023113) (lf 918817893981454360) (lf 936856486981271620) (lf 13745439023113)) (node (lf 93696104730988573316399126) (lf 8412679166894570913844) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1008928926708973726) (lf 8486511197877514797142) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3277083) (lf 138004682702958) (lf 3277083) (lf 3277083))) (node (node (lf 14966579355) (lf 7896026204447548293148) (lf 14966579355) (lf 14966579355)) (node (lf 1017928978064244931) (lf 9150548930943806783542) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1108013067185963174) (lf 1130484879457419272) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3244383) (lf 8191075019440519381000) (lf 3244383) (lf 3244383)))) (node (node (node (lf 4630814725) (lf 954863185621057590) (lf 720658408449245206) (lf 4630814725)) (node (lf 12416589991) (lf 819749697295401004) (lf 12416589991) (lf 12416589991)) (node (lf 14966989007) (lf 8456585274) (lf 14966989007) (lf 14966989007)) (node (lf 9445818464106941382832) (lf 1130517865746268182) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 29138736029701) (lf 774702702684110872) (lf 8560081973902582349860) (lf 29138736029701)) (node (lf 4362477613) (lf 7527091336166825705524) (lf 4362477613) (lf 4362477613)) (node (lf 14430150809) (lf 9150593979034708475980) (lf 14430150809) (lf 14430150809)) (node (lf 2007277) (lf 1130517866820010022) (lf 2007277) (lf 2007277))) (node (node (lf 101715631349909) (lf 981868290106933272) (lf 8560172060188781084734) (lf 101715631349909)) (node (lf 16711622809) (lf 1035926877456089140) (lf 16711622809) (lf 16711622809)) (node (lf 17248821457) (lf 8412724223781565628506) (lf 17248821457) (lf 17248821457)) (node (lf 3162411) (lf 138002668585030) (lf 3162411) (lf 3162411))) (node (node (lf 88521290514584) (lf 1116978477548388380) (lf 88521290514584) (lf 88521290514584)) (node (lf 14295867589) (lf 1035927978309894198) (lf 14295867589) (lf 14295867589)) (node (lf 16175145191) (lf 1130507969201946632) (lf 16175145191) (lf 16175145191)) (node (lf 3457383) (lf 7674701293364533772296) (lf 3457383) (lf 3457383)))) (node (node (node (lf 145137145552900) (lf 117656804573248) (lf 999900282413105174) (lf 145137145552900)) (node (lf 1044936280432230564) (lf 963864884029161516) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 132506252353741) (lf 116555346772032) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023635) (lf 1130525562596212762) (lf 2023635) (lf 2023635))) (node (node (lf 117110136316053) (lf 8855247886883911794712) (lf 1044936279760633894) (lf 117110136316053)) (node (lf 3959840803) (lf 1026919677798334516) (lf 3959840803) (lf 3959840803)) (node (lf 1558297154224275530) (lf 8265105231896812109908) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3219847) (lf 1130531061228175402) (lf 3219847) (lf 3219847))) (node (node (lf 120407060603027) (lf 1116976278525526040) (lf 1071978764487606342) (lf 120407060603027)) (node (lf 368669) (lf 1116992771199549494) (lf 368669) (lf 368669)) (node (lf 15504007331) (lf 8855464099248444571744) (lf 15504007331) (lf 15504007331)) (node (lf 3350935) (lf 1130531064717836382) (lf 3350935) (lf 3350935))) (node (node (lf 11476983971) (lf 8855355975473992138780) (lf 11476983971) (lf 11476983971)) (node (lf 1468229559387742274) (lf 954875276826345530) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 1630363545429098570) (lf 1130488178260787212) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3424627) (lf 855785093665898508) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1695919) (lf 1035945571099918422) (lf 7010501426313609642016) (lf 1695919)) (node (lf 11678343330) (lf 9150539918246993887276) (lf 11678343330) (lf 11678343330)) (node (lf 14698602707) (lf 1080983764853276736) (lf 14698602707) (lf 14698602707)) (node (lf 8121147479) (lf 134700912394272) (lf 8121147479) (lf 8121147479))) (node (node (lf 1252047979033059346) (lf 83569997725720) (lf 1044936280029069354) (lf 1252047979033059346)) (node (lf 1098979476296319140) (lf 98964502741044) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14832738461) (lf 9150621005030519259220) (lf 14832738461) (lf 14832738461)) (node (lf 3178773) (lf 1130531061630828592) (lf 3178773) (lf 3178773))) (node (node (lf 121506572230797) (lf 810733698726395932) (lf 121506572230797) (lf 121506572230797)) (node (lf 105015575691422) (lf 8486421108292781178934) (lf 105015575691422) (lf 105015575691422)) (node (lf 57731273482311) (lf 125352782151780) (lf 57731273482311) (lf 57731273482311)) (node (lf 3391829) (lf 6124994647185017716744) (lf 3391829) (lf 3391829))) (node (node (lf 12148056227) (lf 8486511165991677591580) (lf 12148056227) (lf 12148056227)) (node (lf 1486246157188956235) (lf 1117009263874179130) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 132507192058063) (lf 1130485979774369812) (lf 132507192058063) (lf 132507192058063)) (node (lf 3408255) (lf 6125039689778361270292) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1597575) (lf 1008900883591462956) (lf 7231979442191768993812) (lf 1597575)) (node (lf 1324114369164140578) (lf 810742495222071340) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 130305886871693) (lf 123153758814266) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192074449) (lf 1103469879702585366) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161191059) (lf 6715317487938654404632) (lf 1071957877122252832) (lf 14161191059)) (node (lf 11879702699) (lf 1035922479409578028) (lf 11879702699) (lf 11879702699)) (node (lf 52232641372183) (lf 8456585280) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018103) (lf 1130534359360454692) (lf 17249018103) (lf 17249018103))) (node (node (lf 1261021641035644936) (lf 8486457120597125791768) (lf 130854232637510) (lf 1261021641035644936)) (node (lf 9076653869361651925158) (lf 8265123228703135580212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843297) (lf 1008923972731666518) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 1130514569895690302) (lf 3178789) (lf 3178789))) (node (node (lf 8191210140627843104918) (lf 819740901202378780) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042086981) (lf 981884782781349942) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243941) (lf 1103469878763061256) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342687) (lf 828753600028393480) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221568645) (lf 1116992772206690358) (lf 828752501456273430) (lf 13221568645)) (node (lf 15637733513) (lf 954857684640153644) (lf 15637733513) (lf 15637733513)) (node (lf 16040845519) (lf 954875276826345536) (lf 16040845519) (lf 16040845519)) (node (lf 974899) (lf 1130491477735243802) (lf 974899) (lf 974899))) (node (node (lf 83417800140907063963435012) (lf 8486276976612030644248) (lf 855774093852000292) (lf 83417800140907063963435012)) (node (lf 1369155863667154988) (lf 8264961099116549947444) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1843413) (lf 9150611993433217990732) (lf 1843413) (lf 1843413)) (node (lf 69826438225983) (lf 1103512761730449446) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805780617) (lf 8855446045267516456984) (lf 1044939574134489150) (lf 10805780617)) (node (lf 3959775259) (lf 9150666023434607001652) (lf 3959775259) (lf 3959775259)) (node (lf 9445746397716005126304) (lf 1008926171754922074) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3178801) (lf 134706147213382) (lf 3178801) (lf 3178801))) (node (node (lf 123156108116120) (lf 963856087936139292) (lf 123156108116120) (lf 123156108116120)) (node (lf 14295801989) (lf 1116992771602710582) (lf 14295801989) (lf 14295801989)) (node (lf 1908967) (lf 1103492968507588616) (lf 1908967) (lf 1908967)) (node (lf 3391851) (lf 1044909887320539144) (lf 3391851) (lf 3391851)))) (node (node (node (lf 9887797121271134789636) (lf 126452897726528) (lf 936831191234428950) (lf 9887797121271134789636)) (node (lf 1044936280432214152) (lf 94565114052652) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 5839167571) (lf 981902372551442496) (lf 5839167571) (lf 5839167571)) (node (lf 2056371) (lf 1130493677161185312) (lf 2056371) (lf 2056371))) (node (node (lf 117110136283269) (lf 819738699360550936) (lf 8560145025396877279270) (lf 117110136283269)) (node (lf 12148170899) (lf 1116991671687921716) (lf 12148170899) (lf 12148170899)) (node (lf 9224371956933029675162) (lf 8855401042256591503444) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3285391) (lf 1103486374122078256) (lf 3285391) (lf 3285391))) (node (node (lf 119857237680274) (lf 6715389547731715719196) (lf 8781695136252470034526) (lf 119857237680274)) (node (lf 69823350956091) (lf 963870381587300406) (lf 69823350956091) (lf 69823350956091)) (node (lf 57731139018789) (lf 1035951068054077536) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178821) (lf 1130534363923857512) (lf 3178821) (lf 3178821))) (node (node (lf 15235113123) (lf 954848890023739420) (lf 15235113123) (lf 15235113123)) (node (lf 1613961) (lf 1026932871938015290) (lf 1613961) (lf 1613961)) (node (lf 16175177933) (lf 1130496974353940492) (lf 16175177933) (lf 16175177933)) (node (lf 3375481) (lf 1044936278015803404) (lf 3375481) (lf 3375481)))) (node (node (node (lf 401421) (lf 1008926172358901850) (lf 8560027928508030550048) (lf 401421)) (node (lf 26941055131661) (lf 8486466138791496826924) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 1035951066443415616) (lf 14698569875) (lf 14698569875)) (node (lf 8523800631) (lf 1130517866417356832) (lf 8523800631) (lf 8523800631))) (node (node (lf 118209782161559) (lf 918817891968090136) (lf 855785096081817648) (lf 118209782161559)) (node (lf 1098979476296204436) (lf 8486421107193269551156) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 69825498701911) (lf 116556689129556) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162391) (lf 138001461477438) (lf 3162391) (lf 3162391))) (node (node (lf 121506572181645) (lf 7896017197248293535772) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362477601) (lf 8412670160794827784246) (lf 4362477601) (lf 4362477601)) (node (lf 57731273252903) (lf 1080990361923174502) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539285) (lf 7231799291609604079624) (lf 3539285) (lf 3539285))) (node (node (lf 125906229436579) (lf 8486529180390187106332) (lf 125906229436579) (lf 125906229436579)) (node (lf 120410282221763) (lf 1026938369496236090) (lf 120410282221763) (lf 120410282221763)) (node (lf 1080995317645164718) (lf 1103472078591655956) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 810731504870522904) (lf 720657308937617428) (lf 810731504870522904) (lf 810731504870522904))))) (node (node (node (node (lf 873787397950718084) (lf 954862086109429812) (lf 8560145015501272629268) (lf 873787397950718084)) (node (lf 12282355879) (lf 8264952087519248678956) (lf 12282355879) (lf 12282355879)) (node (lf 130305886822541) (lf 1117018059967332410) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507191877809) (lf 1103478675795738646) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013756563) (lf 8264843990133075312664) (lf 8781505950983259668512) (lf 12013756563)) (node (lf 11745452199) (lf 1080958476085968940) (lf 11745452199) (lf 11745452199)) (node (lf 12618104422856248573974) (lf 7896161338824648720460) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9445854497302812360888) (lf 134702523793446) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 84122774184073) (lf 954846692342661144) (lf 1044949475108126800) (lf 84122774184073)) (node (lf 9076653868811560468630) (lf 8412724202890844700724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 193520556703776) (lf 1026938371241181270) (lf 193520556703776) (lf 193520556703776)) (node (lf 3309861) (lf 1130531062570352702) (lf 3309861) (lf 3309861))) (node (node (lf 53328528777241) (lf 918820090991296540) (lf 53328528777241) (lf 53328528777241)) (node (lf 11953868503918561476612) (lf 1008906380545622070) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1621357445551800420) (lf 1130494775062216712) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3490145) (lf 828759097586614280) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074183301) (lf 117656804573242) (lf 8560036930209727168534) (lf 11074183301)) (node (lf 12416491657) (lf 1026915279751823404) (lf 12416491657) (lf 12416491657)) (node (lf 6510223437) (lf 1035940071326974016) (lf 6510223437) (lf 6510223437)) (node (lf 1666396739890462770) (lf 1103478676064174106) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 99516071190675) (lf 810731499703140376) (lf 828755801064947750) (lf 99516071190675)) (node (lf 16174686381) (lf 8855256909476329340980) (lf 16174686381) (lf 16174686381)) (node (lf 16711852185) (lf 1035940072937799756) (lf 16711852185) (lf 16711852185)) (node (lf 14093884494345342271550) (lf 138001058709546) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1269787) (lf 1026904285038542872) (lf 8781587032269226901566) (lf 1269787)) (node (lf 483381) (lf 954863182198292534) (lf 483381) (lf 483381)) (node (lf 6778806307) (lf 8855473103149164445786) (lf 6778806307) (lf 6778806307)) (node (lf 3408183) (lf 1130531063375659082) (lf 3408183) (lf 3408183))) (node (node (lf 2886000675) (lf 1035913683047809052) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311429) (lf 119852807749690) (lf 125907840311429) (lf 125907840311429)) (node (lf 16712016101) (lf 1103503963624030216) (lf 16712016101) (lf 16712016101)) (node (lf 3244399) (lf 7674566187574735667212) (lf 3244399) (lf 3244399)))) (node (node (node (lf 94568470126724) (lf 9060728896) (lf 8781587010278994346006) (lf 94568470126724)) (node (lf 1342104577746755618) (lf 8043699245025388494892) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 6107619411) (lf 117654858416192) (lf 6107619411) (lf 6107619411)) (node (lf 9224480056518695862450) (lf 1103478676466827296) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7822230218758660702340) (lf 8855256894083166552088) (lf 1044926379994955814) (lf 7822230218758660702340)) (node (lf 1482805) (lf 963869282075672628) (lf 1482805) (lf 1482805)) (node (lf 14832853205) (lf 8486511196778003169364) (lf 14832853205) (lf 14832853205)) (node (lf 3449251) (lf 134701986136112) (lf 3449251) (lf 3449251))) (node (node (lf 18143888236557) (lf 7822194192156302082076) (lf 18143888236557) (lf 18143888236557)) (node (lf 1432213955031851066) (lf 1035927976698970166) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1603336999258325028) (lf 1080987064327864416) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211591) (lf 7010429355525432049672) (lf 3211591) (lf 3211591))) (node (node (lf 55528894341157) (lf 8265105201110486532124) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638077577) (lf 1117004865827602490) (lf 15638077577) (lf 15638077577)) (node (lf 15906480301) (lf 138001058463756) (lf 15906480301) (lf 15906480301)) (node (lf 3473785) (lf 8781505939988143390732) (lf 3473785) (lf 3473785)))) (node (node (node (lf 663561) (lf 1026943869403299936) (lf 7674593220167616217120) (lf 663561)) (node (lf 3288703013) (lf 8265123224305089069100) (lf 3288703013) (lf 3288703013)) (node (lf 186922681647124) (lf 123153758814272) (lf 186922681647124) (lf 186922681647124)) (node (lf 16712130791) (lf 1130534359092019232) (lf 16712130791) (lf 16712130791))) (node (node (lf 118209782210711) (lf 1008889885857677336) (lf 8781505959779352690736) (lf 118209782210711)) (node (lf 34638307581975) (lf 8412670159695316156468) (lf 34638307581975) (lf 34638307581975)) (node (lf 1576329145188302934) (lf 8265123247394833252438) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 3293463) (lf 138002266783818) (lf 3293463) (lf 3293463))) (node (node (lf 990878240020267148) (lf 810733701947621404) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5033730115) (lf 9150539923744552026166) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118798918) (lf 1080990362862747750) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490135) (lf 5903651732698609958920) (lf 3490135) (lf 3490135))) (node (node (lf 12148056197) (lf 1035913683316555804) (lf 12148056197) (lf 12148056197)) (node (lf 119860593524939) (lf 117656200593466) (lf 119860593524939) (lf 119860593524939)) (node (lf 1974385) (lf 134702523645972) (lf 1974385) (lf 1974385)) (node (lf 954846692946640920) (lf 7674584206371291693076) (lf 954846692946640920) (lf 954846692946640920)))))) (node (node (node (node (node (lf 1161964990027153412) (lf 819740903148535836) (lf 8191102047635353419796) (lf 1161964990027153412)) (node (lf 125905692565637) (lf 1116978477548781596) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921869) (lf 1080983764853276730) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657386792662138960) (lf 1103496267847827476) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1543675923) (lf 1117018060974129252) (lf 7674638256163890004000) (lf 1543675923)) (node (lf 97318390243469) (lf 9150566939844758159404) (lf 97318390243469) (lf 97318390243469)) (node (lf 117112149942421) (lf 125352782102592) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 134702523777060) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026205551422750854) (lf 1116976278525181976) (lf 1044939579503476798) (lf 7896026205551422750854)) (node (lf 11437512784544503578646) (lf 954862085505450036) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245099679) (lf 9150566962934502342742) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162395) (lf 134705745166440) (lf 3162395) (lf 3162395))) (node (node (lf 14966595743) (lf 819740898383806492) (lf 14966595743) (lf 14966595743)) (node (lf 15235326147) (lf 8486466144289054965814) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365787996386) (lf 1117024657439916144) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3473755) (lf 7010483398720960593928) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483134469) (lf 98965107228724) (lf 8781587009179482718228) (lf 2483134469)) (node (lf 12416508069) (lf 819749694074175532) (lf 12416508069) (lf 12416508069)) (node (lf 8707854107422429315212) (lf 126452293746746) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9445818464107210014896) (lf 1130511268676403222) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 29138736029715) (lf 9150287705672744402968) (lf 7010510435711887654948) (lf 29138736029715)) (node (lf 16040583343) (lf 1116987274044571692) (lf 16040583343) (lf 16040583343)) (node (lf 16577650839) (lf 8855401037858544992332) (lf 16577650839) (lf 16577650839)) (node (lf 2105589) (lf 137999849930790) (lf 2105589) (lf 2105589))) (node (node (lf 101715094462601) (lf 963853891597418520) (lf 882809985267433534) (lf 101715094462601)) (node (lf 16711622839) (lf 8855464075059188760628) (lf 16711622839) (lf 16711622839)) (node (lf 15101305041) (lf 1117010363385987158) (lf 15101305041) (lf 15101305041)) (node (lf 3260711) (lf 1103509465208782916) (lf 3260711) (lf 3260711))) (node (node (lf 88521357631641) (lf 1026906483658801180) (lf 88521357631641) (lf 88521357631641)) (node (lf 15369543875) (lf 1035927976967716918) (lf 15369543875) (lf 15369543875)) (node (lf 136904835916005) (lf 134702523547656) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457381) (lf 999900281473581064) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1237127) (lf 9060728890) (lf 882806692101259286) (lf 1237127)) (node (lf 15637815433) (lf 94566456180780) (lf 15637815433) (lf 15637815433)) (node (lf 16174948559) (lf 1008922871206674496) (lf 16174948559) (lf 16174948559)) (node (lf 2007219) (lf 137999044624410) (lf 2007219) (lf 2007219))) (node (node (lf 99516339658901) (lf 8412526029114077249560) (lf 909828290939273254) (lf 99516339658901)) (node (lf 3959873587) (lf 963869282075623476) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 1080976069211586636) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 1130517867088445482) (lf 3162371) (lf 3162371))) (node (node (lf 1270064576834265106) (lf 8855473066865280729112) (lf 999913472794427462) (lf 1270064576834265106)) (node (lf 532509) (lf 1035927976698921014) (lf 532509) (lf 532509)) (node (lf 15369789635) (lf 1080983765792981082) (lf 15369789635) (lf 15369789635)) (node (lf 3211583) (lf 1103512764549021776) (lf 3211583) (lf 3211583))) (node (node (lf 11476967587) (lf 7896125283639350624284) (lf 11476967587) (lf 11476967587)) (node (lf 179227241013314) (lf 131948912050234) (lf 179227241013314) (lf 179227241013314)) (node (lf 2040041) (lf 1130534357481406472) (lf 2040041) (lf 2040041)) (node (lf 3482023) (lf 8191102043237306908684) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1695879) (lf 1117009264881107028) (lf 7674701303260138422298) (lf 1695879)) (node (lf 95669055742114) (lf 8265096202707324796972) (lf 95669055742114) (lf 95669055742114)) (node (lf 14698586323) (lf 1026940568519524416) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 1130507970812559392) (lf 2023543) (lf 2023543))) (node (node (lf 47832446984211) (lf 1008889885857628184) (lf 8781650069469870669862) (lf 47832446984211)) (node (lf 101716973740181) (lf 98963160563764) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101304989) (lf 9150611997831264501844) (lf 15101304989) (lf 15101304989)) (node (lf 3178761) (lf 1103503966308384816) (lf 3178761) (lf 3178761))) (node (node (lf 88521223397525) (lf 8855211860285916020764) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819284126) (lf 7822338321638029361206) (lf 12819284126) (lf 12819284126)) (node (lf 9003074083391570215076) (lf 1035953267077333092) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195211) (lf 8781316786604770230280) (lf 3195211) (lf 3195211))) (node (node (lf 10773348927598900822020) (lf 963856090620674076) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 58829979623499) (lf 1035944469373550650) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574823) (lf 1130525561656688652) (lf 69826572574823) (lf 69826572574823)) (node (lf 3416479) (lf 7674521155976508391444) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597573) (lf 1008892087498440732) (lf 936849887495585812) (lf 1597573)) (node (lf 56628540137507) (lf 1116978477951549468) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912724082829) (lf 1035951066443415610) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657386792259289136) (lf 1103512760522489876) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 10134659219) (lf 1117024658043895920) (lf 936849888300892192) (lf 10134659219)) (node (lf 1062946280693907596) (lf 8486529189186280128556) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1761367) (lf 126452293746752) (lf 1761367) (lf 1761367)) (node (lf 206716307161192) (lf 1130525563267301412) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 18143619768329) (lf 9150503878454858579992) (lf 114361557975110) (lf 18143619768329)) (node (lf 105015777091751) (lf 8486466143189543338036) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008928926708908190) (lf 1008923971389489238) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293467) (lf 1130511271360757822) (lf 3293467) (lf 3293467))) (node (node (lf 12819095703) (lf 8264961085922410414108) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 963870384271835190) (lf 1613893) (lf 1613893)) (node (lf 1108016365787996326) (lf 1103464381204840456) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3277151) (lf 8560009900915381501960) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9463472261) (lf 963870384875814966) (lf 7674566193072293806102) (lf 9463472261)) (node (lf 11879637129) (lf 819749698637578284) (lf 11879637129) (lf 11879637129)) (node (lf 16040730831) (lf 1117024657037197370) (lf 16040730831) (lf 16040730831)) (node (lf 9445818463007429755056) (lf 1130525562327777302) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 46730922074117) (lf 774702703086764056) (lf 855785095276511268) (lf 46730922074117)) (node (lf 62126769446957) (lf 7822239241346715402292) (lf 62126769446957) (lf 62126769446957)) (node (lf 1843415) (lf 1008918475173527628) (lf 1843415) (lf 1843415)) (node (lf 2007261) (lf 1130525563401519142) (lf 2007261) (lf 2007261))) (node (node (lf 10805780629) (lf 8412724187497681911832) (lf 8781532989073698357310) (lf 10805780629)) (node (lf 1116994424628740248) (lf 8855473082258443518004) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 15101206689) (lf 8486511200076538052698) (lf 15101206689) (lf 15101206689)) (node (lf 3195179) (lf 138003608223814) (lf 3195179) (lf 3195179))) (node (node (lf 1008894837821505688) (lf 85770363158556) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 15369609413) (lf 1080963973644107830) (lf 15369609413) (lf 15369609413)) (node (lf 16175145191) (lf 1103489669972656136) (lf 16175145191) (lf 16175145191)) (node (lf 3178857) (lf 8191210127429340741640) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1122437) (lf 119855827861568) (lf 1044936278686892054) (lf 1122437)) (node (lf 1044931881714614408) (lf 1008900880973955116) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 16175079633) (lf 1080980466318344256) (lf 16175079633) (lf 16175079633)) (node (lf 2023603) (lf 1130531060154433562) (lf 2023603) (lf 2023603))) (node (node (lf 99516339626117) (lf 9150395792063801491480) (lf 1071957877524906022) (lf 99516339626117)) (node (lf 92484965266054652776169490) (lf 1035926877187293236) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1558297154224275482) (lf 8412679184486756958292) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227907) (lf 1130534359763107882) (lf 3227907) (lf 3227907))) (node (node (lf 120407194820755) (lf 9150666008041444212760) (lf 1071984262045827142) (lf 120407194820755)) (node (lf 11658630516849915559964) (lf 100064014319670) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1035953273856082082) (lf 9150612004428334268512) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3506497) (lf 1103512765488545886) (lf 3506497) (lf 3506497))) (node (node (lf 12013854883) (lf 9150503880653881835548) (lf 12013854883) (lf 12013854883)) (node (lf 1712325) (lf 963882476215304250) (lf 1712325) (lf 1712325)) (node (lf 1630363545429098538) (lf 1130491476795719692) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3506547) (lf 882806691430170636) (lf 3506547) (lf 3506547)))) (node (node (node (lf 113261375897734) (lf 1080981567373705302) (lf 7231862355198526914592) (lf 113261375897734)) (node (lf 1417261) (lf 8043744281021662281772) (lf 1417261) (lf 1417261)) (node (lf 14430134467) (lf 1117012562409111616) (lf 14430134467) (lf 14430134467)) (node (lf 8121147447) (lf 137999447277600) (lf 8121147447) (lf 8121147447))) (node (node (lf 87421443301523) (lf 1080947480969297944) (lf 7231979454286396899370) (lf 87421443301523)) (node (lf 1098979476296319124) (lf 7822338320538517733428) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1826911) (lf 1035944470984310868) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 1103512762401538096) (lf 3195157) (lf 3195157))) (node (node (lf 88521223348365) (lf 810733699129049116) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362592305) (lf 918834386655871030) (lf 4362592305) (lf 4362592305)) (node (lf 57731273482279) (lf 9150666049822886068324) (lf 57731273482279) (lf 57731273482279)) (node (lf 3424597) (lf 6493929528659879837704) (lf 3424597) (lf 3424597))) (node (node (lf 15369281699) (lf 1008892085552283676) (lf 15369281699) (lf 15369281699)) (node (lf 1486246157188948034) (lf 116556688949306) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 132507192058031) (lf 1130488178797658132) (lf 132507192058031) (lf 132507192058031)) (node (lf 3441023) (lf 828750302298767380) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335443) (lf 1116987274648551468) (lf 855765297758978068) (lf 1335443)) (node (lf 161635054829607) (lf 7822230229749414133804) (lf 161635054829607) (lf 161635054829607)) (node (lf 114912724033677) (lf 1035953265466703930) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192074417) (lf 1130491477466808342) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10403111059) (lf 702645108646051864) (lf 7231979448788838760480) (lf 10403111059)) (node (lf 11879702695) (lf 8855473077860397006892) (lf 11879702695) (lf 11879702695)) (node (lf 12618104422856248672326) (lf 1117024657037197376) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130745) (lf 1130496976098770982) (lf 16712130745) (lf 16712130745))) (node (node (lf 1261025489527685128) (lf 954846691000483864) (lf 936859785516154954) (lf 1261025489527685128)) (node (lf 9076653869361651925142) (lf 8486484157588052852788) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332689952801) (lf 8486529212276024311894) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195173) (lf 1130517868430622782) (lf 3195173) (lf 3195173))) (node (node (lf 1318945) (lf 8855256896282189807644) (lf 1318945) (lf 1318945)) (node (lf 46734412128261) (lf 8412724203990356328502) (lf 46734412128261) (lf 46734412128261)) (node (lf 66527500755045) (lf 1130491476527284232) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375457) (lf 747672309632122888) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10000375941) (lf 100064618856502) (lf 828753600967917590) (lf 10000375941)) (node (lf 12416589989) (lf 963864884029112364) (lf 12416589989) (lf 12416589989)) (node (lf 1071978771065200842) (lf 963882476215304256) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 811091) (lf 1130493676758532122) (lf 811091) (lf 811091))) (node (node (lf 83418980732527781374738436) (lf 774702705905336344) (lf 7674701308757696561188) (lf 83418980732527781374738436)) (node (lf 11879702701) (lf 8412535051706494795828) (lf 11879702701) (lf 11879702701)) (node (lf 16711950549) (lf 1035940071595622476) (lf 16711950549) (lf 16711950549)) (node (lf 1720444884563640414) (lf 1130534359494672422) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12416458905) (lf 9150593950447406153752) (lf 8191264200311683235902) (lf 12416458905)) (node (lf 34638576050203) (lf 1080962875072053300) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 8855464095949909688410) (lf 1859683) (lf 1859683)) (node (lf 3195187) (lf 138004682096710) (lf 3195187) (lf 3195187))) (node (node (lf 1335331) (lf 981870486714056732) (lf 1335331) (lf 1335331)) (node (lf 15369543813) (lf 112155286831162) (lf 15369543813) (lf 15369543813)) (node (lf 136905372803301) (lf 1130514566271811592) (lf 136905372803301) (lf 136905372803301)) (node (lf 3441003) (lf 1071931485487415304) (lf 3441003) (lf 3441003)))) (node (node (node (lf 95118293049477) (lf 9060565056) (lf 1044917583901933590) (lf 95118293049477)) (node (lf 1400875) (lf 1080958476085624876) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 1008923970718318656) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 1103473178908606496) (lf 1859795) (lf 1859795))) (node (node (lf 6641530511650192507012) (lf 7527091320773662916632) (lf 8781505954281794551846) (lf 6641530511650192507012)) (node (lf 12282388643) (lf 98964502691892) (lf 12282388643) (lf 12282388643)) (node (lf 9224371956933029609626) (lf 9150548947436481200212) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293443) (lf 1130507971886301232) (lf 3293443) (lf 3293443))) (node (node (lf 119857371898002) (lf 774704901707366428) (lf 119857371898002) (lf 119857371898002)) (node (lf 69823350956087) (lf 981884780365217846) (lf 69823350956087) (lf 69823350956087)) (node (lf 1603338648727339076) (lf 1117015860944126048) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3195205) (lf 6124985639985762959368) (lf 3195205) (lf 3195205))) (node (node (lf 8338730055520019054755) (lf 8855392004271011168284) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15637979273) (lf 1035940071326974010) (lf 15637979273) (lf 15637979273)) (node (lf 16175177901) (lf 1103478675124649996) (lf 16175177901) (lf 16175177901)) (node (lf 3408249) (lf 7231979437793722482700) (lf 3408249) (lf 3408249)))) (node (node (node (lf 663565) (lf 1035947770123173978) (lf 6494001599448057430048) (lf 663565)) (node (lf 3020251173) (lf 963864885371519020) (lf 3020251173) (lf 3020251173)) (node (lf 1744981) (lf 123152416636992) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 1130525562998865952) (lf 7986798679) (lf 7986798679))) (node (node (lf 100615985488019) (lf 954846689523925016) (lf 882806693846089776) (lf 100615985488019)) (node (lf 1499191) (lf 8855355988668131672116) (lf 1499191) (lf 1499191)) (node (lf 69825364451415) (lf 9150666041026793046100) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211543) (lf 134703329247300) (lf 3211543) (lf 3211543))) (node (node (lf 720662262378037388) (lf 8264952078723155656732) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1441187619047604256) (lf 8486457137089800208438) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029808365607) (lf 1117019159479009382) (lf 61029808365607) (lf 61029808365607)) (node (lf 3359063) (lf 8191029983444245594120) (lf 3359063) (lf 3359063))) (node (node (lf 12148121765) (lf 1026906484061798428) (lf 12148121765) (lf 12148121765)) (node (lf 120410416439491) (lf 117654858416186) (lf 120410416439491) (lf 120410416439491)) (node (lf 131957436039342) (lf 1103473178103300116) (lf 131957436039342) (lf 131957436039342)) (node (lf 819738704125280280) (lf 7674566191972782178324) (lf 819738704125280280) (lf 819738704125280280))))) (node (node (node (node (lf 1089541) (lf 963869285364187188) (lf 7674728321559367811092) (lf 1089541)) (node (lf 15503581351) (lf 8486313016404165951532) (lf 15503581351) (lf 15503581351)) (node (lf 8707854109071898132676) (lf 125352782102586) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057660081) (lf 1130500273559961622) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14161240211) (lf 8412417942723020161048) (lf 7674728328156437577760) (lf 14161240211)) (node (lf 12819226795) (lf 1116987273641803820) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038389123694614) (lf 8486457149184428113996) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056411) (lf 138001058676774) (lf 2056411) (lf 2056411))) (node (node (lf 10268893333) (lf 8043744270026546003992) (lf 1071971072872398928) (lf 10268893333)) (node (lf 12416639157) (lf 8486511179185817124916) (lf 12416639157) (lf 12416639157)) (node (lf 15101321425) (lf 1035945569153761366) (lf 15101321425) (lf 15101321425)) (node (lf 3326245) (lf 1103512763341062206) (lf 3326245) (lf 3326245))) (node (node (lf 53330676293661) (lf 954848888547131420) (lf 53330676293661) (lf 53330676293661)) (node (lf 11953940561512599404548) (lf 8486529194683838267446) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1621361843598311524) (lf 1103475376321282056) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3514795) (lf 855785093397463048) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 119855827861562) (lf 828759098526138390) (lf 13221666949)) (node (lf 15637880997) (lf 1035922479140782124) (lf 15637880997) (lf 15637880997)) (node (lf 7584096337) (lf 112157300195392) (lf 7584096337) (lf 7584096337)) (node (lf 2023669) (lf 1130500273828397082) (lf 2023669) (lf 2023669))) (node (node (lf 99516339626131) (lf 810731500105793560) (lf 828759099599880230) (lf 99516339626131)) (node (lf 131953275027628) (lf 819754096684089396) (lf 131953275027628) (lf 131953275027628)) (node (lf 2040033) (lf 1080976068272013388) (lf 2040033) (lf 2040033)) (node (lf 17249018097) (lf 1130507971483648042) (lf 17249018097) (lf 17249018097))) (node (node (lf 50031738724379) (lf 8855464059666025971736) (lf 8781650082664010203198) (lf 50031738724379)) (node (lf 483373) (lf 963870381587251254) (lf 483373) (lf 483373)) (node (lf 7181492323) (lf 1035947769519194202) (lf 7181492323) (lf 7181492323)) (node (lf 3424567) (lf 1130534361910591562) (lf 3424567) (lf 3424567))) (node (node (lf 3422871587) (lf 85769021030428) (lf 3422871587) (lf 3422871587)) (node (lf 125908377182341) (lf 123151745286202) (lf 125908377182341) (lf 125908377182341)) (node (lf 1908965) (lf 1130525561388253192) (lf 1908965) (lf 1908965)) (node (lf 3285391) (lf 828752500785184780) (lf 3285391) (lf 3285391)))) (node (node (node (lf 112160656171140) (lf 1117004866834595916) (lf 8781695096670051434518) (lf 112160656171140)) (node (lf 1342130966025822242) (lf 8486421102795223040044) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 5839151171) (lf 1080981565829988416) (lf 5839151171) (lf 5839151171)) (node (lf 2040053) (lf 1130500274231050272) (lf 2040053) (lf 2040053))) (node (node (lf 7822230220957885309060) (lf 819738703521300504) (lf 8560199068592405823526) (lf 7822230220957885309060)) (node (lf 3557187621) (lf 981883680853590068) (lf 3557187621) (lf 3557187621)) (node (lf 14832853197) (lf 9150593983432754987092) (lf 14832853197) (lf 14832853197)) (node (lf 3482023) (lf 138000521019440) (lf 3482023) (lf 3482023))) (node (node (lf 15944730714125) (lf 7895981168451274506268) (lf 15944730714125) (lf 15944730714125)) (node (lf 1432213955031851062) (lf 100062672191542) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 1603338648727093284) (lf 1117015861346893920) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3227975) (lf 666607516339306504) (lf 3227975) (lf 3227975))) (node (node (lf 55528894275589) (lf 8412679153700431380508) (lf 55528894275589) (lf 55528894275589)) (node (lf 1908873) (lf 112158642372666) (lf 1908873) (lf 1908873)) (node (lf 1080994217999302828) (lf 1130507969470382092) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3506553) (lf 6124994653782087483412) (lf 3506553) (lf 3506553)))) (node (node (node (lf 401441) (lf 1035951068658057312) (lf 8191102054232423186464) (lf 401441)) (node (lf 26941055082509) (lf 8412697176895033917484) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531270608053633044) (lf 1035953265466703936) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130775) (lf 1130494776941264932) (lf 16712130775) (lf 16712130775))) (node (node (lf 6715326495144419672198) (lf 1026904284635594776) (lf 882809992917844030) (lf 6715326495144419672198)) (node (lf 65425170161687) (lf 8486457135990288580660) (lf 65425170161687) (lf 65425170161687)) (node (lf 123710025195727) (lf 8412697199984778100822) (lf 123710025195727) (lf 123710025195727)) (node (lf 3408153) (lf 134704134553680) (lf 3408153) (lf 3408153))) (node (node (lf 990879889489035404) (lf 8855247889082935050268) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5570601027) (lf 954863185017077814) (lf 5570601027) (lf 5570601027)) (node (lf 108203214782563847118798886) (lf 1117019159881777254) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539287) (lf 828747002958528520) (lf 3539287) (lf 3539287))) (node (node (lf 15369412773) (lf 8855473069064303984668) (lf 15369412773) (lf 15369412773)) (node (lf 119860459299010) (lf 1008926169741606970) (lf 119860459299010) (lf 119860459299010)) (node (lf 62129856913489) (lf 138001058529300) (lf 62129856913489) (lf 62129856913489)) (node (lf 963853892201398296) (lf 828753600833699860) (lf 963853892201398296) (lf 963853892201398296)))))) (node (node (node (node (node (lf 1106053) (lf 85770967138332) (lf 828759098391920660) (lf 1106053)) (node (lf 125906229436549) (lf 85770363551772) (lf 125906229436549) (lf 125906229436549)) (node (lf 42336231399437) (lf 1117012562409111610) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792662138928) (lf 1130525562193559572) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1812111379) (lf 1117019160485757030) (lf 855785095008075808) (lf 1812111379)) (node (lf 130304007577741) (lf 981879285223211052) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832803989) (lf 126450951569472) (lf 14832803989) (lf 14832803989)) (node (lf 1117028512710705334) (lf 138001058660388) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1253401) (lf 83571339952152) (lf 1071961177267748926) (lf 1253401)) (node (lf 11437512780695877238806) (lf 8043744285419708792884) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008928926708973774) (lf 981902374967394390) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3195163) (lf 138004280049768) (lf 3195163) (lf 3195163))) (node (node (lf 10671579287) (lf 7527091322972686172188) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 963870382929657910) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394278) (lf 1130480481410842632) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490139) (lf 7231844327605877866504) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483200005) (lf 100064618299446) (lf 6125039690877872898070) (lf 2483200005)) (node (lf 11208532105) (lf 819749694476828716) (lf 11208532105) (lf 11208532105)) (node (lf 8707854109071898083468) (lf 131948912394298) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8892402629997261095088) (lf 137998776188950) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 29139004497941) (lf 702645113209454616) (lf 8560054952304818077732) (lf 29139004497941)) (node (lf 8781505959783715651750) (lf 819754092120686644) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1108007568553951382) (lf 9150548943038434689100) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105581) (lf 1130514568285077542) (lf 2105581) (lf 2105581))) (node (node (lf 10268893321) (lf 8265123213309972791320) (lf 7674728344649111994430) (lf 10268893321)) (node (lf 12416622745) (lf 9150611980239078457396) (lf 12416622745) (lf 12416622745)) (node (lf 15101304993) (lf 1080981566769725526) (lf 15101304993) (lf 15101304993)) (node (lf 3309863) (lf 138002265882694) (lf 3309863) (lf 3309863))) (node (node (lf 123705863954589) (lf 85769020981276) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907840311491) (lf 8855473083357955145782) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638257893) (lf 138001058430984) (lf 15638257893) (lf 15638257893)) (node (lf 3506533) (lf 1044936277747367944) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1368199) (lf 112159246352448) (lf 101165136658454) (lf 1368199)) (node (lf 15637880969) (lf 918828887084367916) (lf 15637880969) (lf 15637880969)) (node (lf 15101206733) (lf 1026937269984591936) (lf 15101206733) (lf 15101206733)) (node (lf 2056439) (lf 1130514567479771162) (lf 2056439) (lf 2056439))) (node (node (lf 117108525703317) (lf 8486313005409049673752) (lf 936849888703545382) (lf 117108525703317)) (node (lf 3691405347) (lf 981883680853540916) (lf 3691405347) (lf 3691405347)) (node (lf 52232909905947) (lf 1117004866230616140) (lf 52232909905947) (lf 52232909905947)) (node (lf 3187075) (lf 1130525563669954602) (lf 3187075) (lf 3187075))) (node (node (lf 87421711769747) (lf 1035911485635477528) (lf 1071971067906097222) (lf 87421711769747)) (node (lf 434221) (lf 100062672142390) (lf 434221) (lf 434221)) (node (lf 15369789603) (lf 1117012562812010586) (lf 15369789603) (lf 15369789603)) (node (lf 3244351) (lf 1130534362313244752) (lf 3244351) (lf 3244351))) (node (node (lf 12013838499) (lf 8412634117704157593628) (lf 12013838499) (lf 12013838499)) (node (lf 1468229559387742274) (lf 136347495432250) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 61030076801067) (lf 1130484879725854732) (lf 61030076801067) (lf 61030076801067)) (node (lf 3359091) (lf 8560054939110678544396) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1433759) (lf 116557293273172) (lf 1044919782925189146) (lf 1433759)) (node (lf 11678351531) (lf 8412670155297269645356) (lf 11678351531) (lf 11678351531)) (node (lf 14295916739) (lf 1035947767908483136) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 1103489671583268896) (lf 8523817079) (lf 8523817079))) (node (node (lf 1252030384833749010) (lf 1026904284635545624) (lf 8560081977201117233194) (lf 1252030384833749010)) (node (lf 99517816152213) (lf 1080962874132135988) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832804045) (lf 1035944469642133588) (lf 14832804045) (lf 14832804045)) (node (lf 3211529) (lf 1130525564072607792) (lf 3211529) (lf 3211529))) (node (node (lf 88521223397517) (lf 9150359765465805717532) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819218590) (lf 7896125297933001785398) (lf 12819218590) (lf 12819218590)) (node (lf 9003074085041038983332) (lf 1080989262411546724) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391821) (lf 5903633718300100444168) (lf 3391821) (lf 3391821))) (node (node (lf 10773348927599370608644) (lf 8486484144393913319452) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 58829979607107) (lf 116555346772026) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324327) (lf 1103509461450686476) (lf 69826438324327) (lf 69826438324327)) (node (lf 3359103) (lf 8191029990041315360788) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204359) (lf 1116978478555529244) (lf 999900282278887444) (lf 1204359)) (node (lf 161631833481250) (lf 6715425585324827770924) (lf 161631833481250) (lf 161631833481250)) (node (lf 112713566560397) (lf 123152416636986) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192107217) (lf 1130534358286712852) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10403094675) (lf 136348502573176) (lf 999900283084193824) (lf 10403094675)) (node (lf 1062944631225090188) (lf 9150611975841031946284) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232641470487) (lf 131948912394304) (lf 52232641470487) (lf 52232641470487)) (node (lf 25233924214) (lf 1103509463061299236) (lf 25233924214) (lf 25233924214))) (node (node (lf 18143619751945) (lf 8265096191712208519192) (lf 122058139484230) (lf 18143619751945)) (node (lf 105015777091735) (lf 8855401024664405458996) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008928926440472734) (lf 8855446079352376918102) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3326235) (lf 134702925660222) (lf 3326235) (lf 3326235))) (node (node (lf 14966579351) (lf 8412535038512355262492) (lf 14966579351) (lf 14966579351)) (node (lf 55530505150531) (lf 8486484158687564480566) (lf 55530505150531) (lf 55530505150531)) (node (lf 1108016365720846502) (lf 1130485978969063432) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3293535) (lf 828752500516749320) (lf 3293535) (lf 3293535)))) (node (node (node (lf 10000343173) (lf 1008906381149601846) (lf 8191075027137100775446) (lf 10000343173)) (node (lf 15637815463) (lf 94562295431212) (lf 15637815463) (lf 15637815463)) (node (lf 14966972619) (lf 131949851967546) (lf 14966972619) (lf 14966972619)) (node (lf 974947) (lf 1103509462121775126) (lf 974947) (lf 974947))) (node (node (lf 46732801155093) (lf 7822194189957278826520) (lf 936849888569327652) (lf 46732801155093)) (node (lf 7583703085) (lf 7896026217641687826484) (lf 7583703085) (lf 7583703085)) (node (lf 2040023) (lf 8486529206778466173004) (lf 2040023) (lf 2040023)) (node (lf 1941725) (lf 1103509463195516966) (lf 1941725) (lf 1941725))) (node (node (lf 12416393365) (lf 8486511163792654336024) (lf 936853181466984510) (lf 12416393365)) (node (lf 4228341803) (lf 9150620987438333214772) (lf 4228341803) (lf 4228341803)) (node (lf 17248821409) (lf 8855446081551400173658) (lf 17248821409) (lf 17248821409)) (node (lf 3244331) (lf 134705744511046) (lf 3244331) (lf 3244331))) (node (node (lf 123156108132508) (lf 918820090991345692) (lf 123156108132508) (lf 123156108132508)) (node (lf 13758931077) (lf 1116992771199942710) (lf 13758931077) (lf 13758931077)) (node (lf 16712016103) (lf 134699301781512) (lf 16712016103) (lf 16712016103)) (node (lf 3309929) (lf 8560145008904202862600) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1253513) (lf 123154362794048) (lf 1071957876451164182) (lf 1253513)) (node (lf 1044936279761125512) (lf 1026915279751872556) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1080987069898670284) (lf 1117009263874179136) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2056419) (lf 1130534358689366042) (lf 2056419) (lf 2056419))) (node (node (lf 117108525670533) (lf 810731504266543128) (lf 7231979452087373643814) (lf 117108525670533)) (node (lf 12282405043) (lf 98963160514612) (lf 12282405043) (lf 12282405043)) (node (lf 122610245001371) (lf 8486466160781729382484) (lf 122610245001371) (lf 122610245001371)) (node (lf 3252619) (lf 134702523875376) (lf 3252619) (lf 3252619))) (node (node (lf 86871888846994) (lf 1116976278928293912) (lf 8781695125257353756746) (lf 86871888846994)) (node (lf 1564735) (lf 918834384642506806) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 1026943868799320160) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 1130534363252768862) (lf 3522881) (lf 3522881))) (node (node (lf 15235080355) (lf 8412670146501176623132) (lf 15235080355) (lf 15235080355)) (node (lf 14027366537) (lf 981896874993221690) (lf 14027366537) (lf 14027366537)) (node (lf 1630361895557480490) (lf 1130493675819008012) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3539315) (lf 909828289194442764) (lf 3539315) (lf 3539315)))) (node (node (node (lf 106505) (lf 1117010364392734806) (lf 738678304516898848) (lf 106505)) (node (lf 26941055131685) (lf 8265105209906579554348) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134419) (lf 119855223881792) (lf 14430134419) (lf 14430134419)) (node (lf 8523800679) (lf 1130514567882424352) (lf 8523800679) (lf 8523800679))) (node (node (lf 100615582834835) (lf 1116976278525132824) (lf 7674701312056231444522) (lf 100615582834835)) (node (lf 9002839869819446395028) (lf 7896125296833490157620) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332690034775) (lf 1080980466318524500) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227925) (lf 1130534360165761072) (lf 3227925) (lf 3227925))) (node (node (lf 121506840682645) (lf 7527082315773431414812) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362592289) (lf 9150503894947532996662) (lf 4362592289) (lf 4362592289)) (node (lf 61029942616135) (lf 1080989263351119972) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473749) (lf 828744803935240200) (lf 3473749) (lf 3473749))) (node (node (lf 99517413499043) (lf 8855446047466539712540) (lf 99517413499043) (lf 99517413499043)) (node (lf 113813212455107) (lf 981902372551442490) (lf 113813212455107) (lf 113813212455107)) (node (lf 131957436235982) (lf 1103469879568367636) (lf 131957436235982) (lf 131957436235982)) (node (lf 3473791) (lf 7010483405318030360596) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1597587) (lf 98965106671668) (lf 7674701299961603538964) (lf 1597587)) (node (lf 12282290339) (lf 7896017206044386557996) (lf 12282290339) (lf 12282290339)) (node (lf 121510062301325) (lf 125351439925306) (lf 121510062301325) (lf 121510062301325)) (node (lf 141303419363537) (lf 1130494776001740822) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12013723795) (lf 702645109048705048) (lf 7674701306558673305632) (lf 12013723795)) (node (lf 12819243183) (lf 9150620983040286703660) (lf 12819243183) (lf 12819243183)) (node (lf 12618104422856248672278) (lf 131949851967552) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018041) (lf 1103478676869480486) (lf 17249018041) (lf 17249018041))) (node (node (lf 1261025489527668744) (lf 8855392002071987912728) (lf 1044946176573243466) (lf 1261025489527668744)) (node (lf 9076626847213796245654) (lf 8855419039062914973748) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 193520556818512) (lf 8855464093750886432854) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227941) (lf 1130525565012131902) (lf 3227941) (lf 3227941))) (node (node (lf 2214830105) (lf 819740902544556060) (lf 2214830105) (lf 2214830105)) (node (lf 55530505150469) (lf 1008906379203444790) (lf 55530505150469) (lf 55530505150469)) (node (lf 66528037642343) (lf 1130493675550572552) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408225) (lf 8191102041038283653128) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074117765) (lf 9060220986) (lf 7674593214670058078230) (lf 11074117765)) (node (lf 11879620745) (lf 981879282807029804) (lf 11879620745) (lf 11879620745)) (node (lf 1712209) (lf 1008918473160097856) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 1130494776270176282) (lf 811059) (lf 811059))) (node (node (lf 83418980840616371454885892) (lf 9150359763266782461976) (lf 8560145024297365651492) (lf 83418980840616371454885892)) (node (lf 132503030849709) (lf 8486322028001467220020) (lf 132503030849709) (lf 132503030849709)) (node (lf 2040021) (lf 8855473095452583051340) (lf 2040021) (lf 2040021)) (node (lf 1720444884563640382) (lf 1103478677137915946) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12416393353) (lf 1008889887871205400) (lf 8191291221909447508030) (lf 12416393353)) (node (lf 11584834533905444192282) (lf 100059853570102) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6913040483) (lf 1026940570264436826) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 1130517869235929162) (lf 3391797) (lf 3391797))) (node (node (lf 2617548835) (lf 1008892084880932892) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 116553870213178) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175145189) (lf 1103496267042521096) (lf 16175145189) (lf 16175145189)) (node (lf 3457387) (lf 8559964867118130970636) (lf 3457387) (lf 3457387)))) (node (node (node (lf 112711552835717) (lf 131950455947328) (lf 1071939182068809750) (lf 112711552835717)) (node (lf 58827831877675) (lf 1116987273641459756) (lf 58827831877675) (lf 58827831877675)) (node (lf 5704933443) (lf 1026938369496236096) (lf 5704933443) (lf 5704933443)) (node (lf 1859763) (lf 1130494776672829472) (lf 1859763) (lf 1859763))) (node (node (lf 7822122132367603810436) (lf 7822239225953552613400) (lf 909818389160575014) (lf 7822122132367603810436)) (node (lf 12282388627) (lf 918833285130879028) (lf 12282388627) (lf 12282388627)) (node (lf 9224362949183415074970) (lf 8265123246295321624660) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3318163) (lf 1103489672657010736) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 774704902110019612) (lf 1286173) (lf 1286173)) (node (lf 69823216705591) (lf 1008906378532094006) (lf 69823216705591) (lf 69823216705591)) (node (lf 1603338648727339044) (lf 123153758896224) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3342661) (lf 6493920521460625080328) (lf 3342661) (lf 3342661))) (node (node (lf 1351717) (lf 9150539909450900865052) (lf 1351717) (lf 1351717)) (node (lf 1908945) (lf 112157300195386) (lf 1908945) (lf 1908945)) (node (lf 15906676941) (lf 1130500272888872972) (lf 15906676941) (lf 15906676941)) (node (lf 3424633) (lf 8191210129628363997196) (lf 3424633) (lf 3424633)))) (node (node (node (lf 270345) (lf 1117012563415990362) (lf 828753601639006240) (lf 270345)) (node (lf 24741897609229) (lf 9150548925446248644652) (lf 24741897609229) (lf 24741897609229)) (node (lf 46734814781461) (lf 1080987063388209216) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798647) (lf 1103509462792863776) (lf 7986798647) (lf 7986798647))) (node (node (lf 118208171532435) (lf 963853888912883736) (lf 936849889374634032) (lf 118208171532435)) (node (lf 34638307680295) (lf 918833288486420532) (lf 34638307680295) (lf 34638307680295)) (node (lf 1576312652513886294) (lf 1080980467258097748) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3227927) (lf 16443179078) (lf 3227927) (lf 3227927))) (node (node (lf 990879889489084564) (lf 8412526031313100505116) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1597507) (lf 954863183674900534) (lf 1597507) (lf 1597507)) (node (lf 56631493189671) (lf 126452293779558) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408215) (lf 8559964864919107715080) (lf 3408215) (lf 3408215))) (node (node (lf 11611185285) (lf 8855464061865049227292) (lf 11611185285) (lf 11611185285)) (node (lf 981897982156300482) (lf 1080981565829988410) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1080995317645164718) (lf 1103478675661520916) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 83571943882776) (lf 8191075026037589147668) (lf 83571943882776) (lf 83571943882776))))) (node (node (node (node (lf 1409359877) (lf 1008905281637974068) (lf 936830091722801172) (lf 1409359877)) (node (lf 15503646887) (lf 8855247897879028072492) (lf 15503646887) (lf 15503646887)) (node (lf 8117504253868195217548) (lf 126450951569466) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789224625) (lf 134702523662358) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7748434236364146507923) (lf 8486204919017992585240) (lf 936836688792567840) (lf 7748434236364146507923)) (node (lf 16040452267) (lf 94566456573996) (lf 16040452267) (lf 16040452267)) (node (lf 14430134423) (lf 8043744298613848326220) (lf 14430134423) (lf 14430134423)) (node (lf 2105595) (lf 1103486373450989606) (lf 2105595) (lf 2105595))) (node (node (lf 88520954929289) (lf 8265105198911463276568) (lf 1044957171689521246) (lf 88520954929289)) (node (lf 101717107974297) (lf 8855446060660679245876) (lf 101717107974297) (lf 101717107974297)) (node (lf 17248821471) (lf 8855473100950141190230) (lf 17248821471) (lf 17248821471)) (node (lf 3162407) (lf 1130534361105285182) (lf 3162407) (lf 3162407))) (node (node (lf 4362346521) (lf 963856087936090140) (lf 4362346521) (lf 4362346521)) (node (lf 11953940565910645915652) (lf 1026920777712959542) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621361844068098150) (lf 1130496974085505032) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3375461) (lf 882806691161735176) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221798021) (lf 123154362794042) (lf 792716002487304214) (lf 13221798021)) (node (lf 15637717129) (lf 94565114003500) (lf 15637717129) (lf 15637717129)) (node (lf 14027448525) (lf 1080976068271767616) (lf 14027448525) (lf 14027448525)) (node (lf 2056437) (lf 138001058578458) (lf 2056437) (lf 2056437))) (node (node (lf 117108525670547) (lf 7527082313574408159256) (lf 855785095410728998) (lf 117108525670547)) (node (lf 1466419) (lf 98960341942324) (lf 1466419) (lf 1466419)) (node (lf 1843353) (lf 1117004865827848268) (lf 1843353) (lf 1843353)) (node (lf 17249018081) (lf 1130511270018580522) (lf 17249018081) (lf 17249018081))) (node (node (lf 1270046982634954770) (lf 9150611964845915668504) (lf 8781695118660283990078) (lf 1270046982634954770)) (node (lf 483357) (lf 981884780365168694) (lf 483357) (lf 483357)) (node (lf 7181459523) (lf 1080983764853407834) (lf 7181459523) (lf 7181459523)) (node (lf 3522871) (lf 1130525566220091472) (lf 3522871) (lf 3522871))) (node (node (lf 6644097059) (lf 1080949679992602652) (lf 6644097059) (lf 6644097059)) (node (lf 8412670172895966150788) (lf 125351036977210) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712081641) (lf 1103509461182251016) (lf 16712081641) (lf 16712081641)) (node (lf 3375473) (lf 8560027917512914272268) (lf 3375473) (lf 3375473)))) (node (node (node (lf 112161729912964) (lf 963886877550231636) (lf 7674566195271317061658) (lf 112161729912964)) (node (lf 1342130966965354539) (lf 8855355984270085161004) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 5839151123) (lf 1117010363385823296) (lf 5839151123) (lf 5839151123)) (node (lf 2007269) (lf 134702523744288) (lf 2007269) (lf 2007269))) (node (node (lf 1237015) (lf 83567179153432) (lf 8781559997477323096102) (lf 1237015)) (node (lf 3557187605) (lf 1008905279020466228) (lf 3557187605) (lf 3557187605)) (node (lf 14832853149) (lf 1008922873220038740) (lf 14832853149) (lf 14832853149)) (node (lf 3514795) (lf 1130514568956166192) (lf 3514795) (lf 3514795))) (node (node (lf 18143888187405) (lf 8412490002516081475612) (lf 18143888187405) (lf 18143888187405)) (node (lf 1432213954964701238) (lf 1080963973643763766) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 9003074085041039229124) (lf 1035953265735155812) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260743) (lf 7674512142180183867400) (lf 3260743) (lf 3260743))) (node (node (lf 10773132750418740527108) (lf 8486466129995403804700) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127557309071496) (lf 963886874261880890) (lf 127557309071496) (lf 127557309071496)) (node (lf 1957999) (lf 137998105100300) (lf 1957999) (lf 1957999)) (node (lf 3539321) (lf 6493929535256949604372) (lf 3539321) (lf 3539321)))) (node (node (node (lf 663585) (lf 1080987064931844192) (lf 828755800662294560) (lf 663585)) (node (lf 97318390292645) (lf 8486484153190006341676) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531270608053633044) (lf 125351439925312) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130743) (lf 1130496975964553252) (lf 16712130743) (lf 16712130743))) (node (node (lf 7895918115861830975622) (lf 1035911484024553496) (lf 104465953243198) (lf 7895918115861830975622)) (node (lf 65424633159703) (lf 954862084163272756) (lf 65424633159703) (lf 65424633159703)) (node (lf 123710025195679) (lf 8486484176279750525014) (lf 123710025195679) (lf 123710025195679)) (node (lf 3424537) (lf 138002669437008) (lf 3424537) (lf 3424537))) (node (node (lf 10805829787) (lf 9150395794262824747036) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 8043744286519220420662) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777063) (lf 1117024657037197418) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359067) (lf 6051252706886319079432) (lf 3359067) (lf 3359067))) (node (node (lf 15369281669) (lf 9150620974244193681436) (lf 15369281669) (lf 15369281669)) (node (lf 119860593516738) (lf 1026940568519524410) (lf 119860593516738) (lf 119860593516738)) (node (lf 62129856913457) (lf 1130507970007253012) (lf 62129856913457) (lf 62129856913457)) (node (lf 1008889888475185176) (lf 7010510426915794632724) (lf 1008889888475185176) (lf 1008889888475185176)))))))
set_option maxRecDepth 524288 in
private def p34536 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47a471e820f01121c9436986f901ce041c0858df9242b05b40d5520f95020b0c8fe91f723c63b440168e991d7206ec350869f0c9e191c31f8247047618942c38eeb1d061584145857100be084439186cf0f76483c77185fd152a17a4909c2571841483e20a840d1db23b7c2a985c91abd47de70e91fd05862a0474c806700d206440c481831dce38f472e808900fe01dc7718da3242247dc11d8eeb0ae2483a908c6530c8e0c5c1b1520f805a1a8474181b704221c8439386cb0dae1b243b0920f00320ddc1358005051600ac02f84151db1483e34e83ff1dbe3b74906c37f0797124c1e5520b842248262bc8edca40f005413551f7848e47da902c29d04d5480e8f28e5ca3fb0d8c5408dd723fa060c0388e5ca3fb47f47718dd70ca6191c0388e5d24060c5c1919200a407375c0378da3023e480629681b0a3ff10a476f8edd0b920dfc26483eca3fb01d46eb51fb8af20f228fcc52103612a6e54a91fb15352a0654091f8a3f7179c55151f9861a3b446edc0731bb547de72e80771b4547c6214806c95032a041128a81044e47c476846f78fa21bda8facc97191e179c64451f38b5618928f8c0791b4d47b604080791b712a061508a8106cd29760b68a5c8de71f843794a8183062a04741807d1ca52a060c18a811cba01dc6d182311da12a0616182a1238e47b40c18189032201a4350828b04de1a7403e8081150239cc8e28e6ea3df124c07551ed861a3aea385c7bd0e152a0634e85c9150201f471984c91ce9471e0e5826a8587471c161430d861a0d8a8f1c29d06cd0b0e1618eef239e39ec03b8dc5238606341b186530c8e090418b42c3a3c60b0c35082a905160a7403e916d1cf547ae8e591e985ea0d8a8e3d1c706c5479e1508316a3cb059c8b251e3a3c647946e251e3a3c60b0c14280791ddd479611d8f0a8e3f1f8438f51e39bd20b0c8ee91cf00e239ea8f0c7e30e0d4776350828d05220a748ee51df852247760e2826aa3b71f843ac51cf8306470e14b836685870b0c78551658d3a0542161c2c322da39ec8b28eef048201dc6e2516d83060d9a8b2c07d1cf52a1e0c491c88f87023407e42c3a3a23b3416182971dde09bc3e18e929507083c53cc6f90f7a1c923e1c23b00f23712376c7e30dd90b0e1b191c30d3a0b0c54387c306ce0a841b191d11d9a194c323834f1c620c5c8e783250ce22a1435b916522c11f0e34e86510c8e06440c68f4f1c623cd4253849314d90b0e1b191c323a23b345418a7906ce0a841b18a9f148a1f0c8d886530c8e38c418b91cf064a0c7422d8aa5144619ac8b082c322da1f4c8ebc7e90f8d29e63288647032206347a78e311e6a129c2498a78a38b10341fd4a83a38a2a0c34e8e3123ae3d3c1b3806b053a1444766848d239f476c0418089239d475e7188a830d3a13d48eb84c91c9e05548e880831d9a476e1b1836705ea0a840758eb523b31bec0dd820f0dae1c9a8ebc4f509da2a0c34e86510c8e3cf48e884a71d9a28d41998e4f02aa005c1ff806b06cd2a0e351869f0d3a19443238069032206340c481831e9e393c73d84f509e213245418f3d07f6129c4ae8a6f02f2103429951d58fd61ece3f287b2a3a71a7454e51d1853a099a8e6c30f06c5472e0dd820e8f871f0c1b14a9d812a0552541c15702b2056c7078de914bb00d402d47c38f861a7c323863f0b760c9434d47c38b7a297236ec6dd0f85297e8b2868a94bb1a8434f864f0c7e157c54e8a5d14be0f343114a5d9ea618fc350864f0abe191c2cb858514b9297e34e8a9b15060eb41d291cb14bd297634e8a9314fe0eb41d291cb14b92a76327863f0d42157c34e8a85153a0eb41d291cca39f472472751cd94c2472e1fe83e51e79472634e8154a2d3199c8b451c7861a3c2a8e2c36323870c3c7854365888e188a1b1c36500ce0d8a39fc2a50bf21b860348366839f1b8439f41cd839a073c32d51c184160c0a8dfc47b237b1dc434786df8dbe1f72371c6e30fcd46ee0cd851881e703cc18b51b98cce1ae239bc7e50e6d46de33191b68dc71b8c3e9868ea36f0b3c17651b580d6143a8d8d1b1147546ce32e86bd0b821a6a8d8c339149d46be8cf8518a35b199c34751ab838e006a8d4c1a30a31469e3b6847aa34b19cc35c47398fd21ce28d1c5bf0c45468628b919f8ed61f943cb519d81c60c123e5c7cb0c751db63ec876c8e031b7c380519b8ed21dfe3f4877e8db71b6c39e8304a3331da43bac7e90ee9465e32d854d802a005c2a651958cf2038c24b5193853609923dfc7e70fd21efa8c8c517231f1f5c3ec8798a31b19cc1aa8302a317114c23c4cb39966462c2c985991971462e6618595196d32ce6598cb10b2e32ba8c4cbd317b616645ec51878f7a1be20e4c0650035071e0e381c90cb546160c09183823e06aa8c0c6230c5a0a64219806ca2ff13148bc917aa2fb138c21341af80c206ba298c5db0d6114a629885290d6145ee6da84c91b79142e33181fd0acd141e28580690a0d45e60c28523085614328bbc4eb0d6145d614f8266a2e71a342ab91718faa1e863f287a0a2df138c358516d8a7218ea8b5c44300d945a634691678d6e45963e991638fd21f9a8b0c66b0d1d457e336868ea2bb457419c8345135145764df833f1789456e1a2834b14a925964df834312c9456623384690035455e0e5829b04414556277845b0995) (ReplayFast.packedGroup 6 0x87c72685611aee164c6b552218c7e193c350823504860c9472685611b0616646b551f782ba474c720921324360ad415d86530c8e488410f8313048647dc72652218be248ac7275213a3a639040ae8a9f953e0d4c52951d382ba194c3238e9123a608ac18d92132437486c1a883571925486e5d8835316b9484e8e9824302ba3c6c19c91f78c9e18fc11a86a104861584115864714a631fc15d8c8f0b26162c64351d39d22194c323831502ba474c5ae8c9306ae3bca8e9c6530c8e0c540ae8ef306a60d445d8415d8ca6191c6158a3f05760ad46138bc302ba474c7489213062a47da909cc27185618fc329864f0c8e1a84115823504860c6c2b08b47182e0d5478d85930b16307a8e9cc2b0c7e193c3508e4106aa2d1c71f823504860c9472685611852166460b415d86ce062471f91cf1c663a2c914824102ba474c475520b867a482a908c355168d482e1a18bc2a3ef2d1c1aa8ef2a3a738440868d90a39b3a2c8bdc18906cd3cc633884f30d713be60bf91e49d7f16548b94e91830e474a0a9c69d011e05a40a94e8b854a0a5c14147e78fd21f9c8dc4e7f9c7217247234dcfa2f636426e3c69d0d3e1a848bc84330c5a17d268ed1f7062d0dae32786471a390c3e216806c82bf10cc286415d831a0c3c1b5415982ba057c6e381591b95057e0af815b1bd905766f88e3302ba373268ec5f90bea1cae2d6858a8d9f1f8439542af855e373c6e946cb8216039a1f5c07900e6361a157c27d04e639fa141ca8107d60abc91082831502484415783eb0d9608ec90d823b0d9d2a6e2b885791e611b2e36582af07d62a0416186a10d3e193c3238ef90c4a161c54d8e8b1d2247342ff8571051639fc909920a9537193c31f86a10ac2093468e91cd05162a6c2ff85e11d9609bc9054a9b953609bc13e8ec11ba63b2c2bc802d1ac2017c2a9840f1d7d473634e91cc9a3b1a84399922524163474145522584da09bc8e88ec29df3091c1f582af24360fac367c07900e647b48e28d868d972a041f58283055e1b3c323865306c60c5c17a82c3245a489454086470c9e0b0c1f582af06c60bd43298283062e1b3c2c781bb23961c84365872d04ba09bc77c8247047a01e46cb4ef98d421a7c312922b1df20ab479885791ae548b6350869f0c9e191c75381bb23961c84365872d04ba09bc745823d0c4a161c77c8f3a8d9f48b43678ec31a3b0a748b687bb80fa39ba367c36305ea0b0c32786470b1e347414e8e951d8215e464382150e461b3c3dd82b10bd1347634e86510c8e0d9c034819107fe129c00c826b1a3a3a52916c69d1c5238648e6c29d04d60d9c00c806907fd34767608ec70af2124c68e4e7d8d3a0fec6ef840d1e550ace03e80791b290abe15991cd03760b0c2e48e7d07d61a8434f836305ea0c948e587210e461b2c367872d0f76097413782ab055e32446498c8f0bd2199c31285b90aea15c48b98c7ea457321c8fa85e5192548a61918362a39b39f41f591cd23a201f4040807900e639647628d9f1ba6060c098802d00be47fe22381b0a39b39f41f586a1239a0a2c11d91fea39b477473e82b305860fac54086a10d3e1a743278647053a09ac8b68015150e01f403c8e331b2a091c31285871cf217fc2b88d3b239a35cc1f28059196d3be62ff85711ae539f654082832421373e1378dce85672a0474e82c315020fac1598e950b921a8477c823d051639f41378a3f0672294a77cc6a10d3e193c32386250b0e3ac42ff8c27067247d2159c29d22da01f472b428395020b0c0c6828305660a741b5830f1df215e474e47339d4e15e479342b387d62a04159873324434884753522595020fac910c08100e647ae75591c51ba11cce14182b3058615e479382c30af20fac39991c500e6377a399c3eb01023caa363c2f523950ace0c691d305062a0416182b31c6e15e472242b38586488414183eb150247ac752856f1d62172435082710666489451f8c2b0d8e0a2c0fa85e50e662b3c1a082b2a44f170c31252258e5609740dc8e7d047e01e46cd51eb858648841f582710376172412e872d0d961c848f551d78aae18ec8eb879ea4470ccc601522185060b0c5408e950af23b0290fc1bb0dae487612e87210fc61cb2909d2131ae5486e03c8db4a43300e402f5217805a016a907c5e3140147f661285e3183d473634e8d3b184204f44fe46d38d4600b4017817a85070a0c8fb91cd23f90a0e1418a810da60faa905ca931e472a642f18a948da701e40398f231b0d0a0e54086470c9e163c0c691d307d60b0c369828323da482c8e2c4292389482e34e807d00f236546c88db522fe172469c428395020a0c1f591ff80f2367a141c18d053a099c1b58283061e09223aec7d10eb947f614e8ebaa3ef06341b351e98e4e1e443b046d395020fac0408f230da60f647628eab053a08448f1c1b504d53c8e36986d7239a3a7236bc1bb04211b4e04087270dae1d8436991cd1df11b4e1e2837907b20f4c79143eb95020b0c74c91fd0da606348f18eb903760fac90482110e4e1b5c3b08edd078a0de41e98ed887d73a640c691e31d7206ec8e98e3d0d3a368c03b807b1cba3b8c8e6917904923b9c01b83eb0d961c8490543eb8e5a1d948ff91c51dbe1724264825d07d609b4200805ea38b1a748e246d3a3fa2a0474c8e1d23ee478c75c81bb241e368c03b8e5d23ca)) (q (ReplayFast.packedGroup 6 0xcd42e484c9180504ae1ae80670256386403c806f249e3872095c35d00d2019c0958e310bea1be603c807b1c3a186c715412b86ba385c1e58e2d14f2384434e812b1c5213241cdc5c9244504ae37c8a791c2201a434e83fb07fe389c2008017001a0ddc1c085791c4a008c1e287590eb61f843f187530d920e6c0028475010e01dc0378deb1c2a3724710812b02da035a37cc067036a06ec1358e1887970d740c7818524a10d76329864701be01dc92c8b9307960d3c18d807905f60d741a780df14f21be40c986fb1dce498c59b46f985f61be41aeca7900ce497c91087230fa21d1c1ae86b31c9e48e4929c0791c7948e603480670bea29e430d807b1c911bee37d8b5516c604f42788985034e2d5a37dc69d24ba2cfa1e5ca7924d2390403b925901be019c935923917261bec1e58f1f153e01e49244a9f80d2019c2fa85f90c9e191c92943cb9de629e47208a9f01be019c34e8079249249b410887270f221d841e5806f1e263774264924118d2172475e526d8ae2090c78d526980ce01dc935923914f245b49348e32a49b09ac72c4b9380ee29e40338b9324d64934720916d1c6549ae0c281911cc949360338077172648e492c9269153e022493582110e4e1e443b083cb1e26132492643cb80d21a741ff8f1106ee0f2a935c06900ce15a42fc8f1f0af23c42926c70d068a05023e4c7e50f9218ea37dca9f0112083c39387910df649340755269a4b201dc033916d06c60bd404491e30e4e1e4437d80eb092639b291ccf1722da39d25c9d25900ee037c53c86530c8e0d3c18d92111726497c37c923924cf01e47735239869e037c53c819305f601a40339263169a48e43c88727042a15a42f385f91e9d48e604486fb0e1a48e409f810702ae06cc296926580f63cfa931c067066a3b1c920926180de379237cc2fb030a022434e807b1ce61474283848d01d61be43de872523c5497e72581851c652e4e17d8b9301be191c32884ed24c2497c1a984f5094e2cf292fca7924be124c722525f89da037c323865124bd49861a780df14f213b40c98b930c8e194492e8353027a265c0d38b9b09de497e2538b8ca4bb2d3427884f5168212b459e525980ee037c53c806900ce1a7432986470ca238dc72b916d030a0c6c7508ead24b2496c2648ea707fe3a942538019092609ac74a8335167a0d545fd525b8d3a2e4c1a883551811496603b8e57030a3ab403380df22da3a843298647063629e471b80690d3a496474a826b00320ffc75384c916ab1a745aa8c6f06ae2eea92cc0771cae0614756806701be45b47508a791c6e1a743238651066a2f245dd84f5094e2ee21acc33506b12a7e03381b503762a7a92bcdcd02a637c291ec5c91e7129e653c923d02fe012492b8077056608ac72e525780ee3982925c06900ce15fc2fc4a7982fe3a44928817f009229e403b82b31cb9478e03391cb041e478c72c4a79a49605fc033807700de37340a992411be239640858085239629e407352558bf217d4929c6150b152e4e34e8b9306a62cfa925d24b02fe3a44928c0771c29493e9208dc8a49705fc0c482fb249549362498f10a49701dc73252499daa0bec70e5247a4222f0a398c7910e61491614c85f8a487490c727427f838a09fa921c3351d991d8e3a58762a4830a04133523f8532188a91ec07700de395c77c8dd0a4773ae419a8ed484ff09fc13452398112039a91bc45b09de133291ac189238548ce1a08acf86722b3a918c5eb0c9e191c2c2522f8d4248b6148828f24570a4c135522986762bfe1a08bc28e831f943a049d383960a6c13548c993a6232457f80a912f5274e91480a7015e274a914c9150162228290dc731000a482e3c886d4a3bb186c2fa51cd88aa46fa36fc6df0ee145ae8c785189bdb199c34647818fca1e023ebc7d90fad25268e791dc8ef71dec3ce87f08ed71f943b5415da41605748e68ded12923b548b5807d1cc947de1238f1aa2d7252476a817f23ca01cc6ee4a9f84d63af24a4ce91129245ac32986470d420c6c18a821b238e08941458a9e9293194c32386a1153e484418d83150436471c4a44deda39a39046f691f72423486c9088c2aa3ef4734720916b1bdb37b40ae8e3d239a390490582f5043638dc8fb829f1b02393c71e869d06da324c3598e4b244b45e490ec0811c91484e3008c26a3ef38e48e9c1bb243a472a6f6d1cd02ba482c6f68e41238e474c54fca9f147d474e350828b044a38fa8b5d21b178537b671b815d239a3904905869d0d42484c8e98e3322d630ac6018a3f17860d545a392211c7e1c9c391831d06461e443e88acf11d61b54397825f1c7209ac00c81b5038a0a440d5816d00b237b41fe8bd70156029472383e3000945ae8e98e33242647348fb804502ba38f472086530c8e486c1898323010206c48b58e48a443472c10791e31c71484e8e691f723a6060471951f79c6e390432986471c220c6c17d921b168d474e0ae807d1c7947360ae8e8b239a38f41b381831b0301f47194949844a0a2a0aed20b02ba3a2c8bd920b02ba0d8c905815d239e38cc745863f0ca6193c32386a106ce06347088d81062e48a411a824104860c946c88e4d0ac2043449d88b512960aec2cc89489b03473c719822d00ee36420aec15d0c7e194c32786470d42474c72092130576486c8fb83531b0248841898223045e) (ReplayFast.packedGroup 6 0x163c54091791cde39ec72b85c90df12a0679b8f470b922a02933c69d1cba45e477152658d3a498c8bc8e59082a3732931cde3082a3b12930cecd082a37a278fc07b00de01e414e842b086648c479b8ee31bc60dfc20a8ec5066a1724540825f0fc61d6c78f83c484bf1c1c396825e9503193c3238a811d55490615192410be9497e34e83ff0026496614a806ca4ab0dc45e152518696096a12fc33504bd49062fc857f0c5948c621584331e8d488673691791e5547ae1bf83c29c4b10cc3acc64f0c8e0a6492a429d853a48843ac4c2f8d3e1a8421b86010c5230bc2f38c268eb31d6414e8f4f0c9e191c79c807700f201bc73a8ee71bca473c78b84151d8e172419a8f2d1c4a16147a58e7d8ade307a712c2431e05385e7568f4f0c9e191c7968a818b1e1be62bc8c1e882b0a4c920435d8256470a14ec75902560d7414e84151c2e01dc037807b0df20a847128a809c2f0cd470b829524a1385e023812b00f201bc03d806d1c2e10a43598ee31cfa01ec095804700da10a479580791dc63c7e2b7822f1e8539f63278647184a38b61178584882b0a741ae8759082a38b403c806f00f61be414b92309c5b01ac323864f0b1e0cd4037807b1cfa385c3598c250af247aa20ac35d0256105403b807900de01ec37c92311c4b184c8e78e72882b1d64323835d0c9e163c14e812b066a10543598c250c2601ec78f46138852184a20ac06f00f6385a1f1c5731ea6090c785429d9c4a10541f1829d052638b278fceab0af23caa161c2c31e3d105603d84149c4b0f8c71289d3052a01e475c4e2586ba0f8c712829324a301e403d9231a47247147714e258eb2389476643e386ba04ac03c806f00f60f8c135801100da10a477192411bc53a362f08a009c4b1acc3ac86470c9e163c7608e950af20cc4612435d89920d7492884c906ba389414a8e8c9c4b1d642648f3d0d6638947618335249538961ae84c905263a321aec75909923cf4095925906ba48c4789807700f2389473752319d860cd4359884500d90d763ac84c91e7a4964761835d00ee01e47378edf239e3c4c19a86b32496497c793861f24623cec2b78c24a4bf30ac3278647185e08bc2f085851849492e9258f3ca4b3132403c806f1dbe49046f052519d163c4a926cf3d0d660cd4925c64f0c8e163c3998c24a44301ec79f91c524c11d663ac92210532499a910d221085a1d642fa861b24cd48863ac92649c5b01e476a47599c5a1d6414c84c92442471491cc07900de375a910c2991d1b01e476f4e2d8eb20a6403d80791dc5184e34e86129c4b473c76f47598eb204ac216806d008e0daa53cc26b002201b23acc12b0d3a0d7421886128df7378414683cb84e60f2a1aec4c906b9184e1ff801300d9105603783e286bb01ec79b430d885a193c32389d3053e17d42fc86130b15098614f826a8257019c0348a7900f201bc03d812b1c7a372c72491c523ba48e2095c07b00de01e403480670d3a0c340c1818504c239f41ae841502561d6478b8f391e9e0cd437d475982560d74037807b00d2098473e830d03061a743ac8c031812389435992509c4b019c034807900f6098420a8f348eb30c340c1826124be04ae095826124b110562fa8edd0c363caa1aec26100d201bc03d8e7d1e4e0984186818509923cb2130c30d030a060c0c0807b00de04ac4e9869d0c8e1944253835d04c21054746833518062fbc604921b0b921acc3ac8e251c59486e7a784931c613a363288647094e1a7478b8e231e3e3c546ee8493238a494468044158ca2191c253869d1d7a38647638ecd09261acc683426186ba194418681850c8e0604253818300f601bc03c812b13a60f8c20a86f9066a38943ac84c904c23b9a712ce17244237948e28f3e9c2f37a48e28f468eb33cf479c86b32499098609589d300de01ec186818507c6060c37c833503021054044835d06fe13247a785c904c2088c74646f99e2e3c546ee84c91c49105692e8dc9238a38aa1f1cec71ba63b1426491c51d850d76328830d030a191c0c084a7030601ec03c812b13a601a4033869d0bea1be41ae83e30eb2186c91d84151dcd1d6634e8f151e7e0cd420ac49317dd0f8e03c806900ce17d4186818500de0f8c30d8dd71dce47143ac43e3861a01a4095924b030a01ec03780490d3a3cfc6f184c91e6e0fec20783de86bb3ae430d8ec4861b01dc095835d061a39821aec07700de373403d8e73238a39bc09589d31cb2385c73d85c90d3a39941ae833506f6300c73483e3082a2f5a1aec07700de373403d8e73238a39bc09589d31cb2385c73d85c900f23974732835d066a39d40c78e15011209841118e5284c300840dc921b04c1385e03b806900ce385c2fa525f866a3c4292ece2d099238a292cc9d31d8149462e48f1286bf1acc1af524f8072016a926c65109da191c253869d18122fec26484931c5148e609589d314f2488e0ae8e7f1c9d0fb62e483ec84bf1724130825f00060d2c09f522189261acc5fd4e25a38a3c4a1e5c371066a28ba095c06900ce0f2c2fa812b030201dc70bc07900f6397430d8e729bd7019c0da81bb24992e4e15d82668eb3132476f47478d3a3af476186b3099234f21aec69d06ba399237dc5c918050f2e0958181031a0f2c53c80670d3a01dc03c806f00f638cc7328e751cf639746e68e732482471472c835d9cde))) (q (q (ReplayFast.packedGroup 6 0x301a001c72d0e0e132409580031b55238e14e88e31c9201fc71948e38eb20a7443a84331a7237744718e7500fe49f26eecf3700fe39ba471c33517261a7c35185330d3a13246038c0917fa1f8c279875b024e238c0d091eb1cd934e678a807f1cc9301e39687070992000e19a80031e852e4e0958d9500fe36e243ac12b1b3e090475d46f19b22090471f46e589923c0a365c4c916a9051612d8003800606ec0a28ea709923ab230ac4332481050e3de86f08257050c745812b06ce050a141c04708620a0a309cc071c610f8e76f8eb90b923bba1cdc5c30c590a0e151806c8287050c141812b00ee01e4901923882870a0c0a192528507050c0ae812b0d3a1b941f18e410586055400b82830b923c4c1ff842907350a0e1f1828305263af21f1c12b0c264964309814302561a7430a83e307fe391400b815487c71854372861302860574095869d1a723a440aa83e30106023c14986cb24f621d476146cb9c623b3475a82fb23b21b2a43ac12b028605742e4807700de39648f28dd28c2b184c34e812b24e2184c0a1812b0d3a18541ff8017239201bc1cd91c51b95185632386e50c9e163c309814302ba04ac32986510c2a3a441f1831b094e0a4c43a8b930b921ccc79c8e290d6637a25c9c12b00ee01bc5c946158c8e193c2c781430256393c71b8e4b0c2a1acc2bc8293111201b21f1c69d07c518560a192228c2701ec6ee806b00ca1b944e986131d221a740958155002a185432786471c59184e0a1815d0256392472786131cfd37760a1807b1c1e01ac0ae812b0d3a37749408e4502aa00541358ec10b923c9c3098f2a9c1f01ac0a1815d02561a742159231085e392479b81550b9200541358ec49bbb191c372864f0b1e01ec0358143025619446ee86131e8e39247558f3f0af23a443598e2b094e37a62498d229bbb050c372806b02ba04ac34e86530c8e3774748815506360054135807700de21d45c985c91cde47946f048758c8e193c2c78ec710f221d26eec14302ba393c73f841500de372a365ce311c1e1b2c75a4d3982863912603c5c91c311b2e17d86ca972739ec8f28de890f33b342bc8e9490eb3b3474a8e190e8f1acc17d8baa8dcb0a741cd46158ca6191c110822b06290f8e0aa800f00d90e6e0a1812b00ee01bc03d8e731bc64794724435da3b61b9214ec42d23b90a0e0a1812b0d3a390475e920702a9050e03b807902860a7472e8283054a45b214ec35d028701ec03c8077053a050c3a3839b24ce49a4773439b8e8e04ac14e807900de01ec0a186150d3a193c323839b052a184c1f182c31e263c442e4822f1e3616142b78d3887c704ac14e807900de01ec0a1861507360a5430987470d3a0cd4601925908560f8c941923c87c70a740a1839b0d3a18fc32786470d3e1a84111822b045e15847a985850d362ffc6008595180d0e6e3a3812b053a01e4037807b0286185434e83e31bba0b0c8e2839a907b3a84161869d0c9e191c2c78f110af234e21f1c69d02560a743a38335107a01ec0a1825507c601b415a8a3706862eea1f1c69d1812300c32786471e5a163c60085e707c63ad23a3c29d00f201ec0a180770e8e499c75c89d325123b723a3c12b053a01e4037807b0286185403b864f0c8e49849328f1f10ea011c4e982951d8e184c0368f2d045e3b2c2c2856f0e8d21d60378dd100ee01ec932814324c204ac14e8b9310f21a7432786470af2163c43a8d3d0d6649425c9c12b053a01e4037807b0286185432786470b1e2e4c2bc869d1a7234f42f184452509185634e864f0c8e3b8c78a8f4724c60cd49418c0318123cfc2e485e71e6e3004217925f0b1d050e30a842d23ba01e414e8ed516aa04ac30a842d23ba01e49498ed5066a0a7434e883d00da0a8c74c80771cba194c32382f506360c4c8e5812102861c9a30ac07b00de01e414e812b0d3a3b8c78a926305320cd441e806d0c2a08ac77f4615a4fe0a6434e864f0c8e3aac30a8c010b16090c77f529786e22eea0a1c79103561c340ab8142a52b09cc51b52939d720a7c53c525b8bfe35125aad25b16a94a462c38d3ca51f0cd417d8b3ea51b16cc2c5528b8d3a18043598d44a513191c327858f0d3a3b5474c8eef1dce4a1e35985791a79490634f86a124814a1634e8d451a7e179c69d52699daa4a0c777525fa4be3cda796d2691d824a047888f2d25071a7419a86b318114a0679a927f885a3caa93ec433085a3cfa93dc5c91e4d0fb61bf83ec87370e6c789527785863a8434e864f0c8e15e42c788751a72300469e806d0bc60a4c69d8ebd056e095c53f51dd85324772928d2771d8d3d0e92881428c2b15a42b985f10c2a3d0a93cc75b0fc61d9243cc69d1e5a3cd43598c0910f20cd47609277852601b293ac03900b92e4e035829d0d3a193c3238f2d1e6a163c3598c091a8634f419a85e11d822e4c6a24dd19d2a10546e84f1f9bba105475e429d82560a7478f807700f201ec93991c324cd49ce34e8f1522f23992938c511095a1432937c69d07fd47f68fe8c20a4431a8c3508051080a108c5eb8bdd0bce2f5278fc29d0d3a01dc03d8f1f244149b617d926b8b922d1a934c42b1e553c7e14e807700de01ec935807924ce499419a812b0d3a3c7c286925924d247142908e72a4b3011c92c4f1f853a10bc78f526b8d3a378c8bc8dcca4d31a7432786470eb2) (ReplayFast.packedGroup 6 0x9b490b8a5d02ae381c43cc087027d20f6351869d0d420a34211883d066a0abc43c8ee31e7e09cc2648a36855f1a84146869d1bae37942648a37055e08ec500c6530c8e0c4c5aa48798d3a10145188bcf04e61324773483d8d420a3434e86530c8e3ae46e98ec71d8a13242028a5b179e32a4157835704760c4c5b44759886649c2399c6a30d421be643a805e84ff04ac6dc80811b450096095802504fe364454f9223082a372c03a83d91c911bc60ea801a8d971a745a38b3f07ca2ce213fc27f02561d9213fc647004a01a43ac864f0b1e194c13f8ea71e7a1ccc37c80690eb23cf439986470c9e163c351869d0302063c79c86b3249634f419a813d1d86280420a817884ff009403487590c8e193c2c786a30ca620f418d8879030a29e413f8255082a05e436586f11cae01c46e846f185f638540388dc88d9704ac37886cb1d4a366c2b782451d611b2e37886cb048a2a6a378c69d168a2e3c09e89908d9704ac6d88d871b2a15e40ad899084ff191c327858f04fe1b2c12286f11d4a3a5475883350b9239f253cc6470c9e163c09586a30d3a371475a8e311e6a091417d8f530ae62d145c79243027a10540bc899090f3194c323883d06360094034875914f20914540483d8c8e009403487590ca6063c53c824106261d1e3728b548df30c6c71482fb168a2eac1a98b5a8de30bec37c83351c311b2e43c8501866a49aa13fc12b1b3e0cd46034025804a04ac37840258a0209543a38f1f04fe3a240128ea10d960b0c789829304d606d4788837f0af220f47118089000a1b243f1875b241a01d403892731e2d20f60958dab0a020a4c70b826a8e8f1b2c280829304d60044329864f0c8e163c5b3831b0e8e327c5b58ea71c523cf439982fb10792dae35086a3082a108c149826b002234e4323864f0b1e09545bf8b6b1bbe090474e4ddf8d421a8c21182fb1c5637247138405244215e41ab8cba96d7105412a8b6b1bbe37446f48eaa96d71a745b58b8e9bbf15e47958ddf1bd310145b685e716e12dae5d283e516d52dfe7a3807524c11d1e329864716ce0c6c365864f0b1e2dfc7538e291e7a1ccc3a38f3896ff1404149826b002210543658d390c8e09145b3865306362a0654086470c9e163c34e8b7f1d6a3a947568eb1099215bc5c74b7f8ca2191c253869d1bd22e3c5bf8a9b24363cd26f4c4c91e9e2a6c41e4d399a72327c53c4b678c8e1404149826b002a004420a865316ce327c6f48d389c23265c4c183531309327e215806c96cf1b2c280829304d6385c53cc6470c9e163c095869d1b3637146d88dcf250e36f2365c501052609ac20a812b0d46194c32386a10ca20a742118a7908661b2c7258e451c82391c6c88e371c92372c70b84050636384425382fb09262d9a365c50114f210cc35086a3082a0a74211829304d60954095869d0c8e19443658dab1e263c5478f8f171e22385c20284c91c46129c2498c9e94f30a4c53c46cb853a1404149826b082a34e470b86cb1c5b3cdc03a8de08d97389432386530636105414e86cb1e7e01d46f24e17802a004432986471bd30904189812701f934e60958db900ea361a540cb5511c7132492e82fb1d59140609585010ecb2a046d545018c8e1d94327858f11c6488c329850106360cd469c8ea71c523cf439982fb168934e647187652446194c3238501063634e26eec98306aa266269cc335180e34e4323864f0b1e1be475a85c9248d1be617d8e271c62184c37c4d398c8e193c2c78b47168a172475a8f350ae609147a94c078256366c6c7926d1b89238e3b292230ca6191c280831b1d7a3a5470c82fb10f3193c3238ec10b1e21e441ec33116891d9632986470a020c6c3b28e411c7238dc70882fb0c8e19447128e45094e392c249832f16791d9628087650ca6191c18d8e25107a238c540c2411de5238e32886471c4a129c14e833516aa49744718ea71e4e3ce417d84931679238e35186a124ba132475682fb168e0f9459c887587a6107241ec6530c8e0c6c095869d1b36363c6d58dcf251d1d96329864706363af47618e951c320bec70c869d0c8e19447128ec1094e3b1c24984c916fd140643a876524461404471869d107a3c4c788927709922a0478b483d8c8e193c2c78045066a20f47538f271e7a15e48fe8c01857201b241ec69d107a2a062518510907b0cd441e85c918561acc70b483d8c8e193c2c78f351e9e13241228c008a031d9443a8a8111c637a408f883d0a0206c2540c8750eca238c41e842b1bba1d9443a88e3107a10ac69c8335180e2a047954c07866a191c327858f180e172460f807f1cae15e47364c0780fe39ea41ec435086e091441e8f13249a3ce241ec83d1e2e3d3c19a85c91c2d20f6323864f0b1e13247968c01107a17241614c018d3a0cd49418c011d6a15cc7a948e38256193c3238d9b1b5636d46e283350b92163c37c8db08ecb011414c806d11c604ac3b28c071b211d9621988e3025638b43b28c071b7938b60958db5180f37a408f8789895a06c23b2c8e310ea13243b287e30eb61c843c48c07023e37a424684f70a2606c2707c58b0be137a608f80450ca6191c08182410625301e264804502561a746cd8dab1b620cd41bf8c09180e13dc24681230d8e040a603c4f307851d962648433053a1d940018c071e2a3c441bf83e908060f4c7864c078866)) (q (ReplayFast.packedGroup 6 0x393c71e812b1b2218fc327869f0d4208ec28883cf1c6a189472685611c8617fc2a98d6e8557393c3598e471c7a04ac6c8815d0d461a7c35086291c924a2c30083e510ea331213fc6e51c7e10b40958d9102620aac13f46e5a43a38f2288c12b048e364227cc003004a360471e4003804a000c7898ed50a22065437884f9032a3b5437286f1810249ca372cf1709923bcc0958dab0c7e193c350823b0dca0f3c7868565061a3a2476a812b1b561a743508ebd051609bc53e855323ed1b9676a80811e2914460018025024913e60958dab1e2e132427c82471de513e61618ed50c9e191c34f86a10c4a161c78d85ff25090db614f85f8824b399403e8ed48007000c012869f0d421a7409284f922f218a432986470dca1444378831306da1bec5e28c9706ae2d7a37dc6011dfd1bc60128003024a1a7427c9179030a1b9428886f1026247e2378c69d22f247b2288c5111da11b2e365835316e11b9677780811e8d144634f86a10d3a45e4314812b0c9e191c6d18e99048e161c7758571066247f2280c12b1b3e36e419a85c9242513e60018025025613e46da8f3d1e721acc3728f3d1dbe3a9c32786470d3e1a8437844f9824a000c012812b0df6140427c8dbd0a22091c78145119d5a193c323869f0d4218942c38f4b0bfe15c48fa91fd06a635ea27cc6530c9e191c34f86a109921acc5008b5506360604090851102560fac0d581b102ae05b42898d8b09f2021c386c79302821d2c38747078256367c6e792831b79140677384c90a02280237dc12b0ca6191c6e28eb51e9e010c2648a0116aa04c411d82f506363a4c0c09185036e06c40ab820f0a261c9c3c8870d0f1e050427b8083091a03fa378c6250b0e3cec2ff85711af5144612386250b0e1a7426486b3250a350c2f08d3c8a033bbc77384c90d6604ac6d18eef1d321a743278647048e4824948413d84de28da092c0250d8e1bc4033869f004a000c09586530c8e1a84092818f06362d5428082670a221bec72b8d951cf6385417d870724220f94730813d048e2d3431285e316911bee03e86530c8e0c6c74c924906de1c1a09ecb55027a0d4c708805916e11406329864706361bec03e8e571cb239ec70a82fb0a011bee1f1923b248d0496012800302561bec6d18e5d1dde049477346f1804a1b1c01280030d3a1bc437d807d0e4649c2396c5531ac11c8e21580811ce51c1e1988b368df7009400186fb00fa1a7c34e86a11cf639d426486b31402091c312925b1cf11bee095869d1b8a36546e78dbd06e21acc63746f182561a746d18e5d1dde049477392711cba10ac03f8ee28a231a848ef8266824b1a74329864709921acc5008b5518de0c6c092819f12550d6619e8998802304ac6e28d9f1b2a172419a9254800700940958003053e09ac008851100da0d643788db50dcb091c77d451180060a7c2884359804a000c14f826b002201b421684330de20d648f682470dca28021acc12b1b460d6477346f1885a193c323869f0d4218b470746c78f763b7a288c06906d50d6626482471401000e00180690557019c1b54003804a000c155812b1b6a3b7c0408f3704fe04c477d427f885a09fc0d842af80e63782155cec3066a3b7c34e8e6f06e21d640ad427f8c9e191c1ed844d16cd056e34e8bbb17923ce427a84f1177212b45de41459d863b7c35086fa8007009434e864f0c8e1a8413f842d02b645e43788723055e000c01681450a2228020a2c723066a1a748bc86a109923ab40a287e30e421d141ac82ab1e062da48e54359866a1a748bc8bc306b20f944718bb5023e47fa0a2c7070e5a296c0a240038d3a45e40958d9b1b9e36f400187e30e421b1c5aa42af866a0094350828d107a01cc157483d82561a746e792951b0d1c8e09583d91b451bc634e9179085a04ac32786470d42367c75c8ec70992280441e802d0a2308ec1ed828b0b16017c22485ee879714b40d6415b84fe10b4012869d02b63a5474c8e57066a0dc45e18bbb07ca13245da8ead088e14320adc02504fe10b434e86a1153e1434288815b15020cd40dd8a9b0de20f2c03e8a790556398412d872f0fa21c8c1078b6986aa291411d828a8de304ac34e8d9506e22f0c3788bba9537009413f8a9f085a1a74286815b02561a846d1802d1da208ec223828b00bd29e65e186f187ca111c5da43cb805a010c329864f0c8e19445008b55063603e41e7838b04761bc20adc6a30d420a340bc8a7902b60f2c37cc0731b990f2e1e583350df21a8c350837117860f945da83cf08490f2e0958d950796361a0adc3350256368c72e8dd702b6255413b8a9b1d052a7e01283d515020cd45b48a9f099201f473a4a9f8c7e1a7432786a114022eec1b883cf0476091c2b28e691ca62a7c73c4b698c7e1a7432786a11dce132450083cf0476091c76c85651d063bac54fc55317fd2a0675c807d1cb11be634e8bbb146e0dc41398dcc87ab04ac34e8d9f1b4636546e78335252d09fe012827f0d421be42198a8107aa0a2c54f823b01023bfa1eac02d0d46193c323869f0d42017c20e83d50c5a2d9e2c585ee953f1a841458a9b84763b42540c69d0d461a84146842314f20cd45408ee31bc609cc51f8a3707ca28c2540c0750102375a53cceb9107b01cc6e946f98df229e479f46f9907a00b435186a10992280411d828b0df129e60408ee694b7) (q (ReplayFast.packedGroup 6 0x1140ac461d8c4218743584747866a04fa3a2c0d701ba0244155474386f20f0a0a9c18d008a054a39ec4330e6507961c881e48e6b47a41e4441782e6105c02e4733854a17da393c0bd03d6006a104c14309f1071e0e382088e47198c32e832c8e371d8c1e2471786f20f1238ac08d01f91c46226862c8e1f11243164707854a0da204bc015012e0bac1044705870a0e0c32d43198d96145a188c3110c9a0c6210ac2150e0747a41e246ffa2b6259237dc7d90f951be63ec87788de31f6439e46ef8fb21bfa372c7d90f451b663f2876689af1f4426b46d58fa21c5a369c7d10ddd134e3f084d283831d440e046d18ea21d3a366c7510e051b2e3ce879a8d931e743c346c78f3a1dc2362c7c50f6d1a8e3e287aa8d371f143d245118fd2144231dc7e90f51187e3a587b08c2b1d2c3ab46138f221eba2f4c7910e350d363de834c8acf1ef43c642cd8fc60b3226ac7e309a915963f187548ac71f8c38a45618f9e18ea2afc7cd0c7514463e3863a869b1d0c1a642cd8e6a0b320e0c7110381001636c80048a031b5400244f98da2001226bc6cd00091356364800489a71b1400244d18cbe1582177c66305dd0bc633182f08443011c110448b8d3a134a20ac69d09a90fae34e84d687cf1a7426840fd808a03f2081c0450205041602281048203011408040ff808a03fa1f1c65f0abd0f5632f85668663197c2b142f38cbe1592176c66109150bae33182ec855f198c17942ab8cc60baa14ec65d0d3500461f0801084ff011c8ab412b825636d2119c12b1b4505760958daa82a70a9418741198302011408c87c2828b176c145413d8a1a143c23584d6824b1e443a44011800648d4001801106c501ce2798a6c8023000c14b86530c8e34741208010804b112420e40118022000c14b8367032204ac34e8dcf18d20ce460140118006473c0088415048204ac0128d94804f1f8438240118006473c120812b1b3e17240088dc4800701cc001817f23ca009c6ed813d004e3b42039c027027a3b4403e8e60804f04f400180271dbe01cc0bf91e5055d01ce001813d0d8e009e748863f0ca6191c119823104760c6c013817f026245940b282f1036212f41964027824a3a443298647063604ec0ae8b5507ce09fc01381531cba395c72982fb1bd6478c39387910daa01cc92b80850289054e74882ab02a60a72013c27f0d3a0554041808f0662395c7298df105f606dc013820f000a482c39343318d3a05540478e91053b01f474c8df91d0649240db8a8301cd09fe7488e1500fa3872119c12b1b460acc0bf91e502560fac6d140e7810a0424073413d825604f4115822d1b4d056e00b83be828b009c002413d80063a4409586530c8e0c6c09e87650d3a05fc0aa80152456479409d815d1d22051412f815b04660f6435186a108460cc20a2c241028908ce09d815d0d461a8414e84231c5a08cc5aa415b82b6388212fc12b1b4d05165aa812b0d461a846cd8db51b1e367c17d83e50b9205146e2829d084504f60958765000604ec74886530c8e0c6c0ae813d048209fc20a83d90d461a84211825e84ff000c09e8241046e09fc1ec813c86633bec5aa861307ca051417d8e950b923ad213fc0031d22194c323831b1df6193c32981d516aa010c748813b02ba1a8c35083e707ca3aec710815b028a108c20e8153005a3a740dd91cb0e4e1e4436a83a10036020c002827f1be2009c729427f80fe3bfa12fcb551df60f94710815b028908ce1f2814482b70bec74e41458d962d3a09ec13b02ba04ac6da8d95002237142e48d9f082a00960388d8680230a745c940038256000c0088d91046238fa008c0030256009400881950006274c34e869f0d4205140ad8335027a08cc118822705163bec12f91790c5a09fc198869f0d421a748bc862d0c8e193c2c28f0b1dfe30bc8fe43319dd60f8c77792670bfa309a13fc2a31b8d097e19a869d1da23c0c2648a3704de3a1a09ec15b066a0514008800313a604ac12f827f027a08946d3413d8256368c34e86a11b2e0a2c09e427f8256373c8bf861484bf04ac6d18db50d3a1a7c3508dc50e0e45e4314850082b7000c4e9812b1b3e08c475d4145800608b40a24159830201b20a2c12b0456369a008c011000604ac012cdab04623bca008c69f004a000c4e9812b0d4200446da8edf1cde3b0c0a28371066a2f245e1815b02b23cf42f185e7178a47cc5e04159805a274c35082a3086649042fa827f044e0a2a008c003004a00441ec825f0006009400889d306620cd411386a10516056439983d486631a7c35086291d723b3472c8ec506e218041988bc484bf000c012801113a61a84151825f085a17d4540833502b2089c145827f07ab0aac37c8e5c855701f40388dd684ff112402f41598d461a74350802f005a1b4c0198159084a26844d383e51335097e00182a3004a1a7c00886a1248210cc12f85f1046618b212fc21f04621d1a008c9d302561a746cf8da31b2a0f5419a801106e20a8c2198bc3177649042fa83e508922ed2012c003025609fc001812b004a0aac001822d13a604ac6e28d9f0b920cd412f87e30eb61ee45c98db102560dfc27c85fb0c3e17a42b78dc089f330ac61385e507890aae001829d045a2e4a13fc22d1b5500961168db480071a7401280031c7a13e491284f9000600947208e4b04fe393c35982ab1c7e) (ReplayFast.packedGroup 6 0x39f2761c5d90d613b0605784809d7719fc1908e748e0f1c1c2c64eb9869e0c6a75ac06500c219f42874eb180c2010c08381a303623e2a755cea71d563d6402280431d5b04247b74eab808a3a9c0218f829d4f3a9c086810f1fc13a9e7f6810b20513a96086908e9d3301140218f751d5a3e2a6fcce99020e019403084af096e143c6fc8ea703623a92753c06100ca143c083800f000e3aac06d83211d4d3aae02280431d563dd4756c1091ec13aae0228ebb021e3f9a753c06100ca143c75a810700c60114007800706d23a247538ebb021e3ae47f34ea7808a010c7ba82fb1f593a9602280431f163aec8174df99d623a640308065095e143c75a8ea7008e010c74a8ea51bf23aac756861b04a13af67d2904b0216403a6fcc06100ca143c0228df89d633a640308065095e143c75380451d623af474a8ea51bf320c46fc886a9d7b018403284af0a1e3a640218107008a3af47ba81b100ee40ba75ec06100ca12bc2878e99096e3aec03080650a1e041c021800f000e06c47c581091d723d8275dc10700c2003c003810b021a06c47fb8eb98652036a75ac10700c2011c02280431f2e40e408681b120f93ac60328063008e15a42fb8ead21c643642b790e49d5b3ab48a4857122953ab62b9857922a53aae0239151228a15cc8704ea78d320f5c88c4e9989823a625c9cb930f293a960328063008e19ec14e858d0d7a17d2750c3190d713a667438e950fea1ffc40187f906aa469418cc3190fe13a560318061008e0114749c36706213a1e1948e869d1320bc0d188289cdb39b48ca4e878ff20d043f94e8390d2068c4254e7f89be1ac23fdc7fb10c2068c4244e7d892e466423c4e7b81c620c273cc0450086411c7d0810d211539d60238045059e0c5a739c0471cdf150c2c54e6d8eea1e52734c4531cc246648ca4e61815e2da272ec4df02f9103e207838107ed396604480ea9caf11b4729c3890cb518ae01e8489077d189e31386a70c55140e26e83f10a05393e4ca834516bd14c633185309c9b12b47234e4b88620e241fc4e498f2638da723c66b18ba0ce45fb4e4587c2172a4e7ce451c8e227405789ce9c8f029c05889109c8b23144bb80a915f5390e3ea87a10aa93906334868a9c7f1a1432d4e3d8c6e0b8a71cc5390aa938de27285329c6b0c7c8db46c989e21b2431a86311c67172c8ea86b48d9313c43648e289c6318d423b855a9c5b1abc0bc8177006a017a707c5431c1d38ae16980c105e138a627884ca9c4f178429e85ca9c47176c02c828c9c430e941da801a82b700240ad4e1d8552181a70cc1f50511385e0fa82ae9c2b1da43ba84969c2302a45b44e0f8b4e0f8a703c67b053937e6071904a9be3157c6f5c6c708f137a6363855e9bcb17443584de389d6108a6f0c5df0d6d377e33691729bb70d5c8b44dd78a72155a6e9c65705e1374622a847a9b9f19e48ce4dcd87ca173a6e5c6af02f1372634d85548db719b46e443058db61fb20e7c1cf06093726182868f039f073c3ef4dc78d8e11ea6e2c6c70fba457a317c62f0c6a12520e8c1d103a6196a6e0c5210a1d36f60db84d29b7306dc0ef4db581920aba6d8c28100bd36ae33786b69b4f06140364da398fa0d0c5464aa1992a0d0c55047e78fce1f4a6cfc5990aba366e8b8868c9b2f2a941a18c98950b2a146364d958686313a6c8c5390ab529a6625834314d12a161a18a849b1f181c6c5c6dd0fb5361e3ea876b08f52ae655c8d8186822d72319c5370a7a2e7a184c34111710c061808633061134e601d80da827f022409f44198832017c2ea844e9a3b060c0364ca9807e006a64fc54918df1a0c32d47858ade0f12082c187012a0412364c6c90fe21e1436285e30b9618bc35a4c2f850e017a603c2570bc643c2601c4eb00b205f25ffcb6909e62f3e3b48b93a2c61ad25c7c34115a92dfe21c8ca896e32dc419c833f067a07d44ab4b7196e226641a181f512a92dc61a2834b03ea28ba4cec99d068a2eda5b5c5370aad2da6229847a8f3f15f431d879e96cf14dc2884a7d88a629f25a6c45309e646bc23d4a9f8a6e475a54dc4f31e622a0e28c8a818d961fc253ecf3108f61db43f64a79818a0baa536c1f505552976062832705d5296e1a08bc0946f199c8e640dd88d6122a06cc0dd00120362500c5e30d6d25961d683e291c710cc2fb46e58dca1ed243ac6bd0d6120f62e8862c8fd31dac3d085550c6a11e23f2c4530fc71dac23c47e188ca0bb23ecc20305e11f462db83e28f9f1a1425347cd8d0a0c523e5c6c10d611f1e160835506091f1633186b08f871dac27987bd8f2e145a3ddc4550f73469c3c147b78faa1a3a3d8c7970f321dac3eb847b0c621a3a3d7c1f505e11eae0d1851a8f53033c17647a58a8e151400d47a388f611e4050838d02fa109c0ca84370a351e7623283e68f370adc0364793834e01b23c8c0d105e11e3e0fe82aa8f1b1f5c3da440b8872102a3c3c7d70d1d1de629c85ce8ee313741f5476789ca05f23b2c02d00b9140e281846b07cd1d662ed84248dab026c0a746d3811e05fc0b2814e82a3053c0a8809d07cd079636986d509ae079405b4757830206c2294ca5d02da00d4143828503661d1433085288eab060c0d847518c360af23a7c18303551d2e271841c8e6b17a428042138e6a084a3a4c2cf0555148e29181b08c43060409081aa82b3))))) (q (q (q (ReplayFast.packedGroup 6 0x172944c2bb25114a962f38ae2a5471b1c24052a184a64a7e3b28290a53b1ec428d529b868226ea94cc5430b4613424b7c96f068a2b5a94bc429086218a294ac42907f14a4e15d862ca5230e4c8c5528f8d021612945c4310bf14a260fc828aa45348a45675287833a06644965285817e006a941c4f509954a061ff8429084d49fe0d1819d1139464e8c989b8914306744504cfd89e633f21dcc4e707721ea23dec7810f7947de19d91f6a4fb005c00680daa4f7016493bc7a30d2149ce19c8acca3eb2b2419c8ade8b5f16bc2c44ac395860cec8fa527186820cec5de526d86820cec5dd4ac7958e0ce456e526b86823132934c3411905499e1a08c94a4cb0b041715263875a3a0a930c66724b5497e236801aa4bb0d04623525b815e473292bc2bb0521495621b8e82a4a719cc1aa86b6a4a3069403647a389d61f543ee876b0d961e8a926c38d1d053b1629e86691d89492e23f92498d8e1e9a0e9c1d3038a1342923c979068a2b8a921c5971c8148f61d68e0ea4770e341f152398c7211ea91ac5990c0d48c69109148a45710c42fa521b8faa1a428ecc38d08fd38a690d91d88f771eec714521d8cde179435a50e5a43a33ba4bdd0e512f5489633d8584a447323c2f28c86a4430d241a089bea43b1794673521b86920d044e152138bc6179c6744cc989e213cc6645211816202bc453520d8bc6179c596520b8692270a714c4551c51466e22a8e29233611e2685c4f51a15482623780f90f9d355605880af112d35066aa84f11a81481e1a48984a4070d144ba51e388a6478a43ac65d10e947fe3608532a37f114c8df51fda37a12028fbc341178d2b3e5678ae4a3eb0d045db4ac395860ce456c51f380ce06c28f6c51b231f463c3484ced8bc233b23f3c7e70d1d47a68de8b688df71bec3da85cea3cb13cc28c51e3816246fa8efc5a909a146fe33591be8dc7199c3718f30a3bb0d1457347ef8d8a1fbc35b51d993020d1457551d78776081417951cb889216dc1d683dea39317946d551c582fe01b28d7c349068226da8d3c5b909a1226e05780b1113546760fc83d48dcb1b942ab51998faa1a2a870d11721c1464e0cd88fca30b40347f68515201d45fe1e98138a2f32b841a28976a2cb25c41a48341136125c64b8834515b125ee4bd834515c9455e2d98588a2a716e41ea5151834622428a5c3d70b114526568833f12f945162e1870ea22f0d041a4833b133143961a083491379438e14f85f4a1c343644b5c345067225aa86cc96d067e2afa393c1fb0e4d025e04680968f3f164c3cf4e438b2a390a5ffc67117fd40e6215844e9e6f19ac79b46c98bc61b226dcc0211b71347614b8d1c9b8306146e047118d821c42387c5d30e1d17c60c585f09d0713ac74142b38b262daa009c35523490046031804300261a7403283ff0022000c8b682b29c6b031471a4417806a105a7f0c241048e189a7c8c5c307bd3dd621c85168dbf1b7c8b04f618cd646f47304f53886e01241c683de9e9f1a0c18b8f4b8cae162a7a3c659062d3d0e0c8850c9e7f0cec19c88bc933b267419c833f13613cf619c833f136527964f2833f17f53cee2cc85971829172688b91230b9243aa79cc3931b213cde22984989e6b19d433586711af932e66758393197125664ac895f0726256a796c46509153cae32d87051e4f152c00d4a5f8cce297c35a41cb8396464a78fc02b0aa60e722f8c42f099e1432095c4e50d8204aa0e1c1c3044117be2f7806b0be11e7e29b8b6b0bca1e7a0f2c02903c9390e33485371c861a3278dc57904213c5e275817c9e2b190c31e84a69e27059c02e4f1188aa11e2786c6e30d693c2e39082109e07212c3a6c345101514ae365874c8a4b14ac29286b09dff124c07441bb8376135277dc3e31de719541764eef808e3bae340858a9dcf1f6c3484ee3836e083a76fc0450caa19242534edd8bca0d546d54ed980c601841b44233847a3e42095c5d50d610046021823300ca011c021801324de00440954ed58676210a0dfc62f0af506f60df81bd0a213b1634585110fa53aee2a184d08b1b198c8bb45898b1a19242c443e980c20fa275ad045021a4222758c10b1fe53a2672186909d0f199c35a4e838bb601642134e1588ca14221f4c13503610dfe1bf83e89bf3136c35847fb8d96146217fc5c5095e12dc17f4707864a3a5217fc7071d0e1fec07182ff021604340308107036237e421b8043001e001c1ef838d1c2a3a0c75d882a9d07114c8d7847c9c2b041c00780071d7620ba3fdc2ff1d0e1c1c085810d1bf210dc0218869096e0f7c42f838d0a32467c240470785fe01847438107036237e421b80430e0e3a2408784b707be1fec1c68e830cf2114c70a847c9d13019403080451d111c1e0308e87020e06c403280450e0e3a26287902e8e0f018474442ff80c20194022804305fe143c7ba42ff80c23a1c08381b11bf210dc02380431daa0bd4071884b10d23a0c25b83df1d623e347c08f89071a3ad42b982fb05fe3b143838f849dab01847438107036201940218ed50a1e3e2a76ac0611d0e3a2608381b1001e001c74484b71d773aec06d83251d553a1e7438e9500c2018c1b48065095e13043fc850f10061fd41aa91029da3065409c4e8786563a1a766c5d107c53b2e29b85549d8f13743e24eab808a010c7554ec59062218c435845301c6) (ReplayFast.packedGroup 6 0x44743599100a7d7034415753e98d0a11bc16b865a967f1adc59f86b48f9713943e54b3fa4a60d4c5a084f1167d4f9e0d28192a7cb01646f153df818a0aba66bc35306aa2cf2495d25327be1ada478c35111e1249e66584f519ad247648e892709ea247a492c92b09de24929f1cbb706ae2d429f0c35527bf0d4c5a553dd82920faa9edc0fb0f9d4f6663684f118f14f5e37887eca7ab0244049865aa753199c9d44b4d815e2d329e9c06903614f460c2850ea79f06140bb475989d61d629e6c6a902ed4f2e26f83e6a7930d4c8e453c788e6122a9e2c6691a454f0e5548357157d4f062f08c8ca77f2d7448080e318b54ef62ca85991659173e12a83e10b9d4eee0eb8248a773085c18b53b78a72172a75cc6711d71329e1f28ca6a7034cbc3454d0388aa114c6814de18cce1f543f58de10d154dc69c09370a76b0d0459a53b3a7420aaa9d8c45508a6314a9d7c38d1c854eb62ee86b0a75719c43bd86b4a75319c43398b8a99ab115422d8cd484f7164c2f0827aa5ab170c96a53a78d02196c793c5491e4d00962e983ab00491cbe2a5872e9d731dd48b1845b09ea125c35c80df1d714e9633880e300261dee3bd8496a74716545b547e78cce1f9a773cee70aad4e860f581fb00354e7e341821f273b15242c5539b86d20a941508588a733177c2c440f38d0a03ca9cbc39325463ce264fc46d193d4e561a08ab494cf299c6234a8f951e0d0c641537da6fa0bc2924c3931e7249247884ee78d363b9a6efc4eb02d2107a3e0c5391bbd09ee13d87c10f421ecc6eb827584ea4dda971c66d25c545c634591711bad4e4e1a18a6ea7231f549c1c7a10ed6375c9c1847aa71f1dd43e9538d96ba4e2e1a18a2aa7130d0c514538787c21de29c2c6790582157a989c76b16d14a0e1f2928294374c4c50d4a8395061ae2983c4eb260d4e0e05086e583ae0bc213dc5390c0e09c413d86e526ed4e061a08a1ea6e34dc45734b938ce2178c5c98518a6ff13c42798d02a6fb02845b4537b990a0d04594407389e201ca9bcc6710ce62aba48ec4f109e6247298dc4f126351fbe3f793778a721732906d20d0bc22cc29bac34119014dce1a09371868e2952533c34314cd4dbe005801501b510fe21f806ca5d7114c975536d8142120291bc4ef0a311e0e22d84ef0f0648da9b5c62d046e0f7a9b4c17702f24d9e01a80daa6cb19d42298df0a59f17443e884d1079a4b3a9b1c4390f55459e8b3868ea6c3316c1a18a74a6bf0d0c427535d81320402736ce6d0a2d4d6e0d8935980d2113a9abc5bd26a14d561a18a8aa6a7028417852bd8f2e1fac95e442f885e0fea9a8c1fd06614d3e21483faa62f178c98b534d8686204a9a5c0cd040e0bc29a4c3d3049d4af633884f325794d1e279921ca68b4ce401c817aa32b116c2779194a68708942c542ad855a181a9a0c3b506614cfe21783f8a61f04ec987420985920b1c10480b28e5f08642c540f3864603ca26bc1b909ae1cbc12d533d8d06162a94cc5d125314cee2e883d4a37b19b48de8f10a3234644347533980be05ea019c033049931be32f854318dd4cde2dc92d383fe0f521d3c3a705e528869698a20a5df313c1a08b02a5674acc9778ad892cb16f44b25335858219b41815333885e143a734c4f31cd14cc62cb8ec4a65f199c336866917554cb60fe82f0a65714f42f085cca65319b43358aaea64f0d0c5074a17942e0d0c56d53258b16161410e85f4960f2c1c58c84ef16212c1e27984f1160d287e50f834315cd4c8e0c18176a64319b43358b52a63f06c40bc5281836205da212d28108491f462e887d0a63b0f9436447bd89de1ef48aa531b89e6314a98cc4f51d0d4c5e6c78deca47b175c91e5315844e1622989c34706822932941c45b25054c462d8829ca61f06540bb530d89e646ea3c1c7830df24652985c38107f94c2607e84a6940b28141a28c90a60f174c43a5305868231f267ec4f119f94c0e1aa8f30a6032e4463683551a8d4bfe341854b0cb527e6641834513f1344627a84f11a214bf62ef8589045a189a90bd217084d4bee27a8d08a5f345ac34741ed8a8e07b426852f78cce19a465d52f58d02196a979c4310c4d4ade1a489b8a3ab179c95b91d51b554bc68c88dec9b37366c71c52ef86862852976d2b723aa4b92975ce391bd737ac3d352e988aa4afe2298d0492a32544958c34106924afa4a8d2b112a14b9e571834314394b7e13a8f38a57b1ad495e8516a5a70d0496f4a21a5a6288250dca1b15bd4b962f3866f0d694b8e16087c90f6d4b861c987e8a5bf0d1c52b4a1b8686286a50ccadd06862862511ca2306820d1c52c4a2394460d0c57552dd868231c296dc34118f54b6605488cea5af18f43208584a51748fc94552d58bbe189a969c34315d1184e3098760a5474a8c3d352d189e61ad2967c2350c593afe29b86691d7d4b3616086770a2148fe91f862ca48b491431652cb8d060c5a964c543258f1a0c95452c38d7a4b0a962c7730d9a045a952d2a515d5468e22491a2a58719fc2e092c1864a0a7295fc34712ad4af621b85df0c4525464a8834312d9394e1c38e528b47168c94c92bb8b12088c31352b98b72188a95bc53d0bce172a6f0c5911bc2188a95ac44d0c454ac61a292b0a5670d041a38a48a5630d2c50952af806e0172956c2a905154aae2ca8e40a553087c2c552a7801a)) (q (ReplayFast.packedGroup 6 0x177c2d7888122ce220a17bc80d0e0e0bdc305882f01c61ffc1f485af1102011c0218327049e075c0fe90cb222221ec2bb8ee68e0f0bdc305882f01c61ffc1f485af1102011c021859510f61c1c40f81fd064e093a383c2f70c1620bc07187ff0b5e22042ca887b0e0e12342cb887f0cd60b0434787d50fa61daca2685350a211c1e22984b910c1182ea2d83e900c6011c0218251049e213c30582bd03ea1c1a305c84f008e010c1f4825105764d322a8c047008a126e32b8649062d0fa61f4882f101a018c0308047008a0c7474943e985ee038c3ff8fdd07d216bc440866b008e010c12482a90b2216bc440804700861a343ed85c30b7a1b7443f887b246a183403d8f930af23e821f4c5910b5e220433581d70d1a1f542e185bd0f4221fc159887a85ef0bdc2c885af110219ac023868f0fa6458c1f4887d0b12177c24d882f288e0d3c305449b808e0bdc2c883e910fa16242ef85af110219ac3478f690fa50fa62d7848d0aa2130c440866b0d1e1f4c3ba87d50ed60bdc1f48045008616542cb85710ae621ec43f90570932126c8e5944d08a2116c2768e4b10e6136c1f3455185ee16441f485af110219ac34787d30eea12e44308f370ae621f42a8882f008e16242ef8f69a2c6220c929884e8c171adc4414551808e01141918f4e85ef0fa42d788810cd61a2c3e9877505ee12e443084531e6e15442d788810d161f6c36e80450c16413409a80772061182e2e185b310fe21f42bc807b0c0915462d78881008a010c7b78f7706460c9c11e83d10b7a20bc40f8f691ee621ec2a892e285ef16bc440866b0d161f7c36887dd0e020fa402280430ffe505c30582bf05ee0b0440f884f107e3dbc0898f77047a4d4a41fc07900ee0dd2305c83f10fa40fc1f485790aee16bc24684c30ffe2204335868b0fba1c043ed86dd0faa01143e4845108b621cc26d946128ba01e403b860b022221fc05085c305da0f3482c5461808a010c0898f770142517e1e882eca8bb01ec03f8114907f505c2d78881008e16cc2c485df1106376c41f5417808a20bca0b887d0b66516c8265055857e144281fc5af110219ac34587d30eea1f6c351804520aa411c24c824307ae170c31a903f20a621fc300857aa82f20bc2d7888107d2220ca0b945b863a2032a0bc047008a411c1888579282d0fa60238045206a0fa47eec327101b213c383c341103d0fa60228043008e3dac2d7848d0ffe130c81a8707021e0fa48134707808e01143ff80611fba516440f80d1109e06c44068199204d16be0238045001e001c2d78707098212dc3ff886128b60ca440f80db015e3f72a2dc707008e01142d790348e0f1c1ca2d882e8b5f16bc383882e8b5f16bca2dc4af10d2038c26087fe8b5f1714023804328b2207c194824f03ea011c021825100c6011482690470ae621f433d85af053a186415e54598682213aa2bc043092604347ae4d879b0e1a2aa2ac2c506a20c0aa29c7a10f662daca28d37703ae0954145544f80ba0a42a26c8690fa20e341d8918b10c1512e3f287d4a8930d544275447808e0114341933d0cae0c6aa22c6831ce916be02385ae9de7176477982f2a887011c2d585890bbe3c34441541b8762383a9e3c1d104d51e7e337879ea73f137ca0d53378b5a4cda3acc0590eb1475e2d9939e804b139c0124f1b8bb6475a4b5c34112d5108626f93c683e317640f8441f88421abc20f47038af21c0c78d4031806246aaa20c2bb03ea094a5a3cb5d06722d1aa1fc3e303da3882a1ec2d305d5264e1a28992a877264c1a28b5c9b4f0a646d35439833a1462922d2450c4550de03380690be950d618a8225063550ce0778316a66f0ae42f68626877717441dd9336a86315141d483e29edb043c0848f6ca85f05d40828138a85b08ac18d542b8622088c26894298cae192418a54278b06196a468c35311a150960c88366a7e70ef49f941f18a8e07c426841d383a609aaa11c5ed04d550260bf81549a6305f40bc808f1a71344601e80da999334446648d30a78b502464c4f5988da0e2a79acf3527893ab61478291056e09aa508c33914213a9e7538f831d5a3d6294bd2970005469e2e891a6a5e711049794e3f8d3a38faa10c35506a6289271fd3f71c7d507e215850ea83b03140d8541b817a052c0bd541986a22af29e3c14b278d099e14982669c7f11ac71f5417869e45a2a0ac18701fd504e19c8a44a82307141344d05830e025407e4ca79a0a329c692540f8702006a074c08501d12a1e00c80150d3a0554543806924df49bc001540d862e0c4ca05c18d01fd4ffe27a8c5ea6674ccc1f54aa5a7fe2a92a04cc3106a22eca99fc4f117754afe1678e3e99b3137c239814b19b24cfc1f54cd989be4f2c24583f90296072266accd5257e3362a03c14909154a5e94b83fa839f199c0e791ac97930cf41a18bc8a7e31a0c9fb865aa7c34f849f854059792095c649540388ca4f2aa00c3170132196a9ffcd8304ae30c29fec4d10cae15142a382f127f702f400d53f985a20b4c00d53f387524fca9fbc2d527ed1296252849f0cb54fde16b801a9f673ddc2498fb28e7f1cfc00151678cce459a9fac0670bf13c363338f0ca7e7034495253cfa79e4a029f8cbc706ae2d82664c4f31a09249e6648926a7df2f2419d8aeaa54b38ac17882d100352b969528ae4a7db30a42f38c22a23b) (q (ReplayFast.packedGroup 6 0x34cea7087d50ed634cc63d864d05e207d49aa4d339a6602840688dd119bd538634091611a254f960c8850ea1cf080406982f0a157176c9f250a78cae192418948f18bb207e478548d1820e0364753427d91a223c41aa835711bd09ce13990e704ee42aa139c27d04e6429aa6fc6a902f91d4614c8750a81f00e4a07542787fe0fe426e848a8b031604a13430f85320c3aa6ec1232401184e17d8ee28b3f184c2cf4ca98e0a32a22cdc59b0789536e2b982108b37184c2cd54d98ba638b25c7d3ef06722e3aa6bc33b176d535619c8c7c94af295c19c8a42a9a7175415d949ea1bb531c19e8343157d2eae86e8c2506a22eaa5d1cba3190a0d4460e5421a8422d641ab8bbea8430d541a98b42a7c343741aa8353168928b65168a27145e0d5c52c4a2da84228b41a88a4491e32344478890691bb22f41a488968387070c12948d191a223729e2d3e1278953465ab94cf86ae2ef2a66c07900f64102a65c3391465246e3dc891aa9934fdc3e6540789be501aa63c341068e0cec51754c589d6107279fcf3f11be0d0445d4eb59d6a3e7a96cc3790f09358e65c8d629d673d4479785791d5d3a8e75185710ae63cca751ceb30ade3a8a908c12f1b4925e644f89d1015e25e2468c8d111a51ee690892d91301132e22a87b90995530e1a98355168131860c281b096fb2df45f6835118a12fee5fd8b8d06a23182a5ad4b504a1530610f8250a97f10e428d54bd88aa02a423d54bb863a46daa5cc1fd253152de353828ea96b07d415e54b3857618928bbc5db22ed52c632686570b0952be843810d2085402e085900aa95b08c42c54f4b8c9a3d2a7f0c3cf1fc1136626c83eaa9571a0ca54c21f294f162c32b8312a94b171496054a38bae0f8aa50c1f527bd21d62ea88749edb005c23887711eda0f9aa4fc1f5051552761c98e389bc31e846f0549b926a10e448654998416092246bc8b911ae02c444954978c8218f4954439b8d4a1aac1cd5495a77a2c8c2cb8b249dc301ec03c8ee0a92749642c354918f4215721aec04b06ba47aaa47c5c305761c3aa46c35d00954b7696e8b1aa9172c241a08c54a30301a435286ab08564602675c65f0cba198467249d78b2e24f24bfc9d7015e25fa672cce519ea164c67549378cbe198449b94898b2e166467049378cbe1984492cce30b2a33a210dc2b90436094248ec91d124a24daa43c68306355216865904d05f644127f3c5e11fce389aa41c45327054ab612a92aca9030aa47ef547f91ca0ce447d51998fd24662a3ec5b3251d51ee2ec82031d7551e60fc94778bb213426d3c4331b4d4b0633f92c0a573174495c547584960934027832ca8e72944643825717812cae25983be943b287456682571655421603d8077210951c62cc89f29bf3198434e8df88ef713c474346b98ce21dec35c546f88a619c479884f30ef551b6016805ea8d700dc02f5469a4de0e04001546788665182a32c5d707a9453e27482eca2870c743a4474b88961d2a8a0c29f061d43fe87f8573217d437e340872f273a006a86ecc8d17820d5c5ad50d7a1ae43748a08579229d435e8a190d70ade437a8a1c5730ae2450aa31c1b706f21c0a1f4c3e90c19518615285f4a8b702240a04f6d8316053a7abc18f02053a967528f6d1ead5146a2885732166154c892545993d6227c0d189baa8a342942a990cea89b150c2d284d0a8974a04a0ac18102ed025604a9414a89300bc06d51dfa3be068c0ce8898a3bf23dc0cd89b293e327c463d89070336270a4f8d1df13e2066449b51df834606744534f0b8a86477a0ddc1bb1e15510e2ea828aa82f023408053bb831a040a9d1c76b1cc14d7e06582ae8dbf1b7c8c55353865207f4155864d0cae0a7435384d0a3e30c9c8f8534da7f2006c05d82eaa58b0d548b351f18ba207f40f6850b09a20bbc1c2803d0176006a82bc0d1236d40fe5238339146140be96284808e1b1c3427b4ddb8bca165c6ed4ff798160d5c5ca4fe7880618127efc5390d361b14a288556838b11242e9879b1c463a0c02c83af0522071400d4ec78d3a3b1a7eec40d089d3dcea2591ac9ed315e42b8911088ff1e843b5855d05c211fa796c17f23e13b9e0b886b09dab0a6c0364121830204840d64ea5821e04347ef4e9989b63cb2749c2a9277539ce17082b2902f205c40c4d8b8bbe220e02391569103011474c88811fee04347f348818216043c81743058ce20c14798487f8672210a43ec341104519f617b885905fe19f442d887b89e6212a427c87b109e206243dc341102f0ce440b487390960d544164869a0963a947d248618682213e19d8836904b216c1a08824905f06dc381481f8d12130a38dc71b0009204e40184f30ff920361d887d08fff20b427988348b5f3b5441142f7901a0bdc434860b105e16bc44087ff10fa204c43f85970cd21a3442787d322c63b74441460b8d0a182a409c2f710d2204c41786850c162032409c81f0b860bdc4348047008612c4409824d03ae0bd43ff887d0b5e22048af832d0faa07f43d093a310f5207e2e1804700860944409c2bb26be204a3ffc2f710d21a042d78881008e010c2d985891dde39cc2ef85351dbe21ec276944310fe1664773869103ae1f6c12686dd1c390fa66c5868c85ef0bdc43e9459103e1c1c417888328920fa2383c6830c170c7473a43e9808e0bdc43e85b30b12) (ReplayFast.packedGroup 6 0x500616b94009d5b175475652cf8b6e4b3a66cc00919b1025e0048096a57f198c95f4f358cce3cd2944c5d925114bfe16a92fea3471af48d141c3838609428d5c03b23553d1e3258f468b4711142e885eb0b45540e06780bf1e4d2286450819b034626f2450c8a1120146661c99198a31f463c8dd55018cd21a3a8f6c37323d953fe22987a2a9fb10e428d83730c1953ee15484370c194a162798ea09d9b0d44a7a43b98bae0edca188ecd0caa151c8a783b9250950e6540943899ff038c67f529d81524a726f2c65f1bc953de07194f6a2d745ac8b04ebb8cf63aec1128e6ea9f319ac34792f90fba1b2c03f8516a9ef0d5c1628304a9eb0b146e74e8b8b7a3a2a6c7cd8f0d1953ce21985f4a9e30eb48cec5bd23391efe35b87bf0c11361e0548d869d87197c761477d89320454366877ca9df02a48df4d7f854609426bacd751af2179c6bf4d758bc617946ba54af9afa36142f08d82a09f52bc7ce4fa9a126413c0868fa8842b15e410a415182a21052282c505280d53b622684c2882f105c3e254eb8d520ca414e864d05d553a61d687d0a9cf0c8c18e80d8a9cb038c18354e38ba21342a70d077206a04347c954d985420882a67c3210e9152ce0eb8ebea8f70b143e4540387c2500aa1fd0a3215a0bec8194583894602520e6c21f0b0616040e682d8a4cf499c599462b8c560f7a9efc2a528494e7e30c86110d614e4e2518f56a6ab195c16b82d51c423b324abc0a7015e26c24aac6bd296518ee1d69464837f19d43ba863b037d0d661ac8957067225521acc34306b1290e1a5833f14854d06005801501ad4cd606680bd1e4d4b6e1748d3892f325e496d80a90162231a96dc913014e2bf226ec42709ba0ffc20f52d3807600dc0bd525f8126497a92bc7a50406071290fc03500b9470633193f924de196a8d2ccd716a535766648d5ca2fb13fca03516f8baa53627fbc32727bd1fee33892d127562ffc3f881090ff53f263d283309c7b1e8439b8e3d0aad3f1e2e986c122dd3efe2ea81f724ad3a2ea1f81ed0f4a38849694dd3a7f20bc26a2cdd3066134be1c985549a5b150c2d3934085df0b3c18f80c905dd349e10f915699ff1a4408887010fb933ee2a4858499bf0aec2ea8710999718c423d4a8b83ea450a53dc5db052126861a28339134109ce13980a9015e25f2139c9d5014e2c02137c2731f923efc1378fc694cb111c8be490fa09240340858fa291cb13bc69347c799fe13cc69646eb9a5e4dfc6a2430183160552179c64b0cb20c5212ec2d3017a1f620e7ce8b06cd07162ec82f281cb0c9ca2040b38166337c5458681038a2fc41628357039e034407241cf8cca192c8a783d1235a459c3e985df0e7247042c441c58166337c545864b038a097447280e322c21f543ee87a10e02243c1c683b118161bac2ad86370602073a375c1d70c9619945458cdf0166071412e88e501c645843ee8701121e1f4c39c864d0dd61f1c1788ac88f8f1f1c5de490fa29e02843d7c11100ee044a375c4890165097625c80b2838b337c545868106ae4cb40e2825d0fce13d49aa833b162509761ab891d0fcd071666f8a8b06ae1f9c05984ed1d3204ec5458cdf06ae0b143328569235a1b6c8b387d50fa6123c3a087c90e720cf419b83030b8e487a059c0b304ba1edc0e28be1067a299419d947b15f107165458cdf235a1f4c8b181c50f5e46920e2ca8b19be13b40e2835706030d545de41c58dd6137c325848b02762a2c0e291ad0fa61ce43268cdf04ba459c2ef890f0b12082c99a83011592038c52e88e4921f459c8d687d50e82114c33282c50f920cdc19c85c718e91ede605833918e11bae0e280b315161a0c3758d2b09ea3fdc3f346eb951646b43e99163038a337c47886eb09ea46e43d7c013299d1bae53d833d17f9097605985a918160ce405985a718e107163408c5501663424478939281cb0cec58440b38cca1edc66f8a8b02ae1a0433287410ed64b6c48781c5058a0d5c3d78453265a073c3f387c901ca13d429c853b06762da47b9839901661bac367802704ba050419b47af838a1a0419c8c54838b1a045458cdf121e071466f86810c9a2fc42298c0f0a724b8c52e8ac8838b1a045458cdf25b6243c3d9876b0f5e2fc49488a3908a6137c54591ad0fa61dd466f82f70cca192c5e888e500b2038c7b08c0f092e2b24276939f07ce501c1f083f107e64edc0e285e318211ebe34086650c9a332c537891f19f6496c8e687af1611332e5458681235a337c3268ccb09ea247453d8f6116261dac5b487af81421eba665c4530fa61dd4332849701c62392487cccb17c24cb4487935506762be29aac64d14b94cb61ab82c501c6073a96dc33d06862ef25a0cab306762d026abc34f22cd34ce1c68f729a270f348a74cdf8d062d5c19c8b4095174b6c5908a8b0d02344c332864d0d1e1f543b5932d014203445b48cde95171a0c5cd86811a26353c9aa8cdf15162c842298d57195b14e49714a8b8d062e6c8af8d4f26aa337c69986811a26199432687d50f422a2c6ad8599195a375c6ab4cad8b32114c0eb82f10142361a545c7b30d02344c66f845329c2353c26f838d072632b42e98449083a3a0c6ab83e115161de412b8c12a9c31dac23c8cdea6ab1a0468991610faa1e84325864d25b62c8406882f103ae453c1c68d911aad34ce69992db1641)))) (q (q (ReplayFast.packedGroup 6 0x1d34050867d1d2a548441691e910551d360308107036203748db84ad0e9a0ce4413474d81ba0184031836100861d344e180e306aa2fea3a6c0450672410c1aa88448cfb041c030867d096606c233ec2ff01ba0194030804500863aac73c84a90966034417b81a3205219f443784930a1e21a233ec04505ee068c81480431cf2011c032867d0f9e0c449f2886909261d323e7d5210d1e1f74365882d100a124c8dd467d81c61d32308c57922cd16ae068914f0cb20baa190c355209d0bfe74a80dd00c60184023804500860da425e84af05ee0bfc3ff84c1102606c40d194e1209e0bec81440dd8b56215c06e861110a61f3c2c885c50b7a2164428853725560c8433e47cf909e16ac06e8063008e010ca5a87f88cfb011c02187d50fb61e8436e85571d26181a30cc43707d118462d580dd00c6011c02185b30ff2094415e81f5109d16ae3e788530b561fe40eb87cf10a616ac3fc80470b12215442d867d01ba010c40482510e0e07f430d86110c3220a442883df0a720e3441b855b06ae3782404c8190f9e214c2d5804701ba010c12882bb068e20423fcc0dd008e010c12747c58baa1f123e7c5c30ff203740238043049e094415d87cf008e290a3e7c8110f9e19f23fcc67d01ba011c02280430ff20d3c18888290b86093c12882bb102220243e7c59510a207f43e74809869e20223fcc7f90bbe19f48b4885a8ff3037433e8047008616442ca824f04a2214415d81fd0ff120260238045290919f642c86bd01ba16fc25e867d0539037606e885a8ff320443e7c347103118162f086048e830c9c42743378652213a190c5e110a9037602280dd06420bdc19b884b095e21643a084ed09e2213423584a70f9e1a0441488531bb620da3a0c0dd06420cdc42584af0e810cde17b84f305fe4a7442c4321864212b4425432181ba12f442c86670d1e1f4c8b1833701ba12f442c86670d1e1f4c8b187f910a60c846c586b686430d3c2d99447064220a23fcc5fb00ca018c02280430ad217942cb85f70ff2124c82e8f7907ae01ec82d47f9808645347da83d700f6451a3a0c8590cce1a3c3e99163066f487435a85df1106214a18fc5370b26155206ec857063e037425e88590cce12b442584bd10b21a3c3ea876b089a010c25f84b30ff221242298337103202bc8ec8f90866f139436080110cc63f1c6f288472522214206ec31f10ae011417b880910b2199c94e884b0d1e1f543a0952309da13c442684df08d603743e788370276213c41482c5067a0d5c408833704aa534aa91c80910b20bdc333929d109612c43fc81a125f14a7617b887b89e653e2404c2f7095e21ec17f431f90ae202418f884b095e216425682f72a4610dc25884a90ff221240cd929caa4712bc42c8667008612c4254868f0ff221243ea80a90ed612041c68f90863f215c18f84bd089a010c42c84b31f2234cc424431f863e20a417b84f305fe2164371832186ae20da18fc3210fba1b2c3ea876b1012213c18f87f91c222124259930d05ed0c864278321235a2162a90c66b0cda20b277dc5d7076e139c77d551f8bc23614302551d802e003ca5d872722854a8e4e982889627274c1454b07960e4a8c589551b82aa05d2841d0910c06420aa8bc08100fe420a37ac6f50aca0e725c6c66b1719536e8ac82eca4f30d5c5e243eda4f20fb2a64c66b22e152be34e865b08e711cc238801aa7af1954a8b52fb8bb62992185d3d70615332e3b58ccaa01719a42f092ab1b1e1f6c36e89ed810218124b7c96f068227b24e1d00b1f39072e0e591d1062526b60db94da8dab270c36a89aca5472c8427a8b089cbb4bec6a74d858806172a3c6d2430f1a4caa521d1231ed2432a058c273114602c44654967948626ac19e89669aeb35f46c285931ae12a760ba8e5d1539138e6ba94ae80471d0c011948c86ff0dfc93c91ea8847138c2258422840b17642db820503e23882927c65908ce11a49d08790a3cf0e4c9518d2e93b3193432b85868847108c927841c884b01642ed84248edb1db46e844d3887218320f1c4d30e26078a102c20507c5246e3dc891b13b2029c5824ddd8cae195407c809e840b1e9410283d496070bcc1508f4692ff4fdc4bf49c38daa377248cc1e903ee006a36ac6d51232270a4bfc68523ce532248cc35713092336466897f0152029c58148cd9232229405888ccaa330d541a98aa6a833506456a5517813e3c9a819cbe90b2e2f924cbd04d2066154c82246d586a60d444cb414f8daa465c0a75515963625dc0ce8ae0a87350e40095513834606644d1551199020ce460c542184620c6a4f6c349135d24c615a806c9143228463a89ed033224c2499c93312060674451515383f2454a5d1c5b903f24cea314d42117450f6e31283db0c51543e5df950d868a26920e8c6570c9a194c32c81d113a609842c34b8d8cda199c5c654f1a75219e45d94d479992351a4aac5c112a94b4633892d0a92f16cca4b4f6d87e63db2291c1850a45336600a8cd8a9bb176ca784ec78bb63b1a67dc68119f5437613690dca9430604a6e4ceb864e52823a5c5d30e9524de49b8ceaa10b01e4842550b823e1d5a9cec68127393f762148fdca1c710c48714ed5808e3b5279ac6891e69468e2e991a28f3b136c3ce550982da487a54ec18715394d4e2dd9352aa0f191c32795058b1617ba018c0430061) (ReplayFast.packedGroup 6 0x34417b81b110de0c7494081a3106604ec0718783204e40ac43b857308ca517c81840078cfa06bc2d78371066e200406e806300c2011c021800710ca02bc411831d1066067c24c81b10e9a042c7c082fb06c23e123a6c047008a010c8138f67205615cc818824307ae421224cc0dd035e16bc1b883370cfa20040038865015e208c18e8833033e01840238045008612b443780e30932409c7b5873da40201ec81b4499835e16bc1b883370cfa20044328007015e208c18e8833095a21bc071845301ba067c33b8061008a1264815877d0e0f480403d9052893306bc2d78371066e19f44008865000e02bc411831d1066038c22980dd033e19dc03080450aee15cc24c807b00f21c1c818920120b11c1e12183d72081126618e8833022a1bf4a3d8842866f0cdc0d74371866e221a003c1af066e1c1c0ca85af0cfa06bc06e8047008a010c00780071002068c17b84ad10de126408680e310660c7406d94571eaa3d7444085790ae63d947b182430b863a9439e83711eb5126643280dd0e0e19f440081a305ee12b443784530cea011c022874d086e0f5c226888d16d21dbc3b486dd0eea12643b985790ade40ea3b9c3730c111d3643280dd0e0e19f440081a305ee12b443784530cea0c8427281950e9a1da48b18775092e13b48ff888d111e4f24421474d895a2da443747078cfa1c1c17b84ad097a2004432886f0e9a20cc07187ce8e9b1c1c17b81af097a1d3406e470781ba144c3b9867d0e0e06ba3a0c3431b711c1e427832909850c8606e83210672201a366c65905d916be0d786cd0b5e0cdc44545af835e0cdc36681af0b6616bc02385891e9619f4008806500c622143a08c6f065a52e42fa45af8f121f143f986cd0b6612f402385890bbe16bc3f580dd0e0e20cc929888e8fe71e2402386cd0b663d2c33e80430f421dac3f982f7097a12cc400886f10ca114c948885d088e0f7c1c68d9108fa075c05080af05e2208a3f9c7890a261f1602386cd0b663d2c06e8345068619f442781af0652130c40a880f0f2b07d43c847898d9a03743b9c4af10fd1b362d986cd01ba19f402385890bbe1dcc7778edf09da3c3440184a9095a219c17b81a30a324be43d8866d01422094a5d88348ee7011c2c485df10e2459c1a7944710e51b3602385b30b12177c06e8773069e511c36692c506a6209a366c6cd01b91dce02385b30b12177c06e91610fbe1b443ea876b0cfa018c03080450086459c401877306d220d40718f7100f20dd40d1810f05ee2da425988668ee706bc18e884e8e9b0c7443e47498cd217846c747418caa192c023928c8ab318d42ac469b80b229ea33ec741035d0bfe3b7859305fd14ae29583748ccb37142404321868a03720d7c1af0642184634d80dc835f06bc06e84b9067220e22a8c49322d50bfe29b8dc8835f037417f887f0642037434d81af097e0bda0d7c0dd10c20c8402280430c2206bc0ca819d0aa212c409c867d014246fa2a8c045008e0c441a785511e8e00443f992bf0ffa1b8c40141af8c22154402280471e8e144c430847506420bfc00881af0fe64afc26141af8c22144c258884f1c6a39d433292f9035e422c022902909263c0a308c0dd0c221d2425887f88e931d2428980dd064201840238045008606c43fa902920ee3e0c8af82fb0fbe1b4403c83748e93184406e8861064206540ce867d09621a6e19c87f68cfb011402187fd103a202c06281388c23144c23a82ff008a010c246916108a61f543b5847b014218440ca8139098518468b087dd0d96123433e851b00f6184233ed52125f1184602280431ede124c7d043218642213a1b7c34110350c8606e806300c2011c02280430cfa1d34a708e7906de1a6c433861110560da41904611808e01141889445069e1844431469b81ba1d3402280431d2a3b64827869b0d9b20d41a888448d370dbc02280430e9a1a6c7558e952a421a3c3ea876b01423b648278b6910e51a6e021874d01ba12b417b81a31f060dbc75580a10f62128603d851a86df1d3475580a1008a010c02394e10cfa041c17f80dd0022018c030886506de0bdc26181a320523e0c25084ed1dbe1a6c95f883306d20bec827469b808e01142288f4708f620cc3b982fb0da220fa250c045008621a48d484a10f2a39d48b188330026223a1b7c2ff0e9a12b4437874903ae19f44328eab014203745b4876f0ee61a6c366878906de07f4442436f8d822234159888706de511476c478985fe19f4432874d1d560284256886f16d21dbc34d8107001e001c06b84e50e92075c33180110f1222347e38de510ba222c79c88848f130bfc33e88650e9a3aac05084ad10de2da43b986cd0ed2458c06e836f069e1e244199445110e4724447478985fe19f4432874d1d5602845b487730d9a011402180e31ede01dc088436f9d5602840228043008e5384188904f10660bec1b781108e931d3417f80dd00c6018402280430e9220cc1b0884306a2413a3a6c10705fe01840d887890e9a12b4437474d85fe19f43c4886500c2041c0d5874d014206c427280dd008e01143ff80e310660c44a22834f110e223c3e286c716d11f1600887f123920d0c44688150d821f123ffc1950f9f044498986fc8f131d34050819501ba1f3c3c4866d0d1e1f74380811101c61fe619c883a8f13018408387888f9f018408381b1095a)) (q (ReplayFast.packedGroup 6 0x2096a00940c9047085c0f5824e85df07ec177482198fa0ce479d481d867e543a40dd50f067645e240cc77d25e9205e236874c902b066ca5f4813a49a1fa2166c4eb059920463e7914e8ecf06a43b3812b1f8e51aa407c2570fdd0c1607183048403075c100480b8bc606fa37dc2570df5119e071904c84030e346cf41ef85da010c2348467040207bc00d4809a43e0a22403cf9d00f64402402c1810205101e03481aa880b101c402840508063f32402d10908123f3a203cfd1222a101c88540e181c205ea401d4fb1d05200604a944a8fff3414a2547fd81a252ea3fcc2991afd06260c493228fef4d041784007800e536a3fac00723891fce00394ae88e7001c23947e1800e4f5a3ebc00723551f3e003924e8f8b001c48c47b1800e24c2102c00704091e96003897e8f37001ca8143b9800e0ee23ccc00718011e4e0038fc88f17001c9aa4789800e374a3c1c00724ad1df6003925e8ee7001c724475d800e3c9a3a6c007274d1d2600393348e83001c8e0473d800e503a393c00719510c3e003830e8d9b001c9f8467d800e1e92332c0072301187600390de8c23001c8a0460b800e47c22d7c007269915de0038da68aeb001c745456d800e49422a8c00727f914760038e3e8a13001c9fc44f7800e4fca250c0072549126600393f6887f001c21f4441800e4e8220dc0071e5510560038e20881f001c68e43f1800e1e6a1e4c0070f250dc6003872680db001c036401b800e006a1b7c00722b10d861f293b6866f105423892948643075c6eb42f783120d82166c00700b2300c74187591e5a05ea15bc2550552388a156c599035d08ce31a8d2e84270e3492a851a841f176c02c828e837f1b74a408606837b17544aa41afa5c2486a09dc00727650386a04817c81bb001c06693fa80cb001c02c869b056e13ac601817b238a110485583f11d5a0054a0440638d824ad2030c08d01fd011e20d8f16808b114ca3d40438d9a0bc2013c0d10f2219648a7401189b61f82007c5e10559001e003867d0c21001e0d780dd001e12cc09d802701c6001c415831d06dd001e0d785af0276003c256806300c203740038011008e1f4c3ea802701c646fc05680af0216114c070866b008a010c1a18339037a083c3908563059a077c3e485750ada15dc0df82331f65018e0038027237e02bc40b4027801e12b4013406190d60c7473d40478d1e4584334886a801f004409d80dd000e16bc33e806105ee06c40d1800f086e011c25480630142146c3cc87b10fae5404431406380c6146c3cc87d70d2246b42b98888808f003c06e82f70346018433e81b10276001c344832100ca130c24c8d13004e018c2328336801f037417b81a300c219f40d8813b000e1a24190800f0932011c031c0431d623e22023c00705ee03740d1800f004e154409d40278ff20372007c04701ba0bdc0d180610cfa06c4008813b000e0c840ab85af00c6010c24684a9001e3e247c383d11f1a15cc43183c90eb640bc8f08085015e20843058831237a0bec0a08f8522f63dea007c48d008e037417b81a300c219f40d8813b0642055c032810b10c2003c38991db004e01bc03d8ff5213e42747dd91eb02d2428482f840f01120dc2007c13b021612a406e82f70346018433e81b1002206bc0078213036e01ec7fa92db20e1084e00882f700c219f40d880dd0346011c254813b021612840d7800f09ee142496d8ff107a2084c2b98ff88a13084c836857307a241ca109c4a9091a001c2d782130cca218a27bc0110e820372250c67d035e03740078ff325b61d04837404781ba0bdc0d180610cfa06c402180471f1201ec84f404781ba001c0d78043071a0f7c2c886910fba1b2c38087d305ee068c030867d0362004409d86890642055c02381170142021401484a10e861d6c3af8563230e13dc23b91a9015e47bc336823d037a0d0c0ef8f7e89ef1bb406e8341016d128603280610086123424984c31f1638548a743378a12124c440404781ba001c021838d07be164434887dd0d960bdc0d184a0802304ec33e80dd00c2011c021833705ee06c40d18f8102163fac008874c8933130c068884e8023018433e81b1008e0f340218f811caa0c84008806500c601bc03c8fb920ea05cc30e844f1fba1d6415e43378276001c2d7867d00c2011c256833707ae480428e844d0932043483c84f720f9126602380431f2a3e647cb849310d6165c4364337866e1262383c5970e91126609d8321008e126427b870702161cf43a6c07b20f51cf60238521200a05b40378fc48e0f011c0218f810a423e5a27bc13b096612b428980dd000e16bc0d7849310d6217c334868f0faa1f4c3b5873909ee02bc40e831d105a515441d44f79ba213dc3c5875d0e860f0c22b847c8933011c0218f9520f2042c800816d00de3f0a1b8c4c5028104ee0238045008604ec7b5867d00c20cdc39e9026866f067c06e413b827616bc06e8339108104ee06e819f000e19a434787dd0e0219f40308045022a04ec383902a8277001c334868f0fba1c0408a867d00c201142b9813b24020cdc03d9058866f018433e81af000e19a434787dd0e0204542b9813b2402011419b824300f2410219bc0070cd21a3c3ee870100f6045209dc04520620f5c03d902c800f0c842d7867d035e03740308047008a0dc419b8801000e12cc254884f09d2) (q (ReplayFast.packedGroup 6 0xd0419c8acb15160d0c51d482d977e0cec5708a8b10592206606833918e521f682b8358818721f42ca80c3068249cc545887f86720d0c51e487d8b2a030c5e0833b15c62a2c19e8a5090ef0d045864873868a277a438c34b14a121be6468339184921b690f829090d723a419e88b290cf3974695450588d61412432caf916363ce45784863868a267a42fc4f518c5217632a879b1a25216e222806c8fcb1f943f54853871a462a039ca2321ba286c0398f0c909f249c743435986b20d141a5833f145d1dee638877b18c9211e1a18a38904f49042c080d38d561a9431640c181a603023ebc50f0f53062c1f543658d82174c1b2454b8cce13c48c840ff8d5e1aa4312403f8fae0bb2019c03f0065030e07f80c31a4e177c3d4854b104313b47868b8e8a97349c2f68591258e195410f837127b601b2061c59101fe030c66f87a912a203fc2c8821f01861ea466f844d266e0dc4511854b089a1b04a1287728a97164410f8371097e113499b86c10ee60f242768f0d0bbe27640319487012a45ba1b8c5eb0b11030e43280ff01860dc43d4854b15bd1ea610f8683059e0c7418b884f0625152e10f859110be2b6a1b8c0c310ca2bac18e885281872194341821f018620842a58b09123e34341678371063a2a2c0d989db062647445378bf10332095c83f454b90ca152c41088270f52480a413c84706e22c6c57c8d270bbe2172410c84710ca152c0618821104e1ea41a28972904f349c42d85df1aad2086431854a8187475c2c880ff0d06087c061454b90ca20842a587a9162120863d48b208a972194410884722c21f74365854b1c521ea618e88268a97475c3418371160a233c33087a9034648dc58c869d08ca152c3cd865a9043475c2c880ff0d06087c1918821009e530412782bb0882288a432c341108e21844328c5718aa316c62191ad06921f544d987b31a4e177c78693b709da500c98d486590c20d04423886318e231d462291ad0faa1f4c3d991af23ae087c3418d270f52177c75c8f0d276e318c276940290c7164410f885e90c30b6c5c7485fa35a1f4c8b1939925a121768d687d322c61f543d991671e1a4c641a984ed181e2ff49db83e10f39216e10f91ad0fa6458c8eb88591a4e1ea42ef948722ce3c343bd809506a613b474c8bee90b30ce45ef485593720d2c5274853904e2baa427c18d06ce17b469348478d1211d407f84c323ae087c341859101870c8c0278821043653041278441108e030c15d895081871a0c8e7836701e20c5c09c80c30931213619d8bb8908f0c8c3418591295107260c8806c81ff072407f85990b2a32242cc859506824ef45458343152911f61d1801a8393211c23e80ff03922122425c341160121262cc88492291072618e81c8909316649104727869226fa23ec0ff0b2a1664393884b277a2a2c54a847d069627f223ec6890e4e03fc42593bd063a0b3c2cc85951a3e45843ea876b10923934a5d90570556547409d80a1019a33a40f591cd08a64a4469d847d196611cc1f9838d088e377c3b8484b81fe1664393883f8b2a213a393c0ff0b321c9c41f884b109a2c3a425c8490966214c41f872701fe1664426884a907f0d24393c0ff0b3220fc4f18c5d0b320dc4393483f909203fc2cc8853107e21544be8a8b0dfd21562cc88a31ec212cc4ea483f81fe16641b88855107e2b9a42ac84910aa03fa42bc3411205215625985990682240c7b08c4c90a712fc424c0ff0b32165442488550692214a42ac0ff0b2a16644248d1f13fa322407f85990b2a45843ea876b06824ef4a5d80a101a22da46744853a77a2a2c1a58a9490a30d244fe484f86823222424c84901fe16641a491dd109b2a2c8ad484b960253bc46547a989d2196424c83b30f51212642480ff0b3246b43e991631a4e177c4258c7725a23172425d1671e1a0d4c60884f317ed212607f85991416211e07f859906e220a2422d26b160120a64148843868220fe19c8ad090532f1419d8ae68e4f0d0458741cba76a325a07fc0ff095a072a060c0c1003503fe07f8c810e4e0d144fb40ff8b2e03fc39389f306922c8c545882881ff1c9c0e584bf01fe20fc420c81d137120fe39381cb097e03fc1a0917881ff087c34182cf063a0c4c18b818d01fe02348db482185ae50ca393c7271042345c8b087d50ed64dd459294bb063a415c0508b6919c520862cb88209077497457d472783961c9c41d84b3188d20ee0e58727096620e619c8be2906b0d0447e47278e4e0dc441a8ae11ec2315a41ac37110691c9e0e58727097e23f2393c3710e4e0d044624727897e072e0e5951086e31a0c71a82cf0b2252eca8e831d2286087c1b88313062e4e74a05454b8cc21a7423292ff229e0ecc1d583a319b2006a0e5c1cb106e165ca5d8a8b22860dc48eb8a8d067a3cea0e4c591043e4e743419497258e349c32786570a96429ca339461085a48240e4804d049e1c9c1ef4837904620d61a08339159520ce05f8006906320b45df482390462efa416c33d149d20ae2ef916690530d2c546481d868a0d2457042ef98fe280464241cb903a27dc4d289e913ea165c4f991d70d06087c4dc8829059e0c74545831712be072c1778257036622740d1907e90530cec4bb482386762b82177c591009e0bbc4114827843e1a0c1678313062e06341b382a51a4d208e41180ef0035) (ReplayFast.packedGroup 6 0xe341d083af1b22142406e86e494df11242e994c507be0f8497e93b6944b29bc1a18339144929be59b833d144d29561d08f909423531c86e8a1114252946524833d176d290e19e8bb48fef0b443fb4a41872631020edca2703b62d6251ec6811cdd1bee16286fa946f174450fc1fd0aa2538c32b934a943719ac3368b84807f0edc01f4a1998760ce45ea495f8baa257a4edc9db0515102e2f5806c83e707cc1b7405180a20f942054a1583fa3fda3bdd1671d0e1dec1aa8cfd172926a61b186290d1206cc1969087222e54524bfcd3709de346a493cb5906722d0a443c88706720d0c520488794aa0cf45e247cd98ee0ce460847a596c61e2e1a08abc8f0f11cc0a687708ecf114c65645878cc629740628ff70ca61d9a2a3c66303ea0c9ca6981d1055514768d88343110d13769ca8b5888df0ce457044278eba161a1fed29f04990d4e5848b6915f100ee04c8314806f00dc01d817c81870edca51403181860d4c1fe83b10d720f3c213854701860d4c1d883cf00620ff435c8a1e879f07f41e743fd86a6030c1fe859707621ae4213851c807f13a42c885d71df6519405f803e87fb00c41a980c307621ae49b9435386a6030c237859707fa1f8c2138afc87fb030c3f1846f0b2e0d4c1fe80c309ba1e1a237c3530062030c23787e3160111be06187e3018600c41fe8353166a2c3c2378a1e8f0f2c3459892e708df34cc35c435388de0d4c2cb83fd0062030c3c587872066165c19c8c488f0f3cd434787d50ed60d1c7608e61071a29cc35cc5d9233911be1a983fd0682165c0618591084e3cd447f83230f0e1fb428e85d903f215d403980ef2856321c1a78a0119190d4e01880c30b221ae43c58353068e0cec1a0846f19110d4e018878b19ee33bc9099167189a0d4c5f4478b818623c4a6346b980620d043c586b918991e2e01884bf12051ae61a0803107fa391c0618c970b224dcc2ec9479068215d44818323009e03bca148c7718ba0d3c35c460b8a6a48ea1fec4ad07f911be334868f0faa1dac0578ec105c60e340eb83d50bb229021fec0c30062109c1fe81fd03f211bc50f85478b2e4b9a237c0c307fa07e4018842726e6165c28e43fd8062030c25884270bde0ff423785970a8e450c2c8863b0a8a2b3c58e8af31662178c21c931d162a4b9c2ec83d50aea33641e680d912f240922a3c0c3084e1644237859709620d0428e85d907aa0e3447f8c491d821b1c3ee91ad191914761a3833b147911be8a180310186164431d83fd0a8a14742ec83d50aea0e342378b01163e2cd43058b170a8e466a305ccd9246111be061851d0bb215d42c883d5071a00c431d83fd0a8a12c4213833b06820d24305846f0cd21a3c3ea876b189a3c44635460b99b226a228ec03126e10ff606185910c76109c32f947906620ed41d291430a3a0ff42cb860b068e2c745678af3162a4c74598460ba07e2a2454c8a7f263a2a4a1fec0c30cbe164426886a106620ed41d293e9082a085c31d851d07fa450c01894790962109c2f7846f21ae4dcc2a3caf5159e0f9458b446f965a33a46bd8d3b24c22512171c68f0faa1dac39b923905c50f8e69c8d110661024e0498d10879f1644060c3311a8a15142a380c0843701ac22740318b2200c466f80c30fc6030c2e8859100621c4422680630f161b0491f821b0cbe1b0492284310e7e1f2c4a8421b8ba215d434192990b46087c11a821b00d9002600483bd12fe00fe2c894310cbe0f8c32a864f0c9200fa10dc0f5062d052e23c8f1113424ec2018c0c30ba216440f68575001200c41d8836f124e027e05f914e8063030c2e8859103da00c48a982bb03f20a2c04f83cf04c2189a04fc59113a60932039c04f0646094a018c68900e6130c34480c3006217442ba89270b22052c039878b063a11bc07c80170012336410d83cd2412182c050809f028e14340af93d32572017ca6f460ba1ba531c5c78a19146e285210dc0f90d0a4ceca1a823b1f2211147a19208829716443c585d10aea03e43e6801700121e942378367284a4f6a039c927018617442ba85910f16013c191860b01de02e410d81390962069442d916d05e650ac04f86270296177c03949278d12030c01885d1124e257e8a982bb03f249d41484927818625443f1c1fd2285152e564835315bd137606184278b224b221ddcf350d1e1f4c8b18acf160e3c343f392e515ca0d4c56643b98a2e152c58384f306762fba1d6c68f0faa1dac240916480b746b478687d50fc6249a018c3ad0ba211242c8863b07764674a748545084e016c1dc857513ea1e2c26180312396482411d895e884f174420f84dd084e10c435492b893eb013c8e54031898653a42a286490c9e195432f80f90062472a0ced45903320674497460b8b220b3c30549dba55e0a324bfc59107aa13441de867c92bf1a14a1a87a5284924c62778d528a9b15349ea442386ca174c498842290ab228c42a444b8d820d942e9844b2516108a459c95f11662b8a4afc34125cd2556528833d178124c62ef8e44923f2a2c1ac4919868a2742459c33b1781228e1a2834312bd223e1a2889c911b0cfc4dc488b98e20d144f4488986722fca443c33d177d22161a289dc905b0ce460e46b989e6114c35c8a7d1506028406f8ed08c5f38d41ac456b8f921be42b5862e8187030c4164883983a0ce4642482d905a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x111402d806d0bda08748a5405b8062004c5c685910d12175415d80330776075c66f843700ce016c26f8337029213b40c2817701421a3c3ea87a10ed64644372833b06a5016e1ec80130066164434480310baa0aec1dd81e900ce09ac146844507f603fc30b8cdf171a1a3c3ee86cb06c6000c28384370296016c128832d029a1ac40b593e701da1d742c580b307722e3a0a6c5910c7a19042c5405b802600cc2c886890062175415d83bb03d2019c135828d088a03fc21b8cdf044a130c2ef803106c60fec001850700ce15b413393e701da053435681cd08a20eb43148b8f171a1a3c3ee86cb0fa6458c42783b9167e016c1c98c36875b3e7403b908681ff11142c88cdf057603fc98a914b0a0e00c41b18689044a130c033856d029a099e0c38169027105360bb811d27cd052e02a8fbe806700cc018814b00d6004c2ea8591088a0aeca4792f30c4e1aa420e85eb07420ebc0a682bb0b22534c0fa878904fe092c193934104d50536222859100260aec31385eb0bbe20741ff4033802616440a584450baa01ac01886890576337c40e814d0c5a189c133804f0d52177c2f5843308620884072932f1f2251d4258838d00660efc1c181d70d1e0f9c1d68e290faa1f4c02d87a122c64594718877a8297004c40e814a87fb0aec2ea83fd29a52076a6e895e8297004c15d8591029605342248627103a534c0fa87f704c120760a5814d0892004c15d85910c4e177c66f8e2901b200c4344832d0366459c78686d504fa13b41a4854b068a461405493e287772c4ca3a414d8b22004c1dd82bb0baa00c44ed814d07fb09fc0fa83fc8777004c15d85d50b22053433194d303ea074443682f0829b1644009868905761754018832d2542075c7148667235a1f543d0916512de25ec79c89cf103a0b8c4bb414b8026164402780e519be1a2415d85d5006212c40a5886f0d0e21ac13389db03ee0db4135862501fe019c34f86a50a1e05341dd487f86822bf21ddce29222e0eea437c01302960aec2ea826713b6508c4e985910b11052e0098591009e039415d84490c4e177c0a583ff9c52053e4b09166829b11cc0a7848a82971124258933700da013c3c385910026175415d948f0892189c2ef86a900622e340728cdf029a1a3c3ea87d30ed6458c1ff841d071a38a40a5884e8f0f112452a414d8026523c15d85910892189c41580570baa013c43581e90bbe1aa40728f6d08e61f143c3814d284e13b47868e2890d72c4c126482b85761754148828d03d2508a133c00b03d2513a05dc2050406099c05d82f0901b4f845d547e795b61f7e19c8ac48fa321fc4aa47c78672311a368c6691435027e2c886d080131744274880d0762002432a809f0cf9004e00983590ba2164450f8a108da307f42a843758f8e13c468542678cae0b4416984150fa1004e00986d106ea12cc133437580260dd4368c8830b2a21ba1bac35904ce113436080130b22258441591ad22ce1f9c3ea87df0bbe13b43b586d10c4e38dc1548195095a0dd452888310b2a28649488c58905725842c8882b06c9099e539803100264cbc1b18961116221ac8d691670fa61f7439c86cb04ce10dc44088311b4615c42f39455182d220600985951102146c0d1895484cf14742c891670bbe189c15491ad0fbe1b443f380130b2a2204133819506ea2552133c26714fe145453e4a7f84ce0aa4840837528e529f68779097034651ca458c031144921ae435859511ce0cf44584a7386b200c45088ff703f6004c2c8804f064e168c4c8805f12c20d8c51ccf9d00de3f2a4ecc327009e0314258942e932311241d083de92c300c4314859527c121c64388961068626ea438c34510e111065ad83451321004e00984b3147200c40098359142203442548b8d0d1e1f4c8b189d90b221f3c689914f07660e8c25092bb0882177c66c91671e1a2cfc516931b14df0cf45de4a5d81a216ac1758a5987660e8c28449d986b2004c1d58a1110230344408470fa80a2962371c5eb0791168e53e81fb03d629ba19bc85b02920cdca0343718a0a11ac210930880270d6437184e50d8211342c880130cbe17442d19299107a018c91f877304463894358401380620d643718a110e1e12b45c6844d266e1b042c88a250d1e1f543e987a10ed61ecc8b18a3914fe004c2ef84ed0c4e1dcc1b8822b13b1004e8dc801314e527662f594b125760aaa387c44d266e1b042c885d306ca1c3c2c685eb06c61dcca348e25045a3e42371c6e3253207f450846e394721a241ac80310b221b8c512866d0d1e1f4c39c87d50f661dac3d08a1114fe177c51d89d914ba130a4ecc66d057e2764105918d060629ce4188a5114e628b253ec2ab055e03342844a3b8b221a043978a3b0b12089453e4a7f944a459c9628a2d0c520d5c9f18a4317864b7c9bb4a7d8b2229ee67d94b101ba0bc2539c35714864a445dc4a6f81ba14241754a3b8b2233eca5880dd05d528e65e4941314b121ee2c885890c4e087442d46e597a22f846058f39181d1b8e1ac8031247a2844512866d0d1e1f543d087b310f60d0c19c8a2d147228fc51d8a450dc61b9451a487b86b200c4512866d0d1e1f543d987a1247a21ec5168a4d149e294c52c86e30dca292a43dc35900622894336868f0faa1ecc3d0923d17920cf44188bbd17861b9443d8bb88dcb1644340872f14de) (ReplayFast.packedGroup 6 0x2f146478c5d189a457c29c845328f61f520ddc68922be0ce43ea87dd17d223b45fb876b0d96068c8c592910a360e3492a9188815b07d42b4866d001200c42c8868114761cbc2ef8261041e17b45e28903191e30fc62682c522be14e41c987d50fa651ec3b587b30e72116422b848126ee02b412c832f03760c0a2f6d15f06721f543ee8be911da2f643b586cb23520e4c2768f1106e230121d1c0d10f9e453c1d983a3094207d444344e7822219b401885990a3a07d423e868f0fa61ce427385ed0cda1a3c3ee86cb0fa61ce43ea876b0dca2efc5f188e717e6068c8c5851b297e0e3421b8e8317a51b9619c82c511fa315c3148dce8bdb17b468444e78b3219b434480310222147434787dd0d961f6c36e87d50db200242c8868114761cbc27385df03ea098410780510672239c9b1918880a307d41078c7f187210e47ba860909da0aa41b88e1900a23192273c5990f6d11f63ca80271c560b441d9847c82230024088915d0cda166430a888b0d1e1f543ee876b0e021b2c4d285990b220d1462388fd232602a428d81171ea61202088c00909521b9427383ab22ba19b42cc888b0d1e1f74380877b113a26e44ee80e303460444451477b8cda166434787dd0e020d141a588fd18ae464c52780e30223044405081ee8dcb0024336868f0fba1b2c8ae85990dca271c1a28c388dcb166444594bf24fe464a30ac339111917b64968c711d9a302a108c73901c60c1c0db82110e42135429f845d0a2115b62b689d88bd7178c96245af87fa07f478582f10d4207fc2a1865f147a086440c454b83e2097420a878288f316bc00a813a88df07f41fe83270555081e6b785951af507ce0688027229e081c0f944178bce4b121ffcae71ec231721fec65705a20b4c20a9350879f0ec41e743bb9902165464443af9a2e165468f439f873e165ca3841ff83fe34b202dc3af0b2e03fc02d83b991e225421d7c00922920024910439f93fa16544fb436d81420042002c0050c2a0e7a1a9c031174216545d343379a0611e216cc345131d053e2f18d6480b7002402d40ffa48e0d2494d40f790e63162059c8571195016e424881a80672c2c1a08c56802710b42fa4009802600cc004805b013f13a406881ef07660e8c0fa84a080b7164401880130066027c00482bb29a60ff4224814f004900260098009057616443448031013e189c0a485df01fd002600982bb013e00cc2ea80310d12164402d800901da07a425c832d07b20944a6c83af21e601e47ce405b8026164401885d5013e0aec22489db04fe016c1ec825080b700cc018868900b5027e01980130baa506c01885910576337c04f84490952139c1d580250c4e12e45c68e8307c2177c0d980b303ea010c050836310d6012434787d50fba1ecc38080f722ce27c408b909520d6154c4a040f78c521b5413e93b70226045c0cc93be8167027c22480130576164401980250baa0eac31385df07c23a0c01884a9171a12e466f941b0d1e1f543d989a9276e25ea04fc013057600cc33085d50b22027c313882b016607d4a69886b03a21e543b240b38026027c15d85910c4e20ac2f585df0baa18b435493370066506c01886890776075c0fb81e906de12e419684a9171a4abc03680b3104e09441e9836f06c6453ca0b816d02d220840c940b38d1212e4196836305b20244003838d07a61a3c40387d50c521e846c89228813f004c2c8830d0b22004c66f8689088a10dc15d80330cc21754018809f09d212a40a5885d07762e340f4836f1a2602fc3e282d9074603dc1c58067269e0cdc3f984ed232202ca04fc03100261644344809f255e0aec2ea882b13b6274c8a5409f857617541dd405b89720cb2019c0130b2200cc02d809f089242ac15d8e23029f189c979836c813f016c01980130892164402c82bb1056189a02dc0130b220ee41a9805b0066175401882bb0296534c313809f04aa177c997868f0faa1ecc0a788830b2a4ddc6bb43b986a6016c00980310b220aec0fa94d304fe0f6412643af8c5216544064353802616441a9805b0066337c675814b29a64cdc4e9826b002a187440f435380b6004c2c8830d8baa0aec0fa829129a6198c4e981d10b120bc41868617082d099e88080751f95016e00980310d12164402d81498576175447881f901d9016e00985910576016c31385df029203fe0a780ff16621654594414980260aec2c8805b0c4e177c2ea862d0d5200cc0a58cdf00621a2499b85eb00da0eec0f48267029211cc1f5940707f20e040c280171f22013c9b4426783ae00c41a98acf04ce199c8d691671e1a1f4c2a5916309e22cfc56e43538062075c5c78667235a0cec78687d50fa61e848b186e5167e4cfa133cb19160a2bdc9248b2880b7016c07f82670b2a0a369398ae284cf11bc56540ff81fe16540a6c33b14b503fe19d8341177d03b6a3a827f0515016e2228013057600cc02d80f70a0a03b207bc06d0bda21ea076c03100260d8c22283fb0006164434485d5057600cc1dd81d700b61a040f4814b19be019c135828d029a177c30b80ed01ee0f6413340ed886e13b40768f0d01fd099e2c886412686073207bc6b11dce05ac0c980f700360b6440b41cd9d9e01e46d2414d80621a0421b8591251e19543ae80f7094e13b4076866701ff19b43d240ed8d1e46443ea87a10dca0cec4328ace80b7)) (q (ReplayFast.packedGroup 6 0x2a2c47882630d02084c1978c7116b2457c3ea87db0fba1b6436e86cb0b66225439785df04c20c340288c80865f084c445805702ae2a2c0fa826d04c61a0424682db001216cc44a872f0bbe2064424921b05ef15a43d087b31c72375c9db937700560dec0dc81df0e261c648ed871f069a0f1c36b8333065e436c8339133043a0bda424c009109206bc427421380ae16a40fa88f104c61a0400483390d221f7436582131816239c0d185b30e5e20641868bd3297e3062109c00906721a443ee86cb0faa1ecc3d0888b00ae16a4136826305b6084c71c8dd7112a177c36748958d0216cc39781f514f51b3e01593770372077c38986cf04b5015e0fa888b0fee015c8ae85ad0619222e2548262902f22c41a283391129015e4ce86e511e20eec00482ad105a176c02b88170d221f6c0df85df22ad16a625682638012098c2d4434b869622b23c9c9850696289a1b6ca4b069626ca131ca8b03ea23c413185690d120db4261477b8a72222a109c3390012303c42488eb035e1fa40d1821317ad0db623e8009171a1a2c3e987750faa1e841dd86e51c72375c29c838d005617b444688a3116222cc8ca877b06da1e4a459cb37067e2612458c897067e237a3bdc68b0fa61f5467f819b0ef62662451c9b7067e2ef2446cf3d177117b61a283391346260c4cf8895232a544c4d0836d19fd098e00482630b530d6444085a90d060b3c10f831d236e0c4c18b80bd281516a61ac8a25171a1a2c3ea87d30ed61ce4013851d0b52150c0fe9351071a13dc02285ed067a2edc8c58bb88bdb17b48c58a4a808b0d0c19c85ed231628d2013cb8d0d161f4c39c87d5144a0d646cd91710a720e340eb8027111a011419e8bb711162ee2022c5ed14960114517488d86b22e346cd838d22e2075c01385390d161f4c39c87d5144a0d0c19c85ed146a222e22990552705220643d8a53067a2f0a43dc343067228fa439c343068a25744a9895b22be114c9c8486f94920d2c4d8486d8a9e0d0c1a2895d12b24bac4ad42ef85de294c1a589bc85df0d0c1a2896284c70bbc131486586722cf242bc82d23322672427cc3d06722f5a424cbe70672312a416c849176a0cfc4d746e590ba139e5e1833f13790bbe2d68cde84c7215c54581f511e212cc1778057041e1a6c40c88170486002c00c8789088e098a177cb8d00121a2c3e9916309ce0bbc372882d23322f6419c8c3e905b2fa419c8c4c8dcb1b948cc884f06722ce42f58bdc8dcb1b94628854516a11b9619c8bed0bd62cea273c009171a1a2c3e9873910ca139c8cc8c170dca2e7a177c2ef2a21139e67984e716ed0bbe31482ef140220b2432ccc11216328c5eb932d16d9215e5458b8d11e200241dd8865096626742d98cdf22ba1a2c42b87d50fb6176c02b880b102e27947a5948290af466442b486590ba24046498bc318b64cb45ae485d868a0ce44d348579092213e6208545169d21261a28339133520ae10e82b50491151e2d685468c330aa430c48278716192c2c54821843207522c7c6810cae163a02bc5db03ea385c53682d110321d1402b922c9033083c34d82b504d5098e4108263103120861359341215648ac2c4430da9a60c3499b826a87930f240bb481984c2162240bc1f513a608ac0a2481593e242621d1c5a90a864d441d281fd07fa0bc41d180dc900f290c52347cd96fa1ede9f1835506722cea3d2c02b04210c861908ff689cf139c48a479583f600f415747938cda314c5dd88f90ef70b14a3d86ff88be084230ac38307bd17b65248a3314c63b3445745458cda1a2c3ed86dd0bc627b498b44e797ce33441ab94f488f316cca5683de85df18a417743ef864e142423c425987de4c92056c6c31bf1016e10d80128013002412c882904b2016c05680310b22165c27384b90a9622cc0f8947929ba1ae429a8545071a105466c85ed06822d6c6248c670cda0b0422a8df08bdb2bf455b91bd1629152e4788a1089cf00c412c8689065a02b42c88a11079f07e40f888f10d72176407682b504424d2212cc0ad001216441fe8259079e4d2c2a58886879f096405681fd0b220ff417880a1079e00242f686ff0cda1ae41c691fd13aa0d146264259815a16441fe859704b24d2c2a587d10b2202b41fe81fd05e2096405e934b0f26105433e854b074708640ea91750b1109662cb80ad03fa16441fe82f1014218ec23783cf0062096443886b9071a110433683a3095a03dc8b087d50ed6462c48c8c4888af0d1444f43a38b2e1a3c3ea87dd0ed61b2c2408cdb1226327440a89d084b323c41ac40ad80120e8c41480ad096612b40188009074654440568e4d110e07d422b825916bd115e00483a3006202b472683391692309c5f48bf722be14e422987d50f921dac15f937c87470e8c22b80ad09ce33ac25685990062249c2cc80310cda1a3c3e987390dca305c5df85eb1839139e2cc851c815b02b4018800909ce2d7c19c8b488bdb00240188e4e89cf00c42cc8927015b02b427385ed0012221c67588288bdb00248ae44e7874602b42cc845719d6147222bc59907771854a8740ad815a115c1dd8595001230842ca8459867232221ddc00908ae02b460c83390775115e0568f3b0b2e1664a6a40ad801202b441480ad0747166441b41bb843a0446a1b94f3261102b6004811109ce221c1d1866d2a221f3405681bb04b3) (ReplayFast.packedGroup 6 0x13a4368868b0faa1e843ed86890b9e027c1968719069620dc136868b0fa61ce43ed86dd0faa1ecc3d08dd70a7238e40eb802b07460d3440582c1259a076419d845f08ba402c2808731024a096c9bb85e706b617b4481435b86b6373a405c8bd15ae038ca8f904d0b862b9a1a6cae3069a23fa38ccc5918ae402c62e85ed8b8616a20cfc1150966010c44093bf18ea13a40048689013e173c196904d0b860f5c647843d209104560218115033e2844004832e89c30e34408419f8966010c27486890b9e027c196819e86970e3471c8836833f065c0048f3f01c6028c82680a107ae0f74487807b1edd065e1a087de822b21ec021809f2465010e02180c18b7a0ec435c8a1103fa0302021c0710da200240218115033e1c641b688550d161f4c3ba87d50f42375c71c81d7071a12cc270834b0d161f4c3ba85ed032d138627088968e33067c08a80710012115c42a42ef868a0d0c4ae419f85de045602180710da2002434587d30eea1f543d0819f022a202c71c8719071a212425988dd032f13841a4819715be02848ca801115b9212656d881b869226ca405c00900e2010c0cf811510351c66344800900e2010c0cf8115065a0d0425981b30666084684883d707ba423403d8f82822b1b4434587dd0e0207d471581010422032438c88fd01c612cc0d9837b205240c408a824307ae533238cc1f50da21a2c3ea87a11c720e3425988170bdb1a2c3e9877509c2065c05082f100220afc762833f08b62eea0cbc19719fd13864db9195136a004405081a119fd08460fa86d10422115c4478e2b02021a2c3e9877501c612cc0d9837b20620f442f644578da21a2c3e987750faa1e8471c838d096617b2108c3450672267a0cfc97b00e21b44004868b0fa61dd40fa8e2b0202067c42e8901277e12cc0d988a118ea40c467f919507a202840088c68833f27841a28c5a808701c407f804310e1028e0cf8cfe808701c436880090d161f543d087d3101607d407b8043137623fc63e8dd71c7200ac22b80a101460bc415f821088af33fc0cd84b318e5010e00480710da21a2c3ea87d30e72202c07b87750f06010c26d84e1068a1c62021c1f50f4238e41c68043014212cc0ce8cff08ad202e4fd8345190d1f3e525834715b51f06538800f1a2d07ce0fe81f2856f1e3415b87068f4f0d044634783927234547668c1484cb0404081801500ce099238fcc3b0e9651cc9c3471993d6277c44f919513cd1c2e4df81a313dd13de7158783038a195c873437b86f64a1c8c98c7088df16f423743fd8b7a0ff2242c66b29e1074632281d083e713dc0f94093890a024a37fc5c319bd1b6600b8cd88daf04b40b7848701b11b3e2d28eba891f0d0462589012746316a038c0510a9601440ee85b300e211a400486cf14221a2419685b3096613a42e7904d09ba16cc25986910fba1b2c3ea87b30f421f4c3ed85391c72375c2d4838d03ae0e8c1a082dd26422d5c5af8b53169e14442478f748d9f01440ee85b300e23604234c689065a002425986910fba1b2c567932915522abc45c8ab3034648dc558846508d2453c1c683b11b362ad2234d0910d221f7438080a102da045c0378fd280e301442a58051142211a400480510d120cb434887db0faa1e842d980710b5220da234c00900a21a2419681dd0b6612cc2748469277e173c826446980120144344832d03ba1a443ea87a1068216cc56787e706c6441413e862901c638e4826838d282e0404234914e8b530aec2ea8dd71fbe075c2ef825301170f64313407180a21a2419680090b6612cc34887d50f42077427481570b520d0419d85cf106e41349df85391c72375c971802b05c207641be808b202213e4385813f20c605940b4909100e23f4a2d4c0510d120cb400485b309661a443ee86cb0fb61b743ea87b30f4207742748acf142220dc29c8e391bae0e340eb83a30b9e41342d48adb01c622f22d4c5a9016622fca7e88c28b53038c2d48b0e8b9f505c3ff45a995de4d8c5844547867222ea1dcc347144d0e8e10785cf0eb10ab645a8a2b14ea3b3451f41dd80a21a240ee85b309860ab466f8950855b01440ee8689065a036400485b3202223241dc86910faa1e84344832d01b240444e78dd705c21a443ed8689065a0364808895122924594156896f0bb6202c3dc437b937222740d189e883bb014400485b30d120cb425981b3212215a41dc88a100120ccc34887d306820d2499089b31372261444b94c90a7207741a6c2c10dfe4b8a199c33312da22f40cd8ade86670d148a88974861b25b44be85eb13010bde5948ab5164a17ac570427595ea2b5c55585eb15ed00f601e87448427505ca1e810081933cf4431888c80a3014400480c906b2220450a8e351fee147451281d70f81032602883270cc623c40fa8ceb0a8e385c536935f133a0eec8ae80c90cb2195c156882d0bb60fbc2d9804f097e0e840e883df07163f74147405180a200241868881065e015c109831d0fc6450c8db851d03ae02846eb91710f4e18c46e3421380a20c344408263001216cc10986810e5e2894336868b0faa1ecc0ab848d05b645c46cd81d7069a0ccc3d9827505ed0d360eb86810e5e0b6c1a183390d9e0cce2ef8a7a865f1ff406887cf144a453c336838d1b3614740fe84f6861b01441ac42138746147202bca510686532a028c0570b52))) (q (q (ReplayFast.packedGroup 6 0xce447040a3828603048af87d30eea038c05b8f3708a61ce4766809904c60024109820d03fa308416c82bf05e20284051420d80120304131820d22be1f4c39c87828427050c05b84530132457c3ea876b00123b1410982bf03fa4df216cc66d01c6457c3e987390fb61b743ea87c9060e14fc2a087030562181a109c0c10012115ca88820d8cda0d6c8af4143a2be02dc04c87d50ed6170c0a181dd90a608120a1c0090086457c3ee8701013219b407187d30eea02dc229849709da170c0a194ef04c61f540ee877b13e507762e1866d01c603048af87d30eea02dc229849709da1f74380804300121a2429e81430986170c8af87d50f661bfc211885529de457c3e987391d9a1f54970899a82871a2426194ed0d82050a05bc0c122be1f4c39c8ecd0132098c02180b717d2115c5f240b78d12002402180c10132038c2e181dd04c6130ca7686c10dfe02dc2e892cf0c9e0b641a2834312b502de36080e322be1f7438087d30eea19b400480b7092e13b40a1891900123b1415f887314cd050e0718e37034e040ca2e9058816f457c3e987390faa1ecc00486350c72116c6e78b55069602dc4368a66816f457c3e987390c7219b422f8ecd05b600240ab8be322e2366c3d2866d01c6457c3e987390c720c1c106845d08be45c46cd802b014613e40a180b683bb084c826409981821a2419683ff08a611a40ee80990a96457c3ea866d0682231429c947b117502668af87db0d4600242a385510b7a026482687a70cda14f42f08ec505f215f22a8c0090a8e457c3ed86dd068a172430284370aa117264638cad127115468af87db0dba1f543d9853d001e389c97183e11152231444890ab25c222fa2a3c94511960b0476241dd88d21a2419680c100860024071854703ba16cc82684c309ca04522a3d15f06821f4c39c8ecd15a2115c56644698d120cb406080430012170ca76911b08d20d042a34469a2be1f7438080e328b90ffe344832d0182010c00483ff03ba16cc26184e5022a4134071855087ff030402183ff08d115461a088c088d3212c43f845785621c1a1ffc6890086130c37f92b28697174c16c8422840b174428540c1a642002434587d50ed6010c0608b5111a62d4c10280511cc22aa2102c0c12642002434587db0dba2d6c1a5820516bd0d2e00480c116a6010c5a8845316b63b1415f88d326421a2c3ea876b1c2226142e1834b06b62d641bfc1fd0ba20db69a5855086b71f4c3bd87d486970304554832f86762cda060d32100121a2c3ea87b30ed6010c060805103ba0cbc62188f715b602bc2a583470066120471e8a4b0a724b841c681d7074630d2197c043018207742d980510a960cbc47a88bd0ece23f2197c68900120cb426184e501c6413408ac103020a505ca0a40c1a642002434587db0dba03041a5811501824c84004868b0faa1dac021832f03fa0d6c1a68c4886d7547c8c5435ba6421a2c3ed86dd0faa1dac10281fd189a0d361fe937c865f002434587d5065e312463e84530a7251ec5e0432f80121a2c3ed86dd0a7a0814004868b0faa3134229947b17890456060932100121a2c3ed86dd00861a24196832f0132413408a834b98b2081462e411581c6045204cc101020604147ab8015002e0264033806904d6509c2f985c8865f1a2c3ed86a30faa1ecc2de83dd065e310c62c88f715b6317462b92e10a7a1784713925b06fe15ea197c68b0fb61a8c3e98115065e0d2c8b885391b36075c015834d0bc21c1c2be82a929310d2e6238f6115c10cbe1ff8c4c840b1c1c0408604822b23d445e890308a60b0499888fe81834c84004868b0faa010c2e180c10dfe113408a820503fa174428591a7071a193c16c836d0ed6462c43742d98cc61f2a102c5c301821bfc22681150d824c84004868b0faa1ecc0218205065e14f416c8c4318ae4b846cd8c35071a45142e9874b08460d9415c822b0b1a10c41b542d980864c8408a82d9065f002434587d50f66312463e92e11b360e3438f42d9a642002434587d5008614f416c8c4708a651ec5df42d98012009a102c6c10f663c1c109904d05b2038c6218c5918ae4b8429e820518690b6636087b311ea23fc47e92e10a7a23cc102c5d30b1a108a08ac6c100861a241968009040a04543e74205917a067e1a388ac822b038c82681031eae505c033806920221dcc4ab819e8183010c40f409f903a097410240718b724cea021c0c10086045404f89930086027c5cf8071174a045491993af1021027e08a8043013e0b6404f811500e2002422b4265868a0ce44c141db868a0d0c4a9409f83b6002404f832e83b7076c08a804304b70d041a2896883b7045402184dd1422010c03886d100121a2c3ea87b30f42375c29c8e3903ae0e341d181db06822ada0edc00900e21b4434587d50f4238e429c8341008601c436880090d161f6c36e87d50f6611a455585c32a3e2aea08ac04300e21b44004868b0faa1e844698b5b16ba2d4c5ac86331c7204540ed84b316ad076e1c68811130a00248c784f316c5045634587d50f422d646eb81d71c721f6c36e87b30d122aa40ed9207071a2d6c1d18b4f2a3e2d7c076c5d50576170c0764043808604541d881f30d7228420cfcacf117a284c55f80e304ae413413290ea822b010c0388009096604540cf825b065e04540cf800900e2010c2598a1104b7) (ReplayFast.packedGroup 6 0xe8c61f900b1875009e05b866d00121a24196868b0faa1e8471c802703ba11d406c85b32022355423b88bd1b0e25b20eec00903b9009e004866d0d161f543d08dd703ae02dc34481dd01da19b434587db233203fc4b785db0696009a0eec66d0d161f543d08dd703ae38e41c687b3233214e41d18ad706762ed205bc04300ae010c4ce8009016e0144021826310720024028915f0cda084c3ea87b305de003c25681dc8427084c3ed41dd867219b46cd853922be1f7436587db0dba1f543d987a103ba0b1c5f4951f17950b1e6748c9d26c6336a131c1f50cda311c62485390d161f543ed87a10f661b7471c838d074630cc109951f1899084e0fa82bb29a617542e18fdf04fe177c045824c818303042f58e8d037d0306505841713f902de5088009001e010c05b883b0cda1a2c3ee86cb0faa1ecc3d08e39068223048b285390cda0bbc2568aed15f2068ca5f851b108a10dc6c282bb25a902de336868b0faa1ecc3d08689065a311c56c85391c72375c1a4838d03ae26c41d18c33095a19b434587d50f4238e456c82c10a721f241be8dd703ae00ac0ec87dd0d961f6c2468c45016e15a42d991110b520f1c626875b0ebe15147ba84d50ace118427d40b78d12312480580ed1899028e1a082f6808712a400740278e4e2b9a007c027001e2d1a013c00f016e4d8405b80a3004e002413186d1001e1a2c3ea876b0086084c53440b78146009c00780b718b60b2406040b78086003c051826300121b4434587d30e72009c05b87d50ed6214c35c42ad9dba33ca060c34513c1009e021800f0146098c00486d10d161f4c39c8027016e030400486d10d161f4c39c834305590306004868b01821f5205bc915069a312a013c043001e028c13180090da21a2c163802706722fd2013c043001e028c13180090da21a2c163835b0faa114c0138943127614dca3d88ea804f010c00780a304c607d400486d10d160b1c1ad80b70fa61ce48b187d50ed63b3470880e30d12130c01389fb14063b74503402780120d942ed8059041e299401383d107a63edc0378f7686cb002460b92e117ad0d6e00486d10d161f4c39c8915069b33447668be6858f1f543688c4b0183321c62d8c7f0a6e114ca3d8bc28147002400786910faa2b3c021848e804f0404081801500ce09aa007c0c1004e0b1c0ed82c7069a003c06080090146098c368868b0fb6009c1ad85db06120d1422089950696263a1adc6d10d161f6c36e87d50f661dac1a28441131626544c3853d06d50b1e01382c714490c262de8308858f028c1a6800f0182002413186d10d161f543d9802703ea0b24163820f05de09545d0932b17390b1e36882db058e1a2c3e987d506720d6a163c6d10d161f6c36e86a30faa0b1c5c1435b8ef62d0a1a6c043004e02dc512430983fa18ea007c0c10146098c0138043001e0d144c4400f96ea14f400486d10d161f6c36e87d50f660c245bc800f14520b2415b8b7316ca547c6cd4309a71202de34486ff0985028e01380c101460d0455740a3804e030405180b7061222e48f18892861353bc1a08968816f030401383090d120cb401380c1016e026417cc341264d02de05184530cd600240608027016e284434887d50f661dac2ed805924ee0bbc55a8b95015e476497d42efa2e214e46cd80f783ae0e341d140b78d221f549ca92e106822aaa051c0c1004e010c1a08aac813316f41e74045852a0882013c0990182457c3ed86dd0faa1ecc3d080430012028c1318045016e009c07b82ef22be1f543b586b907fa0e349b687d881ef098c16d915f0fb61b7435187d50cda002417c834d01ee0d144f1800f12b90d362ed834513c6277c4ee834b8bc206fa17cc009058e2212013c009008603048af87d50f421ecc3ed86dd0132028c1318045016e009c16482d986860ce451a42c983fa16f40a1c5d90285009e16d915f0fb61b7400482c9004e345c68a82b70f81009e8af87d50f6619b400491710a72366c0eb838d0746009a164d15f0fb61b7435187d50cda00241638d170bd6346a163c7b322e214e46cd92e107323294650800f0f1a178471381b90af647ac106c1df0bd21d8205bccd3199e14f4007878d0e0e298c12a82a903ea0514a4f8c9b0bb2547c71c8ccc808b028c04c80c10086216402280b7013e0d6205bc0a30086030404c8859008a457c3ea80090d1202dc44285c30f6614e426186ff084502de1a289dd25c22712022c5c30182457c3e987390faa1dac02180b7013e08141c68044816f010c06080991112170c8af87d50f6619b400486891b360e3405b85d3089213ac20e83e1276e177c1b284c2816f00248af87d525c20ce45e640a38132065c06040998182457c3ed86dd0faa1ecc3d080430012026413180a3016e0774229915f0faa1dac106821383fa0d32106d15f0faa19b410689390a7251ec474420d85b6457c3ea866d001214f4762947b05920b1c473915f0fb61b74336800922e2366c1c88399041a23b400788aa841b09b439a81de83bb244c48b853d001e1e3438388af04aa0aa40fa8145293e24242ec951f1c72244205bd15f0faa1dac00485c3016e08340ee915f0faa1f4c336877b111d08362e1915f0fa61f543368009041a1dec51b8938841b114c2e180091d8a0afc1bf800908a619b48af87d50a7a51ec3e9877b11cd050e1fe836c816f)) (q (ReplayFast.packedGroup 6 0x213456d40b78bb219b434587d50ed6462c229838d1c1e09cc2298ae3016e3b12139c5d91c1e0b0419d8ec51781009e1318027001219b434587d5188a315463884530a7251ec5de40278cda098c01380090d161f4c3ea82731422147402b877b17720cf452542738d161f543d982ef00b2176c6238c5708a649da138cad916d22b6a013c00904c6003c013827118ae53e42798c8484e319b434587d50f420c82013c009106e19b434587d50ed61e846eb802705c20cec5db868b0faa1dac8cc8b691869098e25c800e84b723741a283411121084e1a08af8841b535c56c40b7858202da0f9c42f0005077622492628333066438541bf939e3fb20a1cd5512ae23d204fc0cf017e19f2021caf923322bc2013cadb15ae4a4456c400f804e003c5ae8993004e003c04f8b5d008601445d2814305924e2a0a1c669175a002434887db0dba1f543d08b9f05660c7c0eb838d10222ddc8cc8b6d271603b6401869a813f009c0078b5d0d12050c9c581f911e2027c0764143804e003c5ae8b9f2716009c0078b5d13260aec013800f0012010c02881f5174a1a6c3348b6d2332390c2708b768087009c55c800f804e003c02181da801f002401381dd028601440fa800f0bb206fc0218441068a26543c692ad0e0d06fe5ad8b5f248617843c687db04aa1b7470e828a801f009c0ee814300a2010c007800905b609b424681f316b22d6c5af85390cd2490c2f08d9b0faa1f6c0df87b30dba176ca8f8b4e83b7076c3c941f38d221f543ed87a10d460d14220898f132a19a429e831f041a0aca0eec14300a2009c0218009013e077434883450426263a0eec051013e00245ad8b59042639020a1c0270086022e12d92071551010e0138a2503ba010c013808b00a200240fa82c902860ce45a18b3b168a2d240d782b71671050e5af8b5b0cd21e340a18255041d07760138a25004e022c0288009013e4cbc131892682872d445ac9199169d022e013808b01330be41dc8aa881170024013808b0d221f54344832d008602643d987a100124e5429c8e391bae0e340eb83a306822ab46978aaa8117003c01380091552234c04584ad00122d7c34887dd0d961f543d9876b16ae12a45a880af0902332c171847b04e20e340eb863507462d3a045c68901162d64344832d0d221f543ed87a10bd9009e013827510ba09d4013887b03ba0b240ee81f500a207cc13a802702860024336868b0fa6458c3ea8273058e4664156869b06720aa461383e9086e204a163cd671abe3b746b542ad997a32d476e8cc084e733bc1568ce683e709d401381dd00a207cc19c827283bb077413ac02709ce009c4408143004e323c3368275058e0b2463f42c780a2321c0fa80090d161f543d0831f071a20446259199187a1a6c30c8e8284eb009c344832d159e09d404c8c7e84eb009c48080090cda1a2c3ea8737001e010c62580af24b646649328c69187a075c28285030f621a6a138c1a1297d050e01388810286009c372414382860aec004866d004e1a24045827100a207d434d833904e62f9c60b919917ad09ce408838d182e390c60f42718286077601392328287009c3728027028601449144143804e1a240458c7f05760024336868b0faa1e846438537028607d434d8c3d25c215542708c4a82871a24a5980ec804f009c0a18358804f09c401381dd0cda050c2ec85bd28f2142c32b838d0fb202848fe899c84e3009c0ee81fd09ee0ef41d48489094102c60588273122d050e013814303ba0b2402882748287050c01381dd00a20b2444387d10f1a1c1c38782711bb628ba0eeca110d120cb404c80268287009c2e885b9143e1a240138a11011716e40fc88f1028603b2013c0270116147205bc2c5157d022e013808b001e12340048a1105b6014429c866d0fa2221c34591711b3609ec3ed86a30419022e045802706b1022e013808b00a202dc4188343151a105c54840b7816e009c04580510cda002434591990faa1e843d98e39071a077413ac33906861f4420b8a4483bb201c2e98449298a0f849db87790e1e179ca3940c1a332028e4038339068628c2045ca11004f0304013808b06725432045c08b014601440608027001e12b40ee833918320adc60a41dd8116028c02880c1004e00240ee8cb1056209d20eed15f0fba1b2c0ee837306723064a5f8c0a84eb32bc3838cb083bb19b419c8c1907d21c1c21c8d488117028c0fa80510182009ca69827f04aa0aec8af87d322c61f543d985c3049a07742ef808a83bb494c2e6853d1ac9028e06080270012028c344832d05761bfc2e190f906822c6c04091ec8183009c8af87db0d46003c13680b70cda12340048539233245c46cd834506820774028827504260b1c2ed80c0858f272410689ca84eb07741a0866d1b3645c48cc853922be1f543d9826d091a0bbc1318275197617ac65b4275a2be1f6c351866d082e3314106c02b0bc21e342bd81b9041a1d0a0eec34122be1f541a287a10fb61a2419681dd0bda0c320eec689065a0d04336919922be1f543d987a10fb60bbc2f68274804f009c41b805118fa0024336868b0fa6458c64285e70c5236aa013c0b70cda0024013805103ba098c23a866d0d161f6c42b85db22ba15149e081be83bb009c02880b7001207d433681dd04c7084c34541dd8a7219b434591990faa1e843d98e39071a) (q (ReplayFast.packedGroup 6 0x2f6c19f89cc86db283419f8c3086d7195c326928c86cb360c6638cf9272e35c2063c0c71ab1053e2f0814e818f33746558d4d018e35421adcbb316f62e443dd8b98869b4ccc245434b8efa187434081bb19f5022e6618d6d1af2022c67a4321874210fc1ef430d861a0c842c98cfd12fd0c861ba8d3d09de348a186c30d0b26219a186c3751aa50be6340858929e6129a17bccc91aba351c2778d2885df0cf454b42e38c9a196425342d9a78e0a22163c00d0cae193432c8f59094e17c428684df07e64ce215bc9c32085046608c943d01f90ab634e929684eb1a049ce875d0e8109262bf824884e7192c1c5427184e215c42b9911284e3430c2b790cc84cb440c82582fb2191035e00b800d01ad098e3a282ae829323bc19e88b681ff03fc0a4425d8cae0e2a12bc8a5067e23ba119c25714d5080e504833f1859058e2f0920e8293343c6ad84f50dd503fe9bf88e50dd503de84881631fa503b688990cd0ae6448a065cd411b0500f601e82ae818f164c045c53723cd010e33d83292621009e04580272876003e07f8027144a010c0458027018e2db400782750195010e013808b172e003c07b8b8709562ddc0638b6d00862eb45cf8a250012176c348927b0faa1f6c31a86dd01d903de013808b172e0024335868b018e2db4007938d0bb6016425c94ff16ed031e013808b00862eb45cb8b5d001e00240638b8709562ddc0d78233173d031e21c80090cd609c2021c08b004e010c5b6800f13ea022c013804316da11242e98b97001e031c2558b7700122e7c06580c5176237b43ea87a1271a016474180650f460e340eb85588087009c0458009001e031c2558b77035e2e7c02180cb804e022c55c40c78116009c5c380270116003c06384b916ed031e33580270116002434587d50ed6462c1c680c708923a0c9c640c7804e022c5ae9233004e022c0048b6d035e2e7c021800e81770174756408b801e12fc04580bb004e003c0638a25040603140ed40c7811602ec013800f0012289406580c716ae0d14675898c818f031c0ed85db24f618c407b8926818f2d441a28ceb1311022e04582730175022e05d802700121a443ea87b30f42137450885391c72375c1c681d70746022a021c043144902ee01381db018e097405d40c7804e2d040048027142202ec13186910fba1b2c3ed86dd0d122d3c063814916bd076e13288b281770ab40138009056e02ec0ed42b7856e0d144c3898f035e262215bcb4f16b206bc5a840bb819602ea156c027144a003c67580bb8176009c131c34106722a9a05dc027001e00245a78b59035e12e45a84027804e220401380bb0dc908ce1a08a15159d02ee0078ceb0176009c91941dd846611fa05dc00f096202ea076c7a10fd203b42ab40bb804e316c05d80ff18e902ee01380bb191e19b4004868b0fb61f7436e86cb018e30f42ed805929fe098c62540c7a97e10e403e860c8177003c25f8027001e031c2558c4b0baa19b40048c750d161f543d080bb187a01640ee87a318fe18d422a8c690a0a140c1f8869b03ae155a05dc66d004e1a24004800f018e12ac625919918fe02ec0a440c7804e003c62d84bf0baa009c336800f001231d434582ad187a016406394ff1895031e33680090d161f7436580c71806324c0ca91e4855b009c0048c75192613cc21d92f084eb0314101420d809e1e1a101c2030bb60bc41068657074d083610182f10f12195c78d40f78d1a1f543d987a1019103b61c680ec819314e46cd80f71bad02de05b8339108d010e062820c804f009c258800e804f003c0218263004e11bc00483bb0cda1a343e987d5133a1dec06440278086003c50a800f004e010c1318ceb0cda002434687d30faa015c28e877b05b1082626b8778829316dc0a44043801e12fc104804304e7537450842099422010c13982630cda009c004868d0faa1dac35c838d068209d48c58b0915de0824587427595f22bb41048b0084e7010c2db868902922842104c43904e1010e07f8263004e00240078107008609cc8bc866d0a72366c8b8802b0cda1a343ea876b0fa60d148b2820912e5010e41b82630cda009c004868d0faa003c083815706821f9c8b881d71b3600ac1c687b30a721f4c8b1876b14220e8c0219303160a0826229839116d2082428842738682009a138d1ed07d1009e01380ff897e003a065c00f01960c9c70b40e5809e170c0724027804e03fc237800e804f03fc013800f0012032425c83bb0cda1a343ea87d30ef6267207fc0270cda003c00482750d1a1f6c36e8271055a09cc91e80ff15be2b9c571843d0c0903fe160916501fe0d2415b8ec484e719b434687dd0d961f543b5896f12a245942ec827312da2b7c56d8ae716d20584a5f42738b7a09ca156c00f004e09d413883b10d722542138c66d00121a343ee86cb0faa12e413882ad12da2b7c5738161087a146a13ac027001e002416385b7097219b434587d50ba209cc56d8ad90dbe0e345d1895084e719b4160827504e6206a163c0270cda0024131868b0faa09c486c82ad855a4ada138c76b108214e413882c106921f248b282b788a626ca156c7a105c2375a13ac349136109ce3b584532316182c3e440ed83ae03b2013c00f097e009a05bca6f1499009e0138263016e097650a800e841b080c12e87d90cae0b4420a81c4816f0024508820d016e) (ReplayFast.packedGroup 6 0x35e329950702ba08fc15540c18042035c9a980c12366193453682ab05d6075c05080d104dd030606b84c101ae4d4c1b180c10006008452e85c503861e541df815b07060e1407f81f506c20f4c0d2436183ea198c33d858b08360a8c17385f5286e53cc9e992192796546a07fc0d70b8a12bc9a9802114ba03041b181c302b604043ca83bf07060e342ef82af01420f4c1e6824f04a60a8c15485f529e64f4c9e580ff209e247489b807b1f5903fe13e87cd049221a424080ff0ede1da43b586dd22c61e5c304836106a214541b843618ce20d821b8c24906a2146c28c84ef16fe03fa1b0cbff167e217c35a4351982631ec1a88b9a8387171410d82ab05d607ec05e83610386192ca8282a3044e004c1ef43618eba17ba08cd3d3281237049e540d78042046453c865719d603040078a150cb20afc25c84b105b2022c06b848508a6070c1c68df10a7222021abc5731ac50c2e2a488268437196432b81c38716168a0a8c2990579046606080210b46006400b811914da07d432c864d0cae4fac1c584c307a60f44022882b2882044208cc0c1004205442e18a5d098611b408c83d30716081432b8149855609fc175411980422974261846d06c6030400181510b86070c00c804503fa086c1c2800f278a046413f82eb0c9a05242538c61209d0966050826e8233198c25282e70231086e7c884450ea235fc2fc41c382a2003400b83630182000c01086630a9216b400793c514ba130c2368f590e9a16bc1c683d30292022c16c81c305ce270c82181198232486454e41c38bbe198c157825301424e7c24084df0ede22040518a850d8a0d820a8c1510bdd06963fc82bd0385054600b802114ba16cc261939d08da1a040dd40c1818213040a840c18042054453c8ceb142a168c1c085ab001a10c402782590182170c7c8805f0ea2276412881a5050503061c0843106c617dc10d83df0b220304443851d00ae02dc1fe80a2818318a49e287cd265e030212ccceb06d6087402f856c82a3054401085a300320984a69825914d9054601085a3070216ac0a882ab051f0bac0fe827f8142075c137c51d00ae22049cb80a2849309245fd41518c9a00842d183810b5600340a885f104fe09bc1ec83d700be148c3a8825305ce05d213fc4310986143c8d9943684df05442f880210b460e0412c8f9128da10bc26f8505263d09662188e4b0bde19342d9932482a3193401085a3070216ac2188e4b02a2130c8d985c50bde19349924249a34a0d5c66b8bb883bf0d8c1378a2d03a344e403a8fd882a31934010843106e20fea01ec673061600f2072ccf719da33ca01ec6b70d6a4c049ec84f124a62e62010c03d0982008205dc24904a5008601084bf0079012e6118339191500861ac803d01ca00f412c835900420fbc53682d10cae194c32c81f504da0d8c08382db0d8614c402783a1004e02ec9e2837509c642e48968fb10056012a05dc5db04c20a3c208838a804300f41ac81f514da0b44136836304b2041c16d802701764f14027815109c617bc85c8fb10042012e02586e70ac6077c6dc81b921aa09fc8784151807a0d8c1ac81f5004e29b4168825901764f1402784b10b6620ac12781d100ba0a3c3578375286e53cc141815105ee28141f8882d07ca44d21b6c7c717c50b660138a8e84d7249467a4263a5ee32e433b8b6e84b307ec6da42578a920962022c253008a093a06bcbf9067a29da045cd9514d500f640b808b04ae12f41ac81f5007a385c131803525f6013406b8a6d0cb20d8c01393c5095a505c82784070a5a148429386d309160fdc1b94207a1e602048804097812e0402101c2071ae9076e4a588ef129a22dc603894e81ef164c4a6408b96e2095c15782ab0fee00f41318657006a01341ac8fbf0116094c12782b5044209ac9ab82530552130ca3e83df0bbe10dc07b93c506da080c3df867303b503de1b180f707720b640d99169102903de0d986d50c5203dc16cc59922b9022e2e2825704c601340d9808b102e0d8c82780c7804e4f12045c8170cc60aac3268659055e095c1318035007a0d64329871500ce0b6415480df0b8a0f5c7df86c30cae4d5c2d9859106c60afc05083bd078e3b1c1e780c7011626741dd882d07fb0e4c21c9126878f095c15780a10556195c01e935704c60d6401a8fbf0b2216cc2e286630c9a1964329871500ce0b6415483bd00d217dc9c980df07ae0d8c15f81b3078e107c1f083cf06da0d6c33989f9133a0fc422a8dd10f761da45b38d5087e3268463643cf8db6076a1dcc36303660ee21e3c02709c6031c89e909b0a2a44ea1dec6c30daa18a49e2880d0f9a4cbc9c091990faa1f6c3b586dd297a0ef4763882c877b0ef491a833f0bca30221dec34518d50ee61bd908684af2dc415582af096612dc2548487282e0d6412b85c304970aeca6989d30495095e0d983630ca61b0c2988027278a095c1de904f220a1d941dc89d3045a0a221dcc02706d617bc1dc43bd929a24d4491894f29361214942425787ba413c12b43b984e20ee46be8d5109e634821dccd7d1aa22ea44ff943919150ea601389668233060408c43a7a78a138c8834399920a0ce4477426b94da0b440fa882b008609aca5b4149804e05221c8d105061a440a1bfc06705790df60ce88fe86eb16cca584207840e165c2cc8d64861b0c3407f4373880a))))) (q (q (q (ReplayFast.packedGroup 6 0x1da48b186bb12564ffa060c44d02ba3e443828b2a807b00840008019001e12f49e285c3014607f40fa85870006025c1b1803d05d63d2c11382b7073100f600c80010042139405181fb03d600f406081650a420416239848a8183113499b84e5018247fa01ec0210cc6000400c8363014607d422680bd007a4cdc272800f097a4f142e18105046e05749cf92ba820b1b8c313403d89ca00f48ff81f30f95028e010800109ca198c00c85870d820abc15586590ca61934168812b0f963f1c6f291b30006170c0518045027204140a481650a42122a0a4c44d09ca47fc71683d3099e02da082c00f06c64f1408282d88273168c0104105a82e0f4c05b837707f601ac2188221041a0742051c44d0cc6194c09580bd09ca4cdc05191ff007a030627e84ff00d9028e2269337034e102c1ba403d89ca47fc1808e2c80330064000802106c6003c2f784bd074d006601085a3007a29b401082ab0b66028c0018001003229e43c78097001e4f14a0883630cc603041ec820681ff0cf41a18bc6818b252c477893f129e203c45b40c189ca0574128821d0026076c82781a70a5e0c849d640138b02004c30a40a38446010e0a88588807b0004001802109ca00f406281a902ee04140278138807b00842d1803d1c2e00342d982d30cb2000401084e529623d2c151943729e648ac9e580b702aa0e8499c403d8b6652c47a582a3245602dc010800100320b4c001810107a6003c9e283630732413c0b68a3880331afc0214003895a000601085a30002056c00181f50495000e000815b007a00840018a5d0292006201ec3a504090066010800302b6006413481a5007a003c05183a1243203041b190f11fb609e452b40a38042000c000815b001e29745478363034a0064134803d06ee028c22489910c4e08dc11681d103be5144177811881470d8c54780c1225a43c405180fe807b297467d83750079069601080030002003c52e93c526a605268d191b30c9a05220adc5c30001030606087d082334fb461840c19102179c6cb408ba7a63702000c0030002008400c80d7011603041b18017220d03fe678823317d50396072921321c903060108001001e4f149a9801901ae022c06040d783ea2062060c629101a28b4443827b1101022e0008003004215242d983a102b6035c04540a38726028a00bc887110217843e84001803203fc0d281c303ce005c00c81a5082a03fc010800303860304257838314ba000426083d3008a075c08c825905d5046632682e7053a53ac9a281192432537a060c017003210540078363278a138c89f80c103cf07d40f0c3d30089030655080c1151d070e00b8019034a10540108a5d00060dd45368148834b008400080b7055629b452e828e82b71524139858481ff0084007800306c617142d983a6816f196412e40018042003c1bb80170032000c1b182db07120e041c385ab016e4d4c06b85c5095e070c027810107b203fc1368a6d03ea385c15f864d01420a7435386a902b606949168169069a019c11081d1041a441c101821503c200040f342158e261c748ed861f0f0a16842fe912e841b077c1018553224a20bc86741dfa25a154c85c41d1a27e44cc85b882f21a50696217839081ff0e040018389016e035c2e281c328da4d4c2ee801904d2005c25780210b5600341b1866307b203fc34e84df07ea06943498e5303a2089c11b82e7054e05f43fa933883a30d8c05b9353003209a401083810b56000c1c480d70b8a12bc33180170386013c1ec80ff0d3a17740d286931ca60afc0e8946d0a3a077c89691251faa449c89590ed216217f42b782771529077ea36801904d2005c0808363041a077c2a990ac841b0ddc11691050aa642e4101d0a5216650fc10a41d18c521f3440682490a6e114c33a855f0d8e4a4405141c387be10a422741a58d3a39fa05bc021070216ac1c483e1001e006400183630cc64f149ab81a50116138c05b912d227e07d46b18203217247542a98d6881170e042d58389011506960108003001e4f141b185b309c60f741eb8fb100f644ea05bc00f278a138c16186c306c609a455085dd21e21ac455284df016e22043648a8482b718a43e6880d049214dc22986751bd22da207fc50706c651b407f80a102b607441869131226e44a489e8fd70ade17f42048cb682b718a43e6880d0a6e056c2c9888682b7479c05140ffa9d6038206bc5b12449032e64a8339185903062c987d081170dd4a3e803d94f2130a001c3630042030401e80030116174c2c6861701965312045c0210b460084060803d011617bc2d8867b00861a9c1d085ef09d610742d1842d0a924c92045c03d0bde022c01080c101970e842d1408b8042022c10d8a78811700842d585a30a923d64261403d8182008406b803d260e191c8d9403d8042168c06080d7041a008406085a3001e0e042d583f30032098406b94d3070e003400b843107c213ac1b183090892170c7c882d9098600f405082af05d61ffc11382c704ea4fd201ec5df150a005c1b1835b007a17e403382a302be03f413280cb0a72172c02b876d0f6900f61ad939d0416089c15582bf011600f426580df09da0b8a01ed3c506c600f455290e881af00842d1800f07e6005c21885f50bde50dc15180ff01ae16c433d825681af0d8c9e286c301ae163207fc15509d6104c6e5941d01c1) (ReplayFast.packedGroup 6 0x2dc05140fb80d61b8204fc655013e453a07ccf3501f23c448c583371a0e280468040f981ca181c42240e18bca281a06ec9d328ee07c490290a681af197c268864f0d6103360c78e98818b000450840c18b7a074a05ec4e9038a027c77940b78ba2197c3e5864f234d028e00090e080c7062c03640518d6205f40d486c28033196c0ea836e801f195c3f0400380062e2c33a8ba8800719dc33c8d208003003c0018001059e198c340831d043e0c4c96580fb039e327c07c813a802f13ac21240038002000c194867b001e0b3c10f92cb236e023408e940c8003000c257800306524d4c0008051001e2a2c16792c30cfe38d4a5d94cf019a02f40f58063281a08a42d192c10bde1a9c05180170a0e448c186912080070064001800e814713ac23983f30ee24f2c9ee8169283e378a010c4ef1a990006010800100a2450ca5d8a8b0fc61ff413f40039516000a031c67f0d7e0a74114940c80af089c18840518042247c0004021863a003a00cc0191516009a00cc0190fc6009a00cc051004e0064342805700c60b3c010866306b252ec05e82ab0276174c2e18449074253149b5869f1cad0066013802110fa015c03185d30b86112405186c10032112c922858d08621cfa051c0a3103d018e013802110fa009c03181d704b252ea051c62f004d025e8bd94250915018e8a1802680af014401382cf00420aac0eb803124361e84443851d05661f42023cba10b2e2e72010c31d004d00662e18062801f000419480270006006400780470dfe00041948020808f003c0008329004e4f14051800329a609544e9804706722d2c60d8c310ce61fbc2ef81190b5a1622023c00f00020ca4013800329a6274c12a81f501460c9c1cc93c519062d8464c8bc718f219cc162833f0fde0c144e085df0bce317c0a58c8b0b1e16b434082f1017a109a021c3512986534201cd2e50bce514c3f5400f801e00041948021003307f42de863b0bb20b2435c81f1076a0174916400f80020ca401380cb001e009c000832909c60d8c9e285ef0072010c00c8593227e090c15890fa8033009c00c4043804e0ce460d40398652322c6418593227e090c12390fb00f23ec2010c0270005006619c8c2280271164610400f80020ca401380ff00020ca400985b30032003c0fa847d0086011c02b8027278a4ea40108659057e193432b836b29624c9410585df286e0a0c22184330d6e11e49e587eb0fda0e343b587b30de2028c9db8303194e462c5bd40218026000419493a90b66006400781f508fa010c023805709ca009c9e2836305e2028406687490042028c29c803910420374239917d012e0f841fa87b1051205a4082806d09da087415385df1c6500869d48027278a032c02b80a31402178c3f5876b0f664edc6538b690041028e64883391851025e9e583eb09fa05a43d88e1880af009c60d83391905011e0fa85b301ae083c22390ab0432438c2c4404380020ca400c800f03ea0c9c23e8013098500e612a89d327321fba00cc0010652009c05b4013801e07d42d986810e5e006417880430025006634085b300020c9c32c82d306d606eca584013801e07d425685b30002004c11589d32546051490f401380020ca436186810e5e07d4193858b0b121954a1b82610e2a129c17c815f056a3b1c404400f804e000419483270cc60b64009823b06c64f14089815d018a006400780390966204427486c307564eb201cc329064e08ec9d4815d03ae009c2d986630986044401c85df0d6e1fac3f687a10de20f7c1c6855b1b2218dc5d78dcf1a4900e61129156803303140008329004e4f14009823b06c6057411281fb05d216cc19384a9273a1624a1b84ad0d8606c400c83df085a113c2c684191e2d00661df80470b19004e0008329004e16cc1938363278a031400c8219045608c410e805700260bc401c80c1098500e617882d30cb2057433184e5022252c41ef9437050653cc9e580e10072486419085088027009c9e2836302ba198c17280d101ba130c00984e502220f7c1d085dd0d6214bc04b80a30196180c2fe90fa8223149422385dc80af16cc00083270d02010c178865905a60444a58404380020c9c06680bd0696037200cc0010652044c0628027278a0b642d9832706d60bc402180a1019a02f43a4824d00ae01241e9800f275216242ef91750d6e075400c80dd07c20c2a089c02701ff30c419c8c9880331fac3f687b30dde4edc00c8112818b000419483a8801f003c06293a9129d030652c8810816f02dc19c833f138102de4d58345178d028e7d58077212d025e7d780772131015e2d9861c807b34140bb4021989e0ce45f54019975e038c692400f929625342f1894e800703fc52b4001804200043318019001e1b041b180a300063f1c32391b3278a057411b91448007028c0fe81f50002008400c85870006025c1b1800f097a29742e193c5007a030417585a307320adc1138363278a0adc1e980b707c204ac87e8d63151e015c23b83930a6e32fc5ed8a6116de098c37d412ba0263ffc80a83572035030600c85c3014607ec0fa803d0006000425e868703fa008452e8663001e4f1422681eb03ae0d8c05082e70182089c11b87110c4e1a842ef85a306ca4ea40958e5308e21fcc9e5853509da1aec3f587a105b2155c2ad90ff1ac504ae1b293a9278a015c9748a8508f6)) (q (ReplayFast.packedGroup 6 0x614a0f403f8e8600b63af918701d100a63eb8506800b001483b8229023600160128ffd035643040148e9b1d3a00fc7e0800508521034296844f21860f641eb90cb00be433401692d880bf103421486170c1e3b9c95383f8805b3e4c09f948c800b431c0f181ab21820f7486190cb06f2001411381b9078a09c401686f3049604fc12c8577206a3bfc864402d86f21d4c1034005807e3f0401690c3035643041bc83dd004a3ff42008f1320c2021c002405d805a00947fe90c1005204fc3a1822708020174789805f02ae418435c808712420e4c05a41b9804a3ff40428087206a418409380950432430a03ac075218d06ae1e983cd0199054603d90c6825b1af42d68e06804b0094259812d097e0872096c03f1f8205b483b8229007e3f040b6811ba0ee0f6403b8f92807f01d403790c707b23e4a012c025007e00bc7c9811b00de3f0208dc03f011a0474012800126cd00fe81a811b218200fc09f83d91f26430c011803f21860f647c9848d09264324215807727a241da08dc3cd007d00be046802f0236086a01fc03f025a08a483b403fa18e070401f90c6819b078c863403f836605b40dc402582a2431c24490c109520814200807b1f26121c1ee90cb218612e4113871704e204fc25b803f01ee00942188743019a06aa113c3790eb61594103cf1f214608dc12540f781ee275c49f403f8bae00fc35c921681ef165407b420582a2431c10281e3027e12dc25c890d07ba00248654205891243042048fc12a12070603f907682a307042418487097212a40d581510f39033609f80cd206a124c86493e5217e0c4413e41c1827e0f5c86584b7095212e41f08009126a252c4a78923096e10dc279820525da177c8a5804a835704fc283891d219105463d4941e82830024025413f827e3f040a0806f1f2504fe09f90c7046641dc0a8816d1ffa05047c9810b294240d20a8c13f218e08cc83b8107079605047c9813f218e08cc83b81071d3a060481a810b1ffa14a403c90bc828308fc09fc13f046641dc0838141035604fc1199077020e060c0c08311097a12cc000820701b23ff20a0c13f046641dc08381b2827f078c0dc823320ee05b47fe816720c2021c0b8815721863a6c74e802d02a240d409f85130a4214bc86486b109261c3426490c50102104c61790bc827f041c86181b9046641dc0b68ffd02a240d41e990c106f200b40b3906107ba021c0028029219605c40ab81b1279e060c86490bf09261d0c3ad875f23c2159426a9187027e05043a38f1f073a14ec16591ef098e070417e856082a308cc83b81810372041c0b890c31d363a74a8583d307ba12b429790c12196040c35883790062089c1258287273e054212cc2990862056212bc08d03f9078e03d8f92837301d47e04005a196100402f826d049608dc6d88005214642ec1c983950372078a002c2371b62428c85d802b0aa606e4002424b810242f211fc3d9218d08ce03b8f9307b208a603f90c6844f430c86682710f0a17f42cf421d8002036210dc00101b508662468742842b382c70486b0808301340204199833224ca106c19d06f907be09a81b281a313a406881ee840f009c466420589e60c64968420391b2235421c88da83fb12246884071907a0f34038415582aa2c9a0fdc661098507d657188c703462c720f9c00102bd07c63448031065907ae26285068037006c24c93b8838b19ec0e241e983462d320f3c009262d05f63248657285a50a20bcc17d02f2023ca24419d820e51640ce819b18e50666385819b033231da0efc0090b5a009c10f933d0caa13a43cd82ed071a14d474440e788a619bc27992d1029a4eac3f587ed0fe21dac37c86cb16d2125428c802901ce0f0437a41dd89e6114c3fd41dba7a647cc2fb41d582fa06ec0bd41d380da05640c182f283a33e3c2a98f9e839f043c84741c785ae465a003c3d3000d05163258144838b169414e41c389e246846e84139960604e20ddc17f0361057e0af91f715a500ee01d865a81ff03fc74141a58a2e2a0490e419389da1084583417395c2068c462416b8bca35aa0a5c3ab1d061d6421b814a82cb2da48cf930c82bf0ce419d8ae882bb0184400413b843e000409d8d392892093a067c0cf0766453a0a2c6550cb22092066c095019a05120add24b063d04ee16b808d027505565998593165d05363f292d082970f843de4149850a093a0a2c4db08ca0d3209dc21f259504e61b382f2825701540fb804d0766033c0204119802a0b5410b940c81ff01642758c0301fe05e2089c14d051904460f481f710661f12082c08100f23e8a07fc08f1a2103e6046936881eb0d244db40478062011a077c8cf0692229a06ec4e50791035e00081c6818319c494240bd8f420e4c0ee40b98d3a11943664073804e01cc05bc6830a86169c95440738146031403983b1017901ce06286b9018a028c34480b701821b0c2ec8027076a01cc2de947703e2035c33e922d02d605cc06e4073818a176405180270b7a15d40398323017203bc15a942b22da45fa06ecddd0985030606285b700e2176401382bb251221ac06080dd053e3f8205bc4b3018a1ae405180c50bb202dc00486910fa6458c3ed86dd0faa1dac2f784e5004e00041c683b5095a16f4a3b80d70cfa1b6498583cd07a614bc28f886b086a0aa43d8814701ea064c1a780f8816f) (q (ReplayFast.packedGroup 6 0x4341208dbe801705ac01380dd001616cc100837f00160af4320863d00d6007a100c16b0402083c0c681911e29083e15a8368840308040058641048608ac775420182d6079e77880c78cba031a0b5d4970015058e31e86450cba0a5c14c8313278a138c78e400b8016053e12282431b4a0f5c13941338cba17bc2718f5081fb36940868e5e81e7198c2c992668017197400580e58cc6057a070cf05048201ec6df40bd84563c12005c00b001202f41498f05048236fc0378de705020af205ec00b0cc200242f78f5101ca0aa432f86631d9203840798acf1abe35dc6b983470cce37b41f48a930faa10dc05e8349196a27ec10782011d0503ce32f80f3029e3582079c66101ca00243318027043a1f543ed87a10dba527407e816301e604cc41441638012171c013821d0faa1e842ab81d71c720e343d983a31e460d1c50e40fd9976079c65b40f390a20d240b140e180121984356865f0c8a1a94355866301c2179c29e85e11ade2cd40138f05043a1f543d087b3068e38e4a4e8b6b15460e3466281d7074608ac07994e70f720852070c0090cbe198c567816b004e08743ea80bd01c208e403682750a0603f213accbd0bca330211cc0270012198c567834705ea3b2414a91d31d5d03863318acf0692038428280fc81c3038450140fd8cbe05ac07e8455047105ae0b58d668473198c56786690012009c29b821d0fa6144416e917281fb350c2f28d3e801708e407e800b0cba09047828ef7000a05062b981408473091407ec00b0cba03f411c804b04ea3abc6df82bb1e5e15e47a88751045d09d6005865d0472012c13a8d9905763a8c3a8807b1d5109d632e823900960aec2b985711b5e3ccc3a8807b1e51093e2b98ef68473002c07e824f04e903f611c824301f909d60048e8f046a3c12127c4b10016075c07e87230062090c75782f5091a093c30d8f511dc61ca43b191fb1e5d093e6df822f80f63d0207ec5c3049d037615d86630cba2882005c4b1045608b414a86ad0d4a198435586631b4a08bc110800b002a036c03a80a301ba387c08580d481bb1ab407e8d050ffe01a406e422f84560aec116865d1b4a08bc782803100963bdc2b78f090ea209ce03d8efc82cb02a40b24205800220da0f1c00103c506be0188ac3035e078e0f1820484e314dc29e8d6884df2a7c3b482e108f509ae17f918a84d3175c4b24159a7a6056212cc2591735099662c800110ed01c603880c484c710cc9f24261a4f2325a12ecc851482314212cc4f109ea2e020e2c1c50d4e513202ad26d04b1010602a804084b300045634257893e4d72125d36901b108fe0c08610846704a46824229a23e15cc88740638856018a113c31705420c5210ec0310d21086e057805c843302a479f421397720cec0008ada840f0004561420595ae0ce456041f386822d3a0f1c33b06822ed20e0c001157d06e67028df70c0238320dad007207a042c7cd41a58bca0772073d16d24dd032e84490910aa641a2055d27123e9029e75380d480af08ec02b40a58d524b4a03acdfb1bfa1ac2023c8d700ea26240578968807b13cc90e85e5034a1fac21c87a11ce6039a003c0070002017c934804b0b26032a003c0f70002017c05781b909520044003803d06a61664023403d807a000402f80a50b2e4c12052c4a9007a000402f82c101ee004401886d11ac205a401888050d1e1f4c39c83070ae6411a01ec00100be166441f4011807a16640088352807b00f402380e31a2900f62ca8597008e004607183ae800f028407b800100be02bc0dc8031014e0e7c01e8007000207c4814400781ee000402f80af037202ac05280a701420424259811b073e0654018803d09521b4400080f70382004400385950b2e011c6a583af1a6a1a3c9c79194800f00c401e84e901ee078c7539045009a001c82381b506f21c6a0f1c00103e107060ca83d303e23a9a01ec4e9007906e6135948919c903de07b89451272166402541ad8d7a17542e0929283570d048fa41a9959e00246eb416980020cb20aac6c72709000e368800282a33be44a486531d221a84543922d0c8e50d205cc661017104fe1828639274901ce0fc94dd00e501c60fc85b50d7a0aec0384133a41a181a091c3231e09047e013804a823b050c4b6411b896e07ca043c5bd010d03b625c80d580023cfa066c8f3068222fa061c11d04ad02d63f5856b0fd9027e2798b92811f0004557408781860edc04f40758152029c5564035806a023c0b480d480bf52540aa405d988a0004109402d800a3da40764025a1fe441200fc2992925001601683d91f2600947fe801f00be001486290c3027e0d72016d0c703c6021c03a8fc1046641dc01681a9000a431402f90c323d61d6c37690c7095a0f4c1ee805d219500b61199077218e00b403d950b1f25021e1199077005a06048c180cd046641dc296823320ee00b40c081230359017e1199077005a060402f8f930246021c2968150810f08cc0d8907680bf12341199077005a06040028e9b1d3a047c0818095028a4184a8584bd09b208cc83b8005218a04fc29083dd2192432c2648031125100b6861823320ee40d402f802d092643240c2813323f100b681a8005218a430c8f580251ffa04fc016405fa06a430c00290c5004a3ff409f805f005a47aa02fcf93206a430c24684932192054411990770a42) (ReplayFast.packedGroup 6 0x18f4352865d0d560f643168479000e045c07b404f8cc2177c356866300d613b406380a1009e297c011891b02ee160c05e404f80c6002c018804f0e45031e035806300161984331813707ba031ca24808d0179031e35286ab0d5a198c0f88214817b018c005863d0c8a4f7ca10872280d7018c00580030cba198403580bd026e130c78a802f1bee01f46f740bd80c6002c001865f0c8218f4352865d0d560f641e9813707ba18b423c80071dd201f473b407b80ba226c8fa406b80161ab435283d90a65018e00580030cc63b3c01f8f0507b2034c0358efc807f0f740054023809e002e03180230016000c35286ab0736170c215803f0c49018e00586410c7a018c395865d00f63c3c74f85c302823c6203dc64500f618f4031802309460c6c063407b8c8a01ec00580f1089a008c031863d283e063c18d80c7017a36a203dc023001603c422680030d4a1aac131922680c7008c00580f10856113403d8daf01c2062c03185f11daa507c28682a31b66367424684c51b860fb48f540e18016000c35286ab01ca0384141922681c301ec0018da101c2008a072c07b0006368400580f1089a008c21586ad0c7e04f4070c18500fa364a03dc07b01e202f400580f1004610ac00186a50d560f5c2588625007e1c8c0f340bd80161134011842b27a24f9406380771cc501ee00585c300060394018807a807f0a940e4402380460384078800b000600fc03c8ee4807f000c35586a507ae18941e68449089a1974330803f29da123478a815300f23b5c76d8ed306f20f0c3ad91e100ee02f472d8121047e54240ab81671d6e37dc71d833510f100fe1e68107025204bc03c80031dae3b6c70d8df7092600fa011c0231cbe000c03e8ece804703c4a508f151e02387c01184931ded008e00580f101c203a408383cd1dee008c77a40e98cba1984a7640e19b7603cc6c680f10016197433080fd29da041c1e68daf1b5a124c3a1875f230e03a407040fd9e2a03ce0018da101e201f4a508d9281e3002c001839a81c348446c4400b8006002c77080031b42002c0408db680d7180c41440218aa63942005c06b0042002c00186ab01c20a6c14580f081c30384078c65d0cc6002451040e180061aac8e3828a80d700842c8800b00d503760018ed71db63a04a318e96817b000c03c806f1ba901ae001824c8043000c1eb807b1b7d007e7518eb28017002c112801f00063a5c03c8d98803f007c2c886410c7a162c010801f001619741918135023e15cc6d780771cd5008600f85910016190431e93430016007c035865d0cc2089405e80310096025c96d808d004102f6391800a80d7164432f865d00d6001a04bce030ae637d2010c0310b22190431e86450cba08942c5831b00963a8c2168732803f000c00f802100f701e4774406b8c8218f49a14021847a002a00fc00b047a36fa005c1cd0007053c0518021048208ac0058d99003e000c04b806b0c8218f42c5865d0cc636bc2b981f10095002e001801f0042090404b806b0456002c32f86410c7a197433080771caa037405e8e13098601ec738844d1cd6162c2b98011009503763568def02ee042c04a8e12817b1ab43308663012a03e2035c00b0d5a1a9433086ab0cc639dc6df80dd021e38bc10a809500d5025e3318f3e80bf00c43914021803e000c010805f01aa369472f86ad0d4a1984355866301fa043c0c3807500d70234125405f8cba3c14005865f0c8218f4330822d046e00147428ef70ae6162c025826500be24e448989470aa63dca02fc6ad0cbe197402582650062028c08a83d31c3e3bd407185531739008632e80031e0a007c005805f00d600841168005012e093c025409780123c12035c00301a9017e00f80030016017c01080d480bf190431e822d0b15008672f86ad0d4a1aac6d280fd021e018403a401f8c8218f40108f0500be002400f806b0b164b5c116842d04e63692035c0210006197402f8f050012007c035804b049e00141168da5012e216c13940978d5a197c352865d0d56001c03a921500de376200fc6410c7a1e640369259003e058a02fc00b0d5a18f43228643030606140c0817f062a3c0424580a3034e05aa010c0030cba08ac0b480210c7a19140d891f302b2060c18d40218456190431e858b0cba008402580030456017c0d38241012e14b405e807b1b3215cc6d740bd9d5215cc79440979b7e04cc15c885b045d0086001822b00be19740b4800b006200840d3920101c23d0202fc65d02d218f432286210e9e0c6a010c65d03f5000e00180270012048a001c0970d4a1aac00184310852188c96b80210265000e04b865d0006199421992d7009600847a88f2f0af202f475740218cbe1974331805f01e249a2001c00b009e025c25f806900d61ab4320863d0cba190c1f3820107be0e34001858b05ee0642001c65d0016198c00182bb1441000e32f865d009609c43308cd50cc60154001802101e23b2c6f592ee81e31974079804a80071974025865f0cc63d24078805f126e000c6f8926706820b7c0ad8c828403002c32e885b061e4b5c17b84e31e99025e25f80970f62198c508419184563c02078c3231e01025e00586ad0c7a191432e864300ce080419180f11e0a0c540188191012e0bdc78040218cbe19740108d188403009c072c65d01c905ae32e802705ed03f607e8e1e81bb)))) (q (q (ReplayFast.packedGroup 6 0x1d5c846402b803e3e8c06f810d121e42340b6806f1fa1007e0038001020e04448468117003e40341e984b7221651248868083005601f487b402b800e0de42e2911b046e08b485780050aa600ac2b98dbd0f5a006208bc0070002041c046900d0222423401884bd034203ca046c007011a12dca244111800e04440838001258603f40d8950b030a060c88c8311043e076c88e8b8e8223001c25e8007020e06c4a8581850306412488c9101095e4434249824881fb12f400340f1864a001a058c0b101e103462f280d081ef16ec003406180c2073c7d240f3843647d2078c0010366066406c8fec81db2c3c5738b35016a2aea074cce31a2e320459281e91add009600385bf00490396497894709e60992070c5b1000d03762e2800681af13bc2788b1080c3403c030886881a7019c8da40d18ce22f3c5b440cf88a619c428840c7a33e46a205fc26509ea24c205ec225052102e612b8054803f4124084908c801f1d740a3801f001d02d62798355027d01562458054815b137c02a407388d60152032c69d00a901060fb804080a319d405a403b85ae00ea01cc4af000d00c625b8006805f17040034027835a001e000800702bd0066003859c802f108402a4007818a01cc00340098682084a003c2050146009c10e87dd0d961f543c087a100620144003846500aa118c22880c509d200240eb8017000e196402881d70f2248a200bc027043a1f543d98051000e119402a86590caa19443258017018a14e46e6825502560062004cdd70aba0e3406881a91c7a0d0405084b3001100661b78217003100261098c7509de00ba003c02700a2028c0678051014602b48a780bf01da12cc2548009043a1f4c00092290a7200e400382dd0682084c335851108b60154089875d23ae02e2003c031043a1f7436587db0dba005c02891f500ca2b8c00381df1051019610e87dd0d9610ec3d54039806208743ea87a10002019402880c5096648a471c80ed0fba1b2c3ed86dd0f66005c2b48fe7007247d441485d50576510c7ef825515ca1de420187aa807308743ea87b300621f6c36e80170f42000402880c50952002425992291c723f9c1cb838f05ea09b40ec82dd06760d04762821308be02ac41482090a02175415d8403024a2e3c01c8fdf06be0302056c031043a1f543d0838d000238e49144065804e005c0eb80c500a2028c2748ebf000200c410e87d50fba1e84365855d071a04448a784b923ae12cc0508e3d23ea07d421d851a801300040288009004e08743ea87a10aba375c0d4838d1c7a0d040508349229e26f2028c051004d005e00b81e280a300040d78017817a031c013821d0faa00c406285db0d1213ac02c8017180605ec03281d702a201442248e83071a5242032c4eb00b205ec2ed806500a22a1c9174017802e02b4013821d0faa031c3b580a109620d041098b69040d03260578206818f009c10e87d50f6600c406280bd015a0cec3d080c70cce032457f40c7815a009c10e87d5018a02f419d80d5002e1ecc3d0803117da02bc66580c9185502f688b80ad8002009c10e87d50f4206a40eb87b3159e031429c80311c720e341d190e080d71944035409787ce0152043c003289101d61a08142800f001c26940038006153201dc003007501ae001814480c7000c0e340518006014200cc0030031017e00180d6809f000c8bb404b80064f52024c0030cb500fe33c94e4805f13349878518802f005c013811a802f000487080170756112474180c4802f021c25980170043000405540178966008425b8017015a015200bc11b095208743ee86cb0faa1ecc3d08031075600042628a111d06005c0a5843723ae03b413287ab0cd2316c0648c56804716cc96340218002176c508401f830205d2008c67f0539002e22981551cc1001e04081a10a35000e027800b00061a9435583db007e004400580070476007a003c04f00164b5c09386ad0cbe1a9432e86610d563c14003802f00e9007e00583d3009e007c0108f50803f013c00592d707a60f6409380030cbe19743308007046200bc00f81b91be61cb4700402180163cbc7928e8f0462518c75740118092013c00580030cbe1a9432e86ab007e189496b83d907a6008c03184ad0a42017c07b806b002217fc03e80211ccd0046001865f0cba386c76d80110ade012a031c03f001601241ec802307a63184001805f00d6018c79080811dad01ae02780031dda02047a240638016000c0318ecf046208ec06e40638bfe01f4010c00b1cd6397c1bc856f047600842cd405f8006017a024c00b07b201240018edb01023ca2024cf15001619743308049098604dc0314049807e1a94356853300c6013c96b8f1500161974118801f0096099479a868f0fba1c040248e2f09263d22031c0031dfa0204767404f8016018c11d800b07ba000c35286ab07b218b4027865f0cba018c09b864107a618f423c800700bf01ac774404f80c6017c005803f012e1984017865d009e130c05e8f14809f013c031805f00160f64355803f012e198c32e8661005e036400180c702da0a4451040c78d4a02f471b40978016018c118804f0d5a190431e86a50cba1aac10a83d907a611e404b804a80bf04dc005404f80c6002c027813100be018c0058003048e3ba41ec806b81023d02024c00b07a616440058131032a0124001865f0c82) (ReplayFast.packedGroup 6 0x5e0008f3f0022001407b80070d4e0084038800110c22bac59881a30bde2b3c2f090930366022c89081930ae9005607f8212800b0004019800500620044054811f002a0004276808b013a4dec00882f50002009400b93470bca1fac849876b02e600b4488803d16d100b67308206800b0004002888309e64b72002c031000200144a08d4f190a0db459480c71cc1009602e892d01e603446a5400581ba001200bc0e9127900160088015221e19d4054811f000e08a488f86a9000a15bc89086b5054617dc0ed8069211e0dec0ae904b0922014415f80fb0629005600082651646352463e8d65127207a40188ce0802300ac008803902022014a0b9393006203f401681230002005401280e5017e005c4bc819d1fd9009600a802b002200e49dd9393005a048c4069102802b00ac00880390202005401681230206019c1108005011a4eec9c9802f01fa00941148047002e13bc0214047805a03f4008802b272600e49dd81030202023400a812300ce0884012802f000a08a40518805282e00c4000804713e23fb2051c4f30085023601c80110056040c0168123020200540338221277609941248024805b00e401580dd005902160a48250805b004401686a9022a028a016c01102020054081806900ce20149dd808d010a028411085f7005a20341d6408d81ba00440938d050002023401c8103020203f40338069002a028ca2586a9010a028411085f7005a044a08ec67108a613cc73e404586f606fa008c011008a07e40624045802203dc092807101fa000401580310c7604c435385d9010a192419883b507a60f34129804506c60dfc61781b126de0474468827d04cd04c6008812501ee07b40f083d4802300ac008412d942e0d1408580ad12e5037e056810a802300e4008407d841a3fb2008c0fd006201f4008800101aa037c0968213040e04c4a7b8e69038104c68fa8c7318e214dc005412d800203f40d5807d01be02d407f40df81fa00c403e80110002037c09681ab01fa004403e8031025a21940008341156e2ab40d280ec825b084c5af8b5b16ae069410340df806201f407e800101be084c5ab8207155207741a385df0236289a06fc07d01fa00041a091f5155e068c06f8a9a81a714dc044821311f6081c22993650f920e4c95e85d311e501f603e800101a604ae19c8ad481a70d0403ec07d017700e4109407d80fa00ac483407d96c600440008c8d15d6321429b800b00c300c41034011800201849f78061000201f401c812d01a61e2c0d180fd0056038c814875520860d04000801080c301f40188039025a018405d80ff8002065a05dc1a315361edc00081e901bd018603e8061006200e409681230002081c05d821316be39a407640bb8062081c01c821303ba114c27981650bc602ec21b8e6d16b902ee0008031005600e407080fd003e17f4095911f130a026404580fe80fb000403e406181c2000407e8123025a00e40158031019a007c9ac939b26b640e41ec83cd01aa413c0308eb5017604c400840bb9d4e000446886b309e23ea400b830f1a7202ea098c34104b904be10988fd11e60e4c09740cd826210e40668137887204cc09b8341188104de0f98341042639a4103413395de2bdc55580b515ad04c609880ed1e7d04c60e5813116be2e2410181e916f104c61a08213040e39a4481412f8f86462a096c0fd004104ae01c80e108ce084a08ec6af03a9011e48d804706aa047410c820681a700041a08b10813b034c471409ba2da0c42024c09d01360122094c0df0023506457540078022001a038c071000d04960e28006824704b400341218d9e001a08fd1b3000d046e0de8006822f5294003410b90ea001a075d1a3000d030634a8006815319fc00340a18cf6001a044c6bd000d021614e800680f31a5c00340738976001a02ac4b5000d006600380190b8a408a00cd01f00e6402402a801f046208ec8018ffb0ae626b4394861f0032154c1e9901c80e7001c25e8007003e08ac80182351ff609047af8325065601dc7fa8757036206cc9e991f30eaa1fd47f2818502ae405c7f4902105f6184c04487210e4a47848c3945b01d612bc277825880ab01e47af4035800e007c19280350002037a01ac00700e6015401a8001022e007c80b905102360214289801f020e042c0848fab212e0f4c11d8231036606c489390b521a2055c0c2817f036e079489b90650e1213c4a2d407380e6015400081170142037c00f913702524e4a050c01f09e202b405c4073800e045c289801f02420cac0008971006a045c0398f3e80ab0154003407380e625b40cd80a91fe901ce000896a806b001c01a8055803e0c941b14035800e007c1928001023e041c06c80a1022e007c09180ad01be02e482880550da600d484b8179021a3eaa02ac0070002037c00f811f020e036408b80a1024602b405c90510d3244e4060815720ca0224a2d87090dee03ac3398ea109da005c02a81fd25b619540399127066242d42a98b0a8247070c103411f800e000400f811b86563cfa08bc001022303f48fa40dfaa324f0a05cc007064a0cac11993930171020e00385c5000207f41ef407d80563cfa00fc02b003e0352015c4c1000d007e00384bd096e00ac000801f1f46041c0d980d9211a043c806402b800e007c2e283df000212f47d1810700564124061900d021e)) (q (ReplayFast.packedGroup 6 0x23c1aa8a8309e2019409640178062004c0158f3f23ea001c05a8aad03ba0d0c2ef811b141d004e088803100222b840158f3f040e004c1c980dd15ae000c07580390bbe2bac0ee8212802700ac79f8aeb007200c4103821300360472008c07101ee000a006c0dd0005001603280de800700ac06a8001006200140648002800b001401c800d000603f48fa80110fbe02d409540118062081c57580110425003607e800700190046a378109153500368fa8abd1552068c54d8039155d000e07e801700060004002c0070251000e001800706c5000e0188003002e000400f91f5000e004c083800b001a00e407680050032068c7329099009e004409b909b00b6425a008c5ff0bfa004200cc01d15d50016018927d000a47cc9e9816f01ce3b0c027808726b618aa001cdff002e000400f91f5000e004c083800b009e00e40768133004210e4056801900064d6c1ec8fe31fde04347ad4021a3ea035c0f59018803f00c48fa810701b206cc7f781a3033625b200ec031040e03f48fa8039042607742f18ace803700040038aa901c6084a009c0010072005c00980070132005c50b8a23002e02d408840178682005c003832e802f00c41a082070072084c00ac0e327461bf43d7401394260cf40e04011834614ac3d5400f8022003c2f285df000e00045af811b0131003e000800f0bce2b3a008c5df0bca0004508811b1085003e1a080110af2003c29b82c10cde005435982fb00261f243bb849d017500561a080110ae2003c00a873b0fd60b0400b8207017614dc160866f08a6033c13740178952084c6e78f3100e6015447d40158682003c29b82c10cde0052008c341001e14dc160866f00220c0c39d80158f92004e018820708a602ea008c00f068e14dc16085e50cde177c13080610072084c22987c90e7600fc08d802b1159003e1a385e70bca177c1a0800f1902046c527400f80e2323a001c0b9000500360608002801701e4001400581c2000c09a800501fa06ca002c0fd000228440018135007200340028003002213ac006800b004e04d40008031007203c40ca80128017000c0008135002205c427586d70d5e02841e6920126b6010400782bb017a162a002c00301e20004002947f23ea522c96e834118ea2d5c29c800a8023000c062801100f204d43aa80150baa042c15d82ac802b000c01c813501e203140088001001a00c40ca935b0042004e06682070a361e5c3b58001171e00d41a082131cc204ba008c00300f2013c001813527a647cc050864f22da49bc2c5932504621e1a006c003026a02842a1800111e203f4018826903fe07bc09086a10d5e00341f181bb2671003602580492671001e0788002800b03f4018805c800703f40018011043e03847a780110006087c0708005298200348e18006801b0384008818d2955001e00880a9294d00160018005002200ac01c803101c2001c354813b043e008c400849a800b000c0918011000200ac05b8039006203841ec83d3036602c406c801f000a003419989f1235e01d480885fd0049003684182370195001600080d903660112001c039005603740068013000a006c00b800307b2545c00f4003802e075c00881170d521a7c06e80a9001a00a408f8031000a153c00082510416005469880a700064d9a00ac00101b202c446880150f3e03ba00bc011022e1aa434f80dd001a00c4002854f044608dc0358017002202a400080371a62021402f401b819601fc03b801f07b207447d3400d8052004c00880a9023e00c400282f5000206cc04591f327a6026c0ab80dd022e1a7c006822d03620af4207817d044605fc136803b132e006c9ad8401059a016406d801d005a014c374806f0dee3e847d28f7d09263962016cfcd1fa6154c7de401b8022004c01480dd23e6026c006822d07bd00360d980110052004c054800d00360b5c3aa8314801b004408b86a901ba00a40d98013006200142a78001001a49f40dd9281030600b41ec8057003e020487c90f50aa642a2016c011022e4f4c8f981b303a602a434f80dd023e094c02f82cd01aa113c08281b48037004408b80dd0152006c02683df04a648040bf80a48053004c0148095002e00440188001022e1aa407c93cc80535284a8580dd07bd00961a0821317fe081a00bc0110152047c01880050002036405880150b26005c06e9010802f00c400880a9023e0004058800501b200542c981b312360844000807b00220bd41038333007a477a009c0110152047c018800500020e341e883d3000e1aa400980c3100206cc05880150b2642447d3901102c24594087826b113100560d9800112f201f2009c01107a2001c35483d300620004009809305e600540c48138802700441e98001002647cc00b82d703fa029a00bc0110152089a00ac0010366234412d4013802a004c1e9806d27a6029a00ac013002202a401880011a2202441b38314802700441e9825f015200142a78063002202a41e883d302320f3404180070d520004009873d03aa4382009c01107a20f4c03480070d520004014809701aa02ac75e84f1171d00160108015000a01c40008017002602cc03880310002072c0128207191e179c0ee402589e6000419c81a30a321e5c3b58be91cc22b4200bc0310042005400280710002005c06a80250346027c5678341004b081c0ee85e32445) (q (ReplayFast.packedGroup 3 0x81c8c587690ed61dfc0078c3718f64a0c63a400f80164af48aa8c4107ca324a004c031001600e4109802f104603f410380130726097461b92bd00561dac73088f2800f005400380dd002600240188003007219dc160802b0682241c06986ff033d002601c8007002601840078008802b00c400380110056004c01c88350012081c007c0af0029001e003801109ba00c410380dd00060224003800f291e0262007c013068e004c00b80190726003a00cc00706822d8a007c0dd0006004c00783410072001c51382130dfe05345ab4017800e07ca009c01301ba000c01c80fd0256004c0158f3f23ea068c0039379002e) (ReplayFast.packedGroup 2 0x10022004c1a0800701c2000c0028a110016523a003c0070225001600285fb00190016003800500060384644400580260014958800501fa004c2ea800901ea00c400580390426081c8c5876b005e4af4905400581fa28442ea8005001200c401c8213005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34536 : (runProg 6 (evenMask 217) (s34536,get4 s34536 0) p34536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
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
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h8 h28 h30 h64 h69 h84 h93 h96 h99 h100 h108 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s34536 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4042,(R Z7100 u99 99),(R u1 Z6 1)⟩,⟨Z907,(R Z5050 u127 127),Z907,Z907⟩,⟨Z1924,(R Z5561 u93 93),Z1924,Z1924⟩,⟨Z2888,Z6138,Z2888,Z2888⟩⟩,⟨⟨(R u8 (R u7 Z344 7) 8),Z4666,Z7425,(R u8 (R u7 Z344 7) 8)⟩,⟨Z1105,(R Z5288 u117 117),Z1105,Z1105⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5640 u96 96),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3058 121),Z6358,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z543,(R (R Z4834 u96 96) u117 117),(R Z7736 u28 28),Z543⟩,⟨(R Z1362 u28 28),Z5379,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2432,(R Z5792 u117 117),Z2432,Z2432⟩,⟨Z3437,(R Z6558 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z736 71),(R Z4951 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1692 65),Z5474,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2652,(R (R Z5870 u117 117) u127 127),Z2652,Z2652⟩,⟨Z3735,Z6780,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4294,Z7164,(R u1 Z38 1)⟩,⟨Z969,Z5206,Z969,Z969⟩,⟨Z1973,(R Z5578 u93 93),Z1973,Z1973⟩,⟨Z2924,(R Z6196 u28 28),Z2924,Z2924⟩⟩,⟨⟨Z440,(R Z4747 u117 117),Z7474,Z440⟩,⟨(R u71 Z1172 71),Z5310,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2221 108),Z5720,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u126 Z3197 126),Z6416,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z578,Z4870,(R Z7767 u28 28),Z578⟩,⟨Z1424,(R Z5402 u127 127),Z1424,Z1424⟩,⟨(R u108 Z2487 108),Z5809,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3500,Z6610,Z3500,Z3500⟩⟩,⟨⟨(R u8 Z776 8),(R Z4971 u93 93),(R u8 Z776 8),(R u8 Z776 8)⟩,⟨(R u100 Z1739 100),Z5496,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2692 u20 20) u36 36),Z5986,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,⟨Z3776,(R (R Z6841 u28 28) u99 99),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z87,(R Z4402 u93 93),Z7243,Z87⟩,⟨(R u84 Z1013 84),(R Z5232 u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2059,(R (R Z5607 u96 96) u127 127),Z2059,Z2059⟩,⟨(R u121 Z2951 121),Z6260,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z476,Z4789,(R Z7589 u28 28),Z476⟩,⟨(R u57 Z1239 57),(R Z5329 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z5749 u117 117) u127 127),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u126 Z3304 126),(R Z6468 u99 99),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z4893 u127 127),(R Z7821 u99 99),(R (R Z621 u5 5) u15 15)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5424 u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u57 Z2525 57),(R Z5833 u117 117),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3591,Z6682,Z3591,Z3591⟩⟩,⟨⟨Z833,(R Z4989 u96 96),Z833,Z833⟩,⟨Z1779,(R (R Z5516 u93 93) u96 96),Z1779,Z1779⟩,⟨(R u84 Z2710 84),Z6024,(R u84 Z2710 84),(R u84 Z2710 84)⟩,⟨Z3827,(R Z6961 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4562,(R Z7322 u28 28),(R u71 Z327 71)⟩,⟨(R (R Z1049 u5 5) u23 23),Z5266,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R u57 Z2102 57),(R (R Z5624 u96 96) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6312 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z497,(R Z4816 u93 93),Z7624,Z497⟩,⟨(R u30 Z1305 30),(R Z5346 u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u126 Z2386 126),Z5774,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3339,Z6514,Z3339,Z3339⟩⟩,⟨⟨(R u30 Z664 30),Z4932,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5441 u96 96),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2608,Z5854,Z2608,Z2608⟩,⟨Z3649,Z6745,Z3649,Z3649⟩⟩,⟨⟨(R Z886 u20 20),(R Z5025 u117 117),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1871,(R Z5544 u93 93),Z1871,Z1871⟩,⟨Z2826,Z6080,Z2826,Z2826⟩,⟨Z3866,(R Z7043 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4070 u96 96),Z7123,(R u65 Z21 65)⟩,⟨Z915,Z5054,Z915,Z915⟩,⟨Z1937,(R (R Z5565 u93 93) u127 127),Z1937,Z1937⟩,⟨(R (R Z2902 u54 54) u64 64),Z6162,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4706 u127 127),(R Z7445 u28 28),(R u1 Z398 1)⟩,⟨(R Z1123 u94 94),Z5293,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u108 Z2177 108),(R Z5644 u96 96),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3071,Z6368,Z3071,Z3071⟩⟩,⟨⟨Z547,Z4849,(R Z7742 u28 28),Z547⟩,⟨(R Z1366 u28 28),Z5383,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2449,Z5796,Z2449,Z2449⟩,⟨Z3445,(R Z6566 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z745 71),Z4956,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),Z5478,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2662 u99 99),Z5958,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3752,(R Z6786 u99 99),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4318 u96 96),(R Z7192 u28 28),(R u1 Z44 1)⟩,⟨(R u84 Z1000 84),Z5212,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u71 Z2007 71),(R (R Z5582 u93 93) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2928,Z6212,Z2928,Z2928⟩⟩,⟨⟨Z453,Z4768,(R Z7512 u28 28),Z453⟩,⟨Z1182,(R Z5314 u96 96),Z1182,Z1182⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z5731 u127 127),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u126 Z3202 126),Z6430,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u108 Z582 108),Z4881,Z7773,(R u108 Z582 108)⟩,⟨(R u84 Z1435 84),(R Z5407 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2495,(R Z5816 u127 127),Z2495,Z2495⟩,⟨Z3506,(R Z6634 u99 99),Z3506,Z3506⟩⟩,⟨⟨Z797,(R Z4976 u93 93),Z797,Z797⟩,⟨Z1746,Z5501,Z1746,Z1746⟩,⟨(R u84 Z2696 84),Z5994,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3784,(R Z6847 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z141,(R Z4430 u96 96),(R Z7252 u28 28),Z141⟩,⟨(R u84 Z1017 84),(R Z5237 u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u100 Z2068 100),(R Z5612 u96 96),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u121 Z2955 121),Z6276,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z480,(R Z4795 u117 117),(R Z7594 u28 28),Z480⟩,⟨(R u57 Z1251 57),(R Z5333 u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2310,Z5753,Z2310,Z2310⟩,⟨Z3319,Z6486,Z3319,Z3319⟩⟩,⟨⟨Z629,(R Z4898 u117 117),(R Z7830 u99 99),Z629⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5428 u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u121 Z2547 121),Z5838,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3611,Z6702,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z847 65),Z5007,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1790 u3 3) u36 36) u39 39),(R (R (R Z5520 u93 93) u96 96) u127 127),(R (R (R Z1790 u3 3) u36 36) u39 39),(R (R (R Z1790 u3 3) u36 36) u39 39)⟩,⟨Z2735,Z6036,Z2735,Z2735⟩,⟨Z3835,Z6990,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4594,(R Z7401 u28 28),(R u71 Z331 71)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5273 u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u121 Z2119 121),(R (R Z5628 u96 96) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),Z6320,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z4821 u93 93),(R Z7643 u28 28),(R (R Z515 u3 3) u15 15)⟩,⟨Z1328,(R Z5350 u96 96),Z1328,Z1328⟩,⟨(R u126 Z2393 126),Z5780,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3375,Z6526,Z3375,Z3375⟩⟩,⟨⟨Z683,Z4937,Z683,Z683⟩,⟨(R (R Z1604 u96 96) u127 127),Z5456,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2613,(R Z5858 u117 117),Z2613,Z2613⟩,⟨Z3707,Z6750,Z3707,Z3707⟩⟩,⟨⟨(R u84 Z891 84),Z5036,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z5548 u93 93),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R (R Z2848 u23 23) u39 39),Z6100,(R (R Z2848 u23 23) u39 39),(R (R Z2848 u23 23) u39 39)⟩,⟨Z3881,Z7063,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4202 u96 96),(R Z7135 u28 28),(R u65 Z26 65)⟩,⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5194 u93 93),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1959,(R Z5569 u93 93),Z1959,Z1959⟩,⟨Z2908,Z6172,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z421 65),Z4735,(R Z7451 u28 28),(R u65 Z421 65)⟩,⟨(R Z1128 u94 94),(R Z5302 u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2204,(R (R Z5648 u96 96) u117 117),Z2204,Z2204⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6396,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4862,(R (R Z7752 u28 28) u99 99),(R (R Z569 u28 28) u44 44)⟩,⟨Z1388,(R Z5389 u127 127),Z1388,Z1388⟩,⟨(R Z2453 u127 127),Z5800,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3486,(R Z6576 u99 99),Z3486,Z3486⟩⟩,⟨⟨(R u71 Z751 71),Z4961,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1720,Z5486,Z1720,Z1720⟩,⟨Z2666,Z5968,Z2666,Z2666⟩,⟨Z3756,(R Z6799 u99 99),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4350,Z7200,(R u65 Z64 65)⟩,⟨(R u84 Z1004 84),(R Z5224 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2019 71),(R (R Z5586 u93 93) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2940 57),Z6232,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z459,Z4778,Z7531,Z459⟩,⟨(R u8 Z1202 8),Z5319,(R u8 Z1202 8),(R u8 Z1202 8)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5740,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z6444,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z589,(R Z4885 u117 117),(R Z7779 u99 99),Z589⟩,⟨(R u30 Z1450 30),(R Z5411 u127 127),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2500,Z5821,Z2500,Z2500⟩,⟨Z3524,(R Z6648 u99 99),Z3524,Z3524⟩⟩,⟨⟨(R (R Z809 u72 72) u96 96),(R Z4981 u96 96),(R (R Z809 u72 72) u96 96),(R (R Z809 u72 72) u96 96)⟩,⟨(R u100 Z1752 100),(R (R Z5505 u117 117) u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u84 Z2701 84),(R Z6004 u99 99),(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3800,Z6855,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z247,(R Z4446 u96 96),Z7260,Z247⟩,⟨(R u84 Z1021 84),(R Z5242 u96 96),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z2083,(R (R Z5616 u96 96) u127 127),Z2083,Z2083⟩,⟨(R u121 Z2959 121),Z6294,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z485,(R Z4799 u93 93),Z7600,Z485⟩,⟨(R u121 Z1270 121),(R Z5337 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2342,(R Z5757 u117 117),Z2342,Z2342⟩,⟨Z3323,(R Z6496 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z4921,Z7846,(R (R Z649 u69 69) u93 93)⟩,⟨Z1554,(R Z5433 u96 96),Z1554,Z1554⟩,⟨Z2570,Z5845,Z2570,Z2570⟩,⟨Z3620,Z6710,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z854 65),Z5016,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5535 u93 93),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u126 Z2809 126),Z6052,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3854,(R Z6996 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u8 (R u7 Z336 7) 8),(R Z4618 u127 127),Z7406,(R u8 (R u7 Z336 7) 8)⟩,⟨(R u30 Z1078 30),Z5279,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 Z2126 121),(R Z5632 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3030 57),Z6330,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z525,(R (R Z4825 u93 93) u127 127),Z7659,Z525⟩,⟨(R Z1339 u94 94),Z5366,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2404,(R Z5784 u117 117),Z2404,Z2404⟩,⟨Z3417,(R Z6534 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z693,Z4942,Z693,Z693⟩,⟨Z1614,(R Z5463 u127 127),Z1614,Z1614⟩,⟨Z2620,(R Z5862 u127 127),Z2620,Z2620⟩,⟨Z3713,Z6755,Z3713,Z3713⟩⟩,⟨⟨Z897,(R Z5041 u127 127),Z897,Z897⟩,⟨Z1899,(R Z5552 u93 93),Z1899,Z1899⟩,⟨(R (R Z2873 u117 117) u127 127),Z6112,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z3885,Z7074,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4262 u96 96),Z7142,(R u65 Z33 65)⟩,⟨(R u84 Z947 84),Z5200,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1966,(R Z5574 u93 93),Z1966,Z1966⟩,⟨Z2913,Z6188,Z2913,Z2913⟩⟩,⟨⟨(R u65 Z428 65),Z4742,Z7459,(R u65 Z428 65)⟩,⟨(R u71 Z1165 71),(R Z5306 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2213 u44 44),(R (R Z5652 u96 96) u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u108 Z3117 108),Z6408,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z573,Z4866,(R Z7760 u28 28),Z573⟩,⟨Z1392,(R Z5396 u127 127),Z1392,Z1392⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5805,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3493,Z6594,Z3493,Z3493⟩⟩,⟨⟨Z770,(R (R Z4966 u93 93) u96 96),Z770,Z770⟩,⟨Z1732,Z5492,Z1732,Z1732⟩,⟨Z2677,Z5978,Z2677,Z2677⟩,⟨Z3760,Z6816,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4382 u93 93),Z7224,(R u65 Z68 65)⟩,⟨(R u84 Z1009 84),(R Z5228 u93 93),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z2044,(R Z5602 u96 96),Z2044,Z2044⟩,⟨(R u57 Z2947 57),Z6248,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z467,Z4784,Z7538,Z467⟩,⟨(R u84 Z1215 84),(R Z5323 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 (R u100 Z2283 100) 108),Z5745,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6452,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z593,Z4889,Z7789,Z593⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5420 u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u57 Z2512 57),(R Z5828 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,Z6664,Z3572,Z3572⟩⟩,⟨⟨(R u1 Z817 1),(R Z4985 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,(R (R Z5512 u93 93) u96 96),Z1756,Z1756⟩,⟨(R u84 Z2705 84),Z6012,(R u84 Z2705 84),(R u84 Z2705 84)⟩,⟨Z3820,Z6933,Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z293,(R Z4462 u96 96),Z7285,Z293⟩,⟨Z1041,(R (R Z5246 u96 96) u127 127),Z1041,Z1041⟩,⟨(R u57 Z2093 57),(R Z5620 u96 96),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2963 121),Z6304,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z489,Z4806,(R Z7615 u99 99),Z489⟩,⟨(R Z1282 u93 93),(R Z5342 u96 96),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u126 Z2377 126),Z5766,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3327,Z6504,Z3327,Z3327⟩⟩,⟨⟨Z653,Z4926,Z653,Z653⟩,⟨(R (R Z1574 u15 15) u23 23),(R Z5437 u96 96),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨(R Z2584 u58 58),Z5850,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3642,(R Z6738 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z873,(R Z5020 u127 127),Z873,Z873⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5539 u93 93),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u126 Z2816 126),(R Z6062 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3861,Z7007,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u8 (R u7 Z340 7) 8),(R Z4646 u127 127),(R Z7416 u99 99),(R u8 (R u7 Z340 7) 8)⟩,⟨(R u30 Z1084 30),(R Z5284 u127 127),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5636 u96 96),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3034 57),Z6344,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z535,(R Z4830 u96 96),(R Z7695 u28 28),Z535⟩,⟨Z1355,Z5375,Z1355,Z1355⟩,⟨(R (R Z2425 u15 15) u39 39),(R Z5788 u127 127),(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨Z3427,(R (R Z6544 u28 28) u99 99),Z3427,Z3427⟩⟩,⟨⟨(R Z702 u94 94),Z4947,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1663 1),Z5470,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,Z5866,Z2632,Z2632⟩,⟨Z3719,Z6763,Z3719,Z3719⟩⟩,⟨⟨(R u84 Z903 84),Z5045,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z5557 u93 93),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6128,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z3998 u96 96),Z7080,(R Z3998 u96 96),(R Z3998 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4046 u127 127),Z7102,(R u1 Z15 1)⟩,⟨Z908,(R Z5051 u117 117),Z908,Z908⟩,⟨Z1925,(R (R Z5562 u93 93) u117 117),Z1925,Z1925⟩,⟨Z2897,(R Z6142 u99 99),Z2897,Z2897⟩⟩,⟨⟨Z387,(R Z4670 u127 127),(R Z7434 u28 28),Z387⟩,⟨Z1108,Z5289,Z1108,Z1108⟩,⟨(R u108 Z2166 108),(R Z5641 u96 96),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u121 Z3059 121),Z6360,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z544,(R Z4835 u96 96),(R Z7738 u28 28),Z544⟩,⟨(R Z1363 u28 28),Z5380,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2438,Z5793,Z2438,Z2438⟩,⟨Z3439,(R Z6560 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z739 71),(R Z4952 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1694 65),Z5475,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2657,(R (R Z5871 u117 117) u127 127),Z2657,Z2657⟩,⟨Z3737,(R Z6783 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4306,Z7165,(R u1 Z39 1)⟩,⟨(R u84 Z997 84),(R Z5207 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1974,(R Z5579 u93 93),Z1974,Z1974⟩,⟨Z2925,Z6200,Z2925,Z2925⟩⟩,⟨⟨Z441,Z4748,(R Z7491 u28 28),Z441⟩,⟨(R u71 Z1174 71),(R Z5311 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2222 108),(R Z5721 u117 117),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u126 Z3198 126),(R Z6422 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u108 Z579 108),Z4874,(R Z7768 u28 28),(R u108 Z579 108)⟩,⟨(R u84 Z1428 84),Z5403,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2489,(R Z5810 u127 127),Z2489,Z2489⟩,⟨Z3501,Z6612,Z3501,Z3501⟩⟩,⟨⟨Z777,(R Z4972 u93 93),Z777,Z777⟩,⟨(R u100 Z1740 100),(R Z5498 u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2693,Z5988,Z2693,Z2693⟩,⟨Z3778,(R Z6843 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4414 u93 93),(R Z7248 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1014 84),(R Z5233 u93 93),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u100 Z2061 100),(R Z5608 u96 96),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z2952 121),Z6264,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z477,Z4792,(R (R Z7590 u28 28) u99 99),Z477⟩,⟨(R u57 Z1242 57),(R Z5330 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2291 108),Z5750,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R (R Z3315 u96 96) u127 127),Z6472,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨(R (R Z623 u5 5) u15 15),(R Z4894 u117 117),(R Z7822 u99 99),(R (R Z623 u5 5) u15 15)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5425 u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u121 Z2535 121),(R (R Z5834 u117 117) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3602,Z6684,Z3602,Z3602⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4990 u96 96) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1787 u3 3) u36 36) u39 39),(R (R (R Z5517 u93 93) u96 96) u117 117),(R (R (R Z1787 u3 3) u36 36) u39 39),(R (R (R Z1787 u3 3) u36 36) u39 39)⟩,⟨(R u100 (R u84 Z2711 84) 100),Z6026,(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩,⟨Z3829,(R Z6964 u99 99),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4570,(R Z7360 u28 28),(R u71 Z328 71)⟩,⟨Z1050,Z5268,Z1050,Z1050⟩,⟨(R u121 Z2112 121),(R Z5625 u96 96),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6314,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z503,(R Z4818 u93 93),Z7630,Z503⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5347 u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2388 126),Z5776,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3341,Z6516,Z3341,Z3341⟩⟩,⟨⟨(R u30 Z666 30),(R Z4933 u117 117),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R Z5442 u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨Z2610,Z5855,Z2610,Z2610⟩,⟨Z3651,Z6746,Z3651,Z3651⟩⟩,⟨⟨(R Z887 u20 20),Z5026,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1876,(R Z5545 u93 93),Z1876,Z1876⟩,⟨Z2827,Z6084,Z2827,Z2827⟩,⟨Z3868,Z7044,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4086,(R Z7128 u28 28),(R u65 Z22 65)⟩,⟨Z917,(R Z5055 u127 127),Z917,Z917⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5566 u93 93),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2903 u64 64),Z6164,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4714 u117 117),(R (R Z7446 u28 28) u99 99),(R u1 Z402 1)⟩,⟨(R Z1124 u94 94),(R Z5297 u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2187,(R Z5645 u96 96),Z2187,Z2187⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6380,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z548,(R Z4855 u117 117),(R Z7743 u28 28),Z548⟩,⟨Z1367,Z5384,Z1367,Z1367⟩,⟨(R Z2450 u127 127),Z5797,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3446,(R Z6568 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z746 71),Z4957,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1706 u99 99),Z5479,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2663 u99 99),Z5960,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3753,Z6790,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4330,(R Z7195 u99 99),(R u1 Z45 1)⟩,⟨(R u84 Z1001 84),(R Z5218 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2012 71),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2929,Z6216,Z2929,Z2929⟩⟩,⟨⟨Z454,(R Z4770 u93 93),Z7520,Z454⟩,⟨(R u8 Z1196 8),Z5316,(R u8 Z1196 8),(R u8 Z1196 8)⟩,⟨(R u108 Z2272 108),Z5736,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u126 Z3204 126),Z6432,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z584,(R Z4882 u127 127),Z7774,Z584⟩,⟨(R u84 Z1440 84),(R Z5408 u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u108 Z2497 108),Z5817,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3517,(R Z6636 u99 99),Z3517,Z3517⟩⟩,⟨⟨(R (R Z805 u72 72) u96 96),(R Z4977 u93 93),(R (R Z805 u72 72) u96 96),(R (R Z805 u72 72) u96 96)⟩,⟨(R u100 Z1749 100),(R Z5502 u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u100 Z2698 100),Z5996,(R u100 Z2698 100),(R u100 Z2698 100)⟩,⟨Z3789,Z6851,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),(R Z4434 u96 96),(R Z7254 u28 28),(R (R (R Z165 u3 3) u20 20) u36 36)⟩,⟨(R u84 Z1018 84),(R Z5238 u96 96),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2070,(R (R Z5613 u96 96) u117 117),Z2070,Z2070⟩,⟨(R u121 Z2956 121),Z6284,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z482,Z4796,(R Z7595 u28 28),Z482⟩,⟨(R u57 Z1253 57),(R Z5334 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5754,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3320,Z6488,Z3320,Z3320⟩⟩,⟨⟨Z632,(R Z4899 u117 117),(R Z7831 u99 99),Z632⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5429 u93 93),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 Z2548 121),Z5840,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3613,Z6704,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z849 65),Z5009,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z5532 u93 93),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6040,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3837,(R Z6992 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4602,Z7402,(R u71 Z332 71)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z5275,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨(R u121 Z2121 121),(R Z5629 u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3021 57),(R Z6322 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R (R Z4822 u93 93) u117 117),(R Z7650 u28 28),(R (R Z519 u3 3) u15 15)⟩,⟨(R Z1336 u94 94),(R (R Z5351 u96 96) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u126 Z2394 126),Z5781,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3412,Z6528,Z3412,Z3412⟩⟩,⟨⟨Z687,(R Z4938 u93 93),Z687,Z687⟩,⟨(R (R Z1605 u93 93) u127 127),Z5459,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2616,(R (R Z5859 u117 117) u127 127),Z2616,Z2616⟩,⟨Z3708,Z6751,Z3708,Z3708⟩⟩,⟨⟨(R u84 Z892 84),Z5037,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1895 u5 5) u39 39),(R Z5549 u93 93),(R (R Z1895 u5 5) u39 39),(R (R Z1895 u5 5) u39 39)⟩,⟨Z2857,Z6104,Z2857,Z2857⟩,⟨Z3882,Z7069,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4226,Z7137,(R u65 Z27 65)⟩,⟨(R (R Z941 u3 3) u20 20),(R Z5195 u96 96),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1960,(R (R Z5571 u93 93) u127 127),Z1960,Z1960⟩,⟨Z2910,Z6174,Z2910,Z2910⟩⟩,⟨⟨(R u65 Z422 65),Z4736,(R Z7452 u28 28),(R u65 Z422 65)⟩,⟨(R u71 Z1158 71),(R Z5303 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2207,(R (R (R Z5649 u96 96) u117 117) u127 127),Z2207,Z2207⟩,⟨(R u108 Z3103 108),Z6400,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4863,(R (R Z7753 u28 28) u99 99),(R (R Z570 u28 28) u44 44)⟩,⟨Z1389,Z5390,Z1389,Z1389⟩,⟨Z2454,(R Z5801 u127 127),Z2454,Z2454⟩,⟨Z3488,Z6580,Z3488,Z3488⟩⟩,⟨⟨Z754,(R Z4962 u117 117),Z754,Z754⟩,⟨Z1729,(R Z5487 u127 127),Z1729,Z1729⟩,⟨Z2667,Z5970,Z2667,Z2667⟩,⟨Z3757,(R Z6808 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4362,(R Z7205 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z1006 84),(R Z5225 u93 93),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u71 Z2023 71),(R Z5598 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2941 57),Z6236,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z461,Z4779,(R Z7532 u99 99),Z461⟩,⟨(R (R Z1204 u20 20) u23 23),Z5320,(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z5741,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3231,Z6446,Z3231,Z3231⟩⟩,⟨⟨(R u108 Z590 108),Z4886,(R Z7780 u99 99),(R u108 Z590 108)⟩,⟨(R u30 Z1455 30),Z5415,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2504,(R Z5822 u127 127),Z2504,Z2504⟩,⟨Z3545,(R Z6650 u99 99),Z3545,Z3545⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z4982 u96 96),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u100 Z1753 100),(R Z5508 u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u100 (R u84 Z2702 84) 100),Z6006,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩,⟨Z3803,(R Z6867 u99 99),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z4450 u96 96),(R Z7273 u99 99),(R Z272 u5 5)⟩,⟨(R u84 Z1022 84),(R (R Z5243 u96 96) u117 117),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u57 Z2086 57),(R Z5617 u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2960 121),Z6296,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z486,(R Z4800 u96 96),Z7603,Z486⟩,⟨(R u121 Z1271 121),(R Z5338 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2344,Z5758,Z2344,Z2344⟩,⟨Z3324,Z6498,Z3324,Z3324⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z4922,Z7852,(R (R Z650 u69 69) u93 93)⟩,⟨Z1557,(R Z5434 u96 96),Z1557,Z1557⟩,⟨Z2576,(R Z5846 u127 127),Z2576,Z2576⟩,⟨Z3632,Z6712,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z856 65),(R Z5017 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5536 u93 93),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u126 Z2812 126),Z6056,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3858,(R Z6999 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u8 (R u7 Z337 7) 8),Z4622,Z7409,(R u8 (R u7 Z337 7) 8)⟩,⟨Z1079,Z5280,Z1079,Z1079⟩,⟨(R u121 Z2128 121),(R Z5633 u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3031 57),Z6332,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z529,(R Z4827 u96 96),(R Z7688 u28 28),Z529⟩,⟨(R Z1340 u94 94),Z5368,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2407,(R (R Z5785 u117 117) u127 127),Z2407,Z2407⟩,⟨Z3422,(R Z6536 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z696,Z4943,Z696,Z696⟩,⟨(R u30 Z1620 30),Z5467,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2623,(R Z5863 u117 117),Z2623,Z2623⟩,⟨Z3715,Z6756,Z3715,Z3715⟩⟩,⟨⟨Z899,Z5042,Z899,Z899⟩,⟨Z1902,(R Z5553 u93 93),Z1902,Z1902⟩,⟨(R Z2874 u117 117),Z6114,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z3986,(R Z7075 u99 99),Z3986,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4274,Z7143,(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z948 84),Z5201,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1969,(R Z5575 u93 93),Z1969,Z1969⟩,⟨Z2914,Z6190,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z430 65),Z4744,Z7460,(R u65 Z430 65)⟩,⟨(R u71 Z1167 71),(R Z5307 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2214 u44 44),Z5708,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3119,(R Z6410 u28 28),Z3119,Z3119⟩⟩,⟨⟨Z574,(R Z4867 u127 127),(R Z7761 u28 28),Z574⟩,⟨Z1393,Z5397,Z1393,Z1393⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z5806 u127 127),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3495,Z6596,Z3495,Z3495⟩⟩,⟨⟨Z771,(R Z4968 u93 93),Z771,Z771⟩,⟨(R Z1734 u36 36),(R Z5493 u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2689 u20 20) u36 36),Z5980,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨Z3762,(R Z6829 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4386 u93 93),Z7225,(R u65 Z69 65)⟩,⟨(R u84 Z1010 84),(R Z5229 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u8 Z2045 8),(R Z5603 u96 96),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6250,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z469,(R Z4785 u93 93),(R Z7568 u28 28),Z469⟩,⟨(R u84 Z1221 84),Z5324,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2284 108),(R Z5746 u127 127),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R Z3237 u61 61),(R Z6456 u28 28),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z599,(R Z4890 u117 117),Z7790,Z599⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5421 u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u57 Z2516 57),Z5829,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3574,Z6668,Z3574,Z3574⟩⟩,⟨⟨(R u1 Z823 1),(R Z4986 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1757,(R (R Z5513 u93 93) u96 96),Z1757,Z1757⟩,⟨(R u84 Z2707 84),Z6018,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3821,Z6941,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4466 u96 96) u127 127),Z7286,(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1044 u5 5) u23 23),Z5260,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u57 Z2095 57),(R (R Z5621 u96 96) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2964 121),Z6306,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z490,Z4810,(R Z7616 u99 99),Z490⟩,⟨Z1288,(R Z5343 u96 96),Z1288,Z1288⟩,⟨(R u126 Z2380 126),Z5769,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3333,(R Z6506 u99 99),Z3333,Z3333⟩⟩,⟨⟨Z654,Z4927,Z654,Z654⟩,⟨(R (R Z1577 u15 15) u23 23),(R Z5438 u96 96),(R (R Z1577 u15 15) u23 23),(R (R Z1577 u15 15) u23 23)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5851 u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3644,Z6739,Z3644,Z3644⟩⟩,⟨⟨Z882,Z5022,Z882,Z882⟩,⟨(R u100 Z1863 100),(R Z5540 u93 93),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u126 Z2818 126),(R Z6064 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3862,Z7008,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u8 (R u7 Z341 7) 8),Z4650,Z7418,(R u8 (R u7 Z341 7) 8)⟩,⟨(R u30 Z1087 30),Z5285,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5637 u96 96) u127 127),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3046 121),Z6348,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z538,(R Z4831 u96 96),Z7704,Z538⟩,⟨Z1358,Z5376,Z1358,Z1358⟩,⟨(R (R Z2427 u15 15) u39 39),Z5789,(R (R Z2427 u15 15) u39 39),(R (R Z2427 u15 15) u39 39)⟩,⟨Z3428,(R Z6548 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z703 u94 94),(R Z4948 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1666 1),Z5471,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2634,(R Z5867 u127 127),Z2634,Z2634⟩,⟨Z3722,Z6764,Z3722,Z3722⟩⟩,⟨⟨(R u84 Z904 84),(R Z5047 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1921 u69 69) u117 117),(R (R Z5558 u93 93) u127 127),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z2878,(R Z6130 u28 28),Z2878,Z2878⟩,⟨Z4010,Z7090,Z4010,Z4010⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4062,Z7104,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z909,(R Z5052 u117 117),Z909,Z909⟩,⟨Z1928,(R Z5563 u93 93),Z1928,Z1928⟩,⟨(R (R Z2899 u54 54) u64 64),Z6150,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4686,Z7439,(R u1 Z389 1)⟩,⟨Z1114,Z5290,Z1114,Z1114⟩,⟨Z2171,(R (R Z5642 u96 96) u127 127),Z2171,Z2171⟩,⟨(R u121 Z3060 121),(R Z6362 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z545,(R Z4836 u96 96),(R Z7739 u28 28),Z545⟩,⟨(R Z1364 u28 28),(R Z5381 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2440,Z5794,Z2440,Z2440⟩,⟨Z3441,(R Z6562 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z740 71),(R Z4953 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1695 65),Z5476,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2660 u99 99),(R Z5872 u127 127),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3738,Z6784,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4310 u127 127),Z7166,(R u1 Z41 1)⟩,⟨(R u84 Z998 84),(R Z5208 u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1975,(R (R Z5580 u93 93) u127 127),Z1975,Z1975⟩,⟨Z2926,Z6204,Z2926,Z2926⟩⟩,⟨⟨Z443,Z4749,Z7492,Z443⟩,⟨(R u71 Z1175 71),(R Z5312 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2225 108),Z5722,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u126 Z3200 126),(R Z6424 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z580,(R Z4875 u127 127),(R Z7769 u99 99),Z580⟩,⟨(R u84 Z1429 84),Z5405,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 Z2491 108),(R Z5812 u117 117),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3503,Z6622,Z3503,Z3503⟩⟩,⟨⟨Z785,(R Z4973 u93 93),Z785,Z785⟩,⟨(R u100 Z1741 100),(R Z5499 u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2694,(R Z5990 u28 28),Z2694,Z2694⟩,⟨Z3780,(R Z6845 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4418 u93 93) u127 127),(R Z7249 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1015 84),(R (R Z5234 u93 93) u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u100 Z2062 100),(R Z5610 u96 96),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u121 Z2953 121),(R Z6268 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z478,Z4793,(R Z7591 u28 28),Z478⟩,⟨(R u57 Z1248 57),(R Z5331 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2295,(R Z5751 u127 127),Z2295,Z2295⟩,⟨Z3317,Z6476,Z3317,Z3317⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),Z4895,(R Z7824 u99 99),(R (R Z625 u5 5) u15 15)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5426 u93 93),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u121 Z2541 121),(R Z5836 u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3608,Z6686,Z3608,Z3608⟩⟩,⟨⟨(R u65 Z843 65),Z5003,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1788 u3 3) u36 36) u39 39),(R (R Z5518 u93 93) u96 96),(R (R (R Z1788 u3 3) u36 36) u39 39),(R (R (R Z1788 u3 3) u36 36) u39 39)⟩,⟨(R u100 (R u84 Z2712 84) 100),Z6028,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩,⟨Z3830,Z6968,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 Z329 71),Z4582,Z7365,(R u71 Z329 71)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5270,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u121 Z2115 121),(R Z5626 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,Z6316,Z3018,Z3018⟩⟩,⟨⟨Z509,(R Z4819 u93 93),Z7631,Z509⟩,⟨Z1317,(R (R Z5348 u96 96) u117 117),Z1317,Z1317⟩,⟨(R u126 Z2390 126),Z5777,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3351,Z6522,Z3351,Z3351⟩⟩,⟨⟨Z679,Z4934,Z679,Z679⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),Z5454,(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨Z2611,(R Z5856 u127 127),Z2611,Z2611⟩,⟨Z3663,Z6747,Z3663,Z3663⟩⟩,⟨⟨(R Z888 u20 20),(R Z5028 u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1879,(R Z5546 u93 93),Z1879,Z1879⟩,⟨Z2830,Z6092,Z2830,Z2830⟩,⟨Z3875,Z7048,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4094,(R Z7132 u28 28),(R u65 Z23 65)⟩,⟨Z932,(R Z5056 u127 127),Z932,Z932⟩,⟨Z1954,(R Z5567 u93 93),Z1954,Z1954⟩,⟨(R (R Z2904 u54 54) u64 64),Z6166,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4722,(R Z7448 u28 28),(R u65 Z415 65)⟩,⟨(R Z1126 u94 94),Z5298,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2189,(R (R Z5646 u96 96) u127 127),Z2189,Z2189⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6392,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z551,Z4857,(R (R Z7749 u28 28) u99 99),Z551⟩,⟨Z1372,Z5385,Z1372,Z1372⟩,⟨(R Z2451 u127 127),(R Z5798 u117 117),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3447,Z6572,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z748 71),Z4959,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,(R Z5480 u127 127),Z1712,Z1712⟩,⟨(R Z2664 u99 99),Z5962,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3754,Z6791,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4334,Z7197,(R u65 Z62 65)⟩,⟨(R u84 Z1002 84),(R Z5221 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2013 71),(R Z5584 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2930,Z6224,Z2930,Z2930⟩⟩,⟨⟨Z455,(R Z4771 u96 96),(R Z7522 u28 28),Z455⟩,⟨Z1197,Z5317,Z1197,Z1197⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z5737 u127 127),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u126 Z3205 126),Z6440,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u108 Z585 108),Z4883,Z7775,(R u108 Z585 108)⟩,⟨(R Z1443 u96 96),Z5409,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u108 Z2498 108),Z5818,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3519,(R Z6644 u99 99),Z3519,Z3519⟩⟩,⟨⟨(R Z806 u72 72),(R (R Z4978 u93 93) u127 127),(R Z806 u72 72),(R Z806 u72 72)⟩,⟨(R u100 Z1750 100),(R Z5503 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u84 Z2699 84),Z5998,(R u84 Z2699 84),(R u84 Z2699 84)⟩,⟨Z3793,Z6853,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4438 u96 96),(R Z7255 u28 28),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1019 84),(R Z5240 u96 96),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u100 Z2073 100),(R Z5614 u96 96),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u121 Z2957 121),Z6288,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z483,Z4797,(R Z7596 u28 28),Z483⟩,⟨Z1256,(R Z5335 u93 93),Z1256,Z1256⟩,⟨(R (R Z2318 u46 46) u61 61),Z5755,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3321,Z6492,Z3321,Z3321⟩⟩,⟨⟨Z638,Z4901,(R Z7832 u99 99),Z638⟩,⟨(R u30 Z1521 30),(R (R Z5430 u93 93) u127 127),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R Z2556 u117 117),Z5841,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3618,Z6706,Z3618,Z3618⟩⟩,⟨⟨(R u65 Z851 65),Z5010,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5533 u93 93),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6044,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3840,(R Z6993 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R (R u71 (R Z333 u69 69) 71) u72 72),Z4610,Z7403,(R (R u71 (R Z333 u69 69) 71) u72 72)⟩,⟨Z1076,Z5277,Z1076,Z1076⟩,⟨(R u121 Z2123 121),(R Z5630 u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3022 57),(R Z6324 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z520,(R Z4823 u93 93),Z7652,Z520⟩,⟨(R Z1337 u94 94),Z5363,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2401,(R Z5782 u127 127),Z2401,Z2401⟩,⟨Z3413,Z6530,Z3413,Z3413⟩⟩,⟨⟨Z689,(R Z4939 u96 96),Z689,Z689⟩,⟨(R u30 Z1608 30),(R Z5460 u117 117),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2617,Z5860,Z2617,Z2617⟩,⟨Z3710,Z6753,Z3710,Z3710⟩⟩,⟨⟨(R u84 Z894 84),(R Z5038 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1897 u5 5) u39 39),(R (R Z5550 u93 93) u127 127),(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨Z2858,Z6108,Z2858,Z2858⟩,⟨Z3883,(R Z7072 u28 28),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4246,(R Z7138 u99 99),(R u65 Z31 65)⟩,⟨(R (R (R Z942 u3 3) u20 20) u23 23),Z5198,(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1963,(R Z5572 u93 93),Z1963,Z1963⟩,⟨Z2911,Z6176,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z424 65),(R Z4737 u93 93),Z7453,(R u65 Z424 65)⟩,⟨(R u71 Z1161 71),Z5304,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2210 u44 44),(R Z5650 u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u108 Z3107 108),Z6404,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4864 u117 117),(R Z7754 u28 28),(R (R Z571 u28 28) u44 44)⟩,⟨Z1390,Z5392,Z1390,Z1390⟩,⟨Z2463,Z5802,Z2463,Z2463⟩,⟨Z3489,Z6584,Z3489,Z3489⟩⟩,⟨⟨Z758,Z4963,Z758,Z758⟩,⟨Z1730,Z5488,Z1730,Z1730⟩,⟨Z2668,Z5972,Z2668,Z2668⟩,⟨Z3758,(R Z6811 u99 99),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4366 u127 127),(R Z7217 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z1007 84),(R Z5226 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z2024 u99 99),(R Z5599 u96 96),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 Z2945 57),Z6240,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z462,(R Z4780 u117 117),Z7534,Z462⟩,⟨(R u84 Z1209 84),Z5321,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 Z2280 108),(R Z5743 u117 117),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6448,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z591 108),Z4887,Z7784,(R u108 Z591 108)⟩,⟨Z1461,(R Z5416 u127 127),Z1461,Z1461⟩,⟨Z2507,Z5825,Z2507,Z2507⟩,⟨Z3555,(R Z6652 u99 99),Z3555,Z3555⟩⟩,⟨⟨Z811,(R Z4983 u96 96),Z811,Z811⟩,⟨(R u100 Z1754 100),(R (R Z5510 u93 93) u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2703,Z6008,Z2703,Z2703⟩,⟨Z3805,(R Z6868 u99 99),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z290,(R (R Z4454 u96 96) u117 117),(R Z7276 u99 99),Z290⟩,⟨Z1023,(R Z5244 u96 96),Z1023,Z1023⟩,⟨(R u57 Z2089 57),(R Z5618 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2961 121),Z6298,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z487,Z4802,Z7604,Z487⟩,⟨(R u121 Z1276 121),(R (R Z5339 u93 93) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2345,Z5759,Z2345,Z2345⟩,⟨Z3325,Z6500,Z3325,Z3325⟩⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R Z4923 u93 93),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1560,(R Z5435 u96 96),Z1560,Z1560⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5848 u117 117),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3633,Z6735,Z3633,Z3633⟩⟩,⟨⟨Z859,Z5018,Z859,Z859⟩,⟨(R u100 Z1860 100),(R Z5537 u93 93),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u126 Z2813 126),Z6058,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3859,Z7001,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u8 (R u7 Z338 7) 8),Z4630,Z7412,(R u8 (R u7 Z338 7) 8)⟩,⟨(R u30 Z1081 30),(R Z5281 u117 117),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2136,(R (R Z5634 u96 96) u117 117),Z2136,Z2136⟩,⟨(R u57 Z3032 57),Z6340,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z531,(R Z4828 u96 96),(R Z7689 u28 28),Z531⟩,⟨Z1341,Z5370,Z1341,Z1341⟩,⟨Z2413,Z5786,Z2413,Z2413⟩,⟨Z3424,(R Z6538 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z699 u94 94),Z4945,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5468,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2626,(R Z5864 u117 117),Z2626,Z2626⟩,⟨Z3716,Z6761,Z3716,Z3716⟩⟩,⟨⟨(R u84 Z901 84),(R Z5043 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1908,(R (R Z5555 u93 93) u117 117),Z1908,Z1908⟩,⟨(R (R Z2875 u117 117) u127 127),Z6118,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z3990,Z7077,Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z4278,Z7147,Z35⟩,⟨(R u84 Z950 84),Z5203,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1971,(R (R Z5576 u93 93) u127 127),Z1971,Z1971⟩,⟨Z2920,Z6192,Z2920,Z2920⟩⟩,⟨⟨(R u65 Z431 65),Z4745,Z7463,(R u65 Z431 65)⟩,⟨(R u71 Z1169 71),(R Z5308 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2215,Z5712,Z2215,Z2215⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6412 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u108 Z576 108),Z4868,(R Z7762 u28 28),(R u108 Z576 108)⟩,⟨(R u84 Z1422 84),Z5398,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 Z2485 108),(R Z5807 u117 117),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3496,Z6598,Z3496,Z3496⟩⟩,⟨⟨Z774,(R Z4969 u93 93),Z774,Z774⟩,⟨(R Z1735 u36 36),Z5494,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2690 u20 20) u36 36),Z5982,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,⟨Z3763,(R Z6839 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4390 u93 93),(R Z7238 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z1011 84),(R Z5230 u93 93),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u8 Z2050 8),(R (R Z5604 u96 96) u117 117),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u121 Z2949 121),Z6252,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z472,(R Z4786 u96 96),(R Z7578 u28 28),Z472⟩,⟨(R (R Z1232 u72 72) u96 96),(R Z5326 u127 127),(R (R Z1232 u72 72) u96 96),(R (R Z1232 u72 72) u96 96)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z5747 u117 117),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u126 Z3301 126),Z6460,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z609,Z4891,Z7795,Z609⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5422 u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u57 Z2518 57),(R Z5831 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3575,Z6672,Z3575,Z3575⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4987 u96 96) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1758,(R (R Z5514 u93 93) u96 96),Z1758,Z1758⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6020,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩,⟨Z3823,(R Z6949 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z4546,Z7292,(R (R Z295 u69 69) u72 72)⟩,⟨(R (R Z1046 u5 5) u23 23),Z5263,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u57 Z2097 57),(R Z5622 u96 96),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6308,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z492,(R Z4812 u127 127),Z7621,Z492⟩,⟨(R u30 Z1293 30),(R Z5344 u96 96),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u126 Z2382 126),Z5772,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3335,(R Z6508 u99 99),Z3335,Z3335⟩⟩,⟨⟨Z657,Z4928,Z657,Z657⟩,⟨(R (R Z1578 u15 15) u23 23),(R (R Z5439 u96 96) u117 117),(R (R Z1578 u15 15) u23 23),(R (R Z1578 u15 15) u23 23)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5852 u127 127),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3645,(R Z6741 u99 99),Z3645,Z3645⟩⟩,⟨⟨Z884,Z5023,Z884,Z884⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z5541 u93 93) u127 127),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R Z2821 u117 117),Z6068,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3863,Z7040,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u8 (R u7 Z342 7) 8),Z4654,Z7420,(R u8 (R u7 Z342 7) 8)⟩,⟨Z1088,Z5286,Z1088,Z1088⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5638 u96 96),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u121 Z3047 121),Z6352,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z540,(R Z4832 u96 96),(R Z7733 u28 28),Z540⟩,⟨Z1360,Z5377,Z1360,Z1360⟩,⟨Z2429,Z5790,Z2429,Z2429⟩,⟨Z3433,(R Z6550 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R Z704 u94 94),Z4949,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u1 Z1668 1),(R Z5472 u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2635,(R Z5868 u127 127),Z2635,Z2635⟩,⟨Z3724,(R Z6769 u28 28),Z3724,Z3724⟩⟩,⟨⟨(R u84 Z905 84),Z5048,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5559 u93 93),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2884,(R Z6132 u28 28),Z2884,Z2884⟩,⟨Z4014,(R Z7097 u28 28),Z4014,Z4014⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4066 u93 93),(R Z7118 u28 28),(R u65 Z19 65)⟩,⟨Z910,(R (R Z5053 u117 117) u127 127),Z910,Z910⟩,⟨Z1931,(R Z5564 u93 93),Z1931,Z1931⟩,⟨(R (R Z2900 u54 54) u64 64),Z6160,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4702,(R Z7444 u28 28),(R u1 Z392 1)⟩,⟨Z1118,(R Z5291 u127 127),Z1118,Z1118⟩,⟨(R u108 Z2175 108),(R (R Z5643 u96 96) u117 117),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3069 u127 127),(R Z6364 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z546,(R (R Z4837 u96 96) u127 127),(R Z7740 u28 28),Z546⟩,⟨(R Z1365 u28 28),Z5382,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2448 u127 127),(R Z5795 u127 127),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3443,(R Z6564 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z742 71),Z4955,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),(R Z5477 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2661,Z5956,Z2661,Z2661⟩,⟨Z3739,Z6785,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4314 u93 93),Z7189,(R u1 Z43 1)⟩,⟨(R u84 Z999 84),(R Z5209 u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1976,(R (R Z5581 u93 93) u117 117),Z1976,Z1976⟩,⟨Z2927,(R Z6208 u99 99),Z2927,Z2927⟩⟩,⟨⟨Z452,(R Z4750 u127 127),Z7510,Z452⟩,⟨Z1177,(R Z5313 u93 93),Z1177,Z1177⟩,⟨(R Z2241 u99 99),Z5723,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u126 Z3201 126),Z6428,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u108 Z581 108),Z4876,Z7771,(R u108 Z581 108)⟩,⟨(R u84 Z1434 84),Z5406,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u108 Z2493 108),(R Z5815 u127 127),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3505,(R Z6632 u99 99),Z3505,Z3505⟩⟩,⟨⟨Z788,(R (R Z4975 u93 93) u117 117),Z788,Z788⟩,⟨Z1744,Z5500,Z1744,Z1744⟩,⟨(R u100 Z2695 100),(R Z5992 u28 28),(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3782,(R Z6846 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4426 u96 96),(R (R Z7250 u28 28) u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1016 84),(R Z5236 u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u100 Z2067 100),(R Z5611 u96 96),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2954 121),Z6272,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z479,Z4794,(R Z7592 u28 28),Z479⟩,⟨(R u57 Z1250 57),(R Z5332 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2308,(R Z5752 u127 127),Z2308,Z2308⟩,⟨Z3318,Z6484,Z3318,Z3318⟩⟩,⟨⟨Z626,(R Z4897 u127 127),(R Z7826 u99 99),Z626⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5427 u93 93) u117 117),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u121 Z2542 121),(R Z5837 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3609,Z6688,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z845 65),Z5006,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1789 u3 3) u36 36),(R (R Z5519 u93 93) u96 96),(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨Z2732,Z6032,Z2732,Z2732⟩,⟨Z3833,Z6980,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4586 u127 127),(R Z7381 u99 99),(R u71 Z330 71)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z5271,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨(R u121 Z2117 121),(R Z5627 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3019 57),Z6318,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z4820 u93 93),Z7641,(R (R Z514 u3 3) u15 15)⟩,⟨Z1322,(R Z5349 u96 96),Z1322,Z1322⟩,⟨(R u126 Z2391 126),(R Z5779 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3352,Z6524,Z3352,Z3352⟩⟩,⟨⟨Z680,Z4935,Z680,Z680⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),Z5455,(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨Z2612,(R Z5857 u117 117),Z2612,Z2612⟩,⟨Z3672,Z6749,Z3672,Z3672⟩⟩,⟨⟨(R Z890 u20 20),Z5031,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1888,(R (R Z5547 u93 93) u117 117),Z1888,Z1888⟩,⟨Z2836,Z6094,Z2836,Z2836⟩,⟨Z3880,Z7050,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4114,(R Z7134 u28 28),(R u65 Z25 65)⟩,⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z5193,(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1957,(R (R Z5568 u93 93) u117 117),Z1957,Z1957⟩,⟨Z2907,Z6168,Z2907,Z2907⟩⟩,⟨⟨(R u65 Z418 65),(R Z4730 u127 127),(R Z7450 u28 28),(R u65 Z418 65)⟩,⟨(R Z1127 u94 94),Z5301,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2202,(R (R Z5647 u96 96) u117 117),Z2202,Z2202⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6394,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z557,Z4861,(R (R Z7751 u28 28) u99 99),Z557⟩,⟨Z1373,Z5387,Z1373,Z1373⟩,⟨(R Z2452 u127 127),Z5799,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3449,(R Z6574 u99 99),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z749 71),Z4960,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1718,Z5483,Z1718,Z1718⟩,⟨(R Z2665 u99 99),Z5964,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3755,(R Z6796 u28 28),Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4342,Z7199,(R u65 Z63 65)⟩,⟨(R u84 Z1003 84),(R (R Z5222 u93 93) u96 96),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u71 Z2018 71),(R (R Z5585 u93 93) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2939 57),Z6226,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z456,Z4774,(R Z7526 u28 28),Z456⟩,⟨(R u8 Z1198 8),Z5318,(R u8 Z1198 8),(R u8 Z1198 8)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5738,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u126 Z3207 126),Z6442,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u108 Z588 108),Z4884,(R Z7777 u99 99),(R u108 Z588 108)⟩,⟨(R u30 Z1449 30),Z5410,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u108 Z2499 108),Z5820,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3521,(R Z6646 u99 99),Z3521,Z3521⟩⟩,⟨⟨(R (R Z808 u72 72) u96 96),(R Z4980 u96 96),(R (R Z808 u72 72) u96 96),(R (R Z808 u72 72) u96 96)⟩,⟨(R u100 Z1751 100),(R Z5504 u117 117),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u100 Z2700 100),(R Z6002 u99 99),(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3799,Z6854,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z4442 u96 96),(R Z7256 u28 28),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z1020 84),(R Z5241 u96 96),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z2080 u72 72),(R Z5615 u96 96),(R Z2080 u72 72),(R Z2080 u72 72)⟩,⟨(R u121 Z2958 121),Z6292,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z484,(R Z4798 u127 127),Z7597,Z484⟩,⟨(R u121 Z1265 121),(R (R Z5336 u93 93) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2336,Z5756,Z2336,Z2336⟩,⟨Z3322,(R Z6494 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z4903 u127 127),Z7842,(R (R Z646 u69 69) u93 93)⟩,⟨Z1553,(R Z5432 u96 96),Z1553,Z1553⟩,⟨Z2560,(R Z5842 u127 127),Z2560,Z2560⟩,⟨Z3619,Z6708,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z853 65),Z5015,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1857 100),(R Z5534 u93 93),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6048,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3841,(R Z6995 u28 28),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u8 (R u7 Z335 7) 8),Z4614,(R Z7404 u99 99),(R u8 (R u7 Z335 7) 8)⟩,⟨Z1077,Z5278,Z1077,Z1077⟩,⟨(R u121 Z2125 121),(R (R Z5631 u96 96) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3029 57),Z6328,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z522,(R Z4824 u93 93),Z7655,Z522⟩,⟨Z1338,Z5364,Z1338,Z1338⟩,⟨Z2402,(R Z5783 u117 117),Z2402,Z2402⟩,⟨Z3415,Z6532,Z3415,Z3415⟩⟩,⟨⟨Z691,Z4941,Z691,Z691⟩,⟨(R u30 Z1609 30),Z5462,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2619,(R Z5861 u127 127),Z2619,Z2619⟩,⟨Z3712,(R Z6754 u28 28),Z3712,Z3712⟩⟩,⟨⟨Z895,Z5039,Z895,Z895⟩,⟨Z1898,(R Z5551 u93 93),Z1898,Z1898⟩,⟨(R (R Z2872 u117 117) u127 127),Z6110,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z3884,Z7073,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4258 u93 93),Z7140,(R u65 Z32 65)⟩,⟨(R u84 Z945 84),Z5199,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1965,(R (R Z5573 u93 93) u117 117),Z1965,Z1965⟩,⟨Z2912,Z6184,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z427 65),(R Z4738 u96 96),Z7456,(R u65 Z427 65)⟩,⟨(R u71 Z1163 71),Z5305,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2212 u44 44),(R (R Z5651 u96 96) u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3116 108),Z6406,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4865,(R Z7757 u28 28),(R (R Z572 u28 28) u44 44)⟩,⟨Z1391,Z5394,Z1391,Z1391⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5804,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3491,Z6592,Z3491,Z3491⟩⟩,⟨⟨(R u8 Z769 8),(R Z4965 u127 127),(R u8 Z769 8),(R u8 Z769 8)⟩,⟨Z1731,(R Z5490 u117 117),Z1731,Z1731⟩,⟨Z2671,Z5976,Z2671,Z2671⟩,⟨Z3759,Z6815,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4370 u93 93) u96 96),Z7222,(R u65 Z67 65)⟩,⟨(R u84 Z1008 84),(R Z5227 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2030,(R Z5601 u96 96),Z2030,Z2030⟩,⟨(R u57 Z2946 57),Z6244,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z465,Z4782,Z7537,Z465⟩,⟨Z1212,Z5322,Z1212,Z1212⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5744,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6450,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z592 108),(R Z4888 u127 127),Z7788,(R u108 Z592 108)⟩,⟨(R Z1473 u61 61),(R (R Z5418 u93 93) u96 96),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u57 Z2509 57),(R Z5827 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,Z6656,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z814 1),(R Z4984 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,(R (R Z5511 u93 93) u96 96),Z1755,Z1755⟩,⟨(R u100 Z2704 100),Z6010,(R u100 Z2704 100),(R u100 Z2704 100)⟩,⟨Z3806,Z6915,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z292,(R Z4458 u96 96),(R Z7277 u99 99),Z292⟩,⟨Z1032,(R Z5245 u96 96),Z1032,Z1032⟩,⟨(R u57 Z2091 57),(R Z5619 u96 96),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2962 121),Z6300,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z488,Z4803,(R Z7612 u99 99),Z488⟩,⟨(R u121 Z1277 121),(R Z5341 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2346,Z5761,Z2346,Z2346⟩,⟨Z3326,Z6502,Z3326,Z3326⟩⟩,⟨⟨Z652,(R Z4924 u96 96),Z652,Z652⟩,⟨Z1566,(R Z5436 u96 96),Z1566,Z1566⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z5849 u117 117) u127 127),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3641,Z6737,Z3641,Z3641⟩⟩,⟨⟨Z864,Z5019,Z864,Z864⟩,⟨(R u108 (R u100 Z1861 100) 108),(R (R Z5538 u93 93) u117 117),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u126 Z2815 126),Z6060,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3860,Z7006,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u8 (R u7 Z339 7) 8),Z4642,(R Z7413 u28 28),(R u8 (R u7 Z339 7) 8)⟩,⟨Z1082,Z5283,Z1082,Z1082⟩,⟨Z2145,(R Z5635 u96 96),Z2145,Z2145⟩,⟨(R u57 Z3033 57),Z6342,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z532,(R Z4829 u96 96),(R Z7692 u28 28),Z532⟩,⟨Z1352,(R Z5372 u127 127),Z1352,Z1352⟩,⟨(R (R Z2423 u15 15) u39 39),(R Z5787 u127 127),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3425,(R (R Z6542 u28 28) u99 99),Z3425,Z3425⟩⟩,⟨⟨(R Z701 u94 94),Z4946,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1659,(R Z5469 u117 117),Z1659,Z1659⟩,⟨Z2629,(R (R Z5865 u117 117) u127 127),Z2629,Z2629⟩,⟨Z3718,Z6762,Z3718,Z3718⟩⟩,⟨⟨(R u84 Z902 84),Z5044,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1919 u69 69),(R Z5556 u93 93),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2876 u127 127),Z6126,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R Z3994 u93 93),Z7079,(R Z3994 u93 93),(R Z3994 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4286,(R Z7153 u99 99),(R u1 Z37 1)⟩,⟨(R u84 Z952 84),Z5205,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1972,(R (R Z5577 u93 93) u117 117),Z1972,Z1972⟩,⟨Z2923,(R Z6194 u28 28),Z2923,Z2923⟩⟩,⟨⟨Z436,Z4746,(R Z7469 u99 99),Z436⟩,⟨(R u71 Z1171 71),(R (R Z5309 u117 117) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2219 108),Z5717,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u126 Z3195 126),Z6414,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z577,Z4869,(R Z7766 u28 28),Z577⟩,⟨Z1423,Z5400,Z1423,Z1423⟩,⟨(R u108 Z2486 108),Z5808,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3498,Z6600,Z3498,Z3498⟩⟩,⟨⟨(R u8 Z775 8),(R Z4970 u93 93),(R u8 Z775 8),(R u8 Z775 8)⟩,⟨(R Z1736 u36 36),(R Z5495 u117 117),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2691 u20 20) u36 36),Z5984,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨Z3775,(R Z6840 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4394 u93 93),(R Z7241 u99 99),(R u65 Z71 65)⟩,⟨(R u84 Z1012 84),(R (R Z5231 u93 93) u117 117),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u100 Z2057 100),(R Z5605 u96 96),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z2950 121),(R Z6256 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z473,Z4788,(R Z7588 u28 28),Z473⟩,⟨Z1235,(R (R Z5327 u93 93) u96 96),Z1235,Z1235⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z5748 u117 117),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u126 Z3302 126),Z6464,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),Z4892,Z7796,(R (R Z620 u5 5) u15 15)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5423 u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u57 Z2524 57),(R Z5832 u117 117),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3579,Z6680,Z3579,Z3579⟩⟩,⟨⟨(R u1 Z827 1),(R Z4988 u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1763,(R (R Z5515 u93 93) u96 96),Z1763,Z1763⟩,⟨(R u100 Z2709 100),Z6022,(R u100 Z2709 100),(R u100 Z2709 100)⟩,⟨Z3826,Z6957,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z4554,Z7302,(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1047 u5 5) u23 23),Z5265,(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨(R u57 Z2099 57),(R Z5623 u96 96),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6310 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z493,(R (R Z4813 u93 93) u96 96),Z7622,Z493⟩,⟨(R u30 Z1294 30),(R Z5345 u96 96),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u126 Z2384 126),(R Z5773 u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3337,Z6512,Z3337,Z3337⟩⟩,⟨⟨Z663,Z4931,Z663,Z663⟩,⟨(R (R Z1579 u15 15) u23 23),(R Z5440 u96 96),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨Z2607,(R Z5853 u117 117),Z2607,Z2607⟩,⟨Z3647,Z6743,Z3647,Z3647⟩⟩,⟨⟨(R Z885 u20 20),Z5024,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 (R Z1867 u99 99) 100),(R Z5542 u93 93),(R u100 (R Z1867 u99 99) 100),(R u100 (R Z1867 u99 99) 100)⟩,⟨Z2825,(R Z6076 u99 99),Z2825,Z2825⟩,⟨Z3864,Z7042,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u8 (R u7 Z343 7) 8),Z4662,(R Z7424 u28 28),(R u8 (R u7 Z343 7) 8)⟩,⟨Z1103,Z5287,Z1103,Z1103⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5639 u96 96) u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3048 121),Z6356,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z541,(R Z4833 u96 96),(R (R Z7734 u28 28) u99 99),Z541⟩,⟨Z1361,(R Z5378 u117 117),Z1361,Z1361⟩,⟨Z2431,Z5791,Z2431,Z2431⟩,⟨Z3434,(R Z6552 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z733 71),Z4950,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),Z5473,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2646,(R Z5869 u117 117),Z2646,Z2646⟩,⟨Z3733,Z6779,Z3733,Z3733⟩⟩,⟨⟨(R u84 Z906 84),Z5049,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z5560 u93 93),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2885,Z6136,Z2885,Z2885⟩,⟨Z4022,Z7098,Z4022,Z4022⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34536 ok34536)
