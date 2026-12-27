import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s15985 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837769594302578742) (lf 57349) (lf 57349)) (node (lf 14228750533) (lf 972865486348091400) (lf 14228750533) (lf 14228750533)) (lf 16108036326) (lf 105565330604086)) (node (node (lf 48929945346057) (lf 1144026463994478664) (lf 48929945346057) (lf 48929945346057)) (node (lf 7449862223) (lf 8560262110191096102934) (lf 7449862223) (lf 7449862223)) (lf 8523817079) (lf 17046683768)) (node (node (lf 55528894308389) (lf 1080990361923141732) (lf 55528894308389) (lf 55528894308389)) (lf 66526426882073) (lf 3260711) (lf 98960878764072)) (node (node (lf 1107986125593821334) (lf 1130522264463933472) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1585320401457250336) (lf 3408255) (lf 131949449314344))) (node (node (node (lf 581639) (lf 918834386253217846) (lf 581639) (lf 581639)) (node (lf 15436792007) (lf 1044943972181000200) (lf 15436792007) (lf 15436792007)) (lf 876589) (lf 12483067962)) (node (node (lf 50029859676187) (lf 1080983764853276744) (lf 50029859676187) (lf 50029859676187)) (node (lf 6107603027) (lf 972881979022753818) (lf 6107603027) (lf 6107603027)) (lf 2089211) (lf 819738699897421848)) (node (node (lf 7046766631) (lf 138001460477960) (lf 7046766631) (lf 7046766631)) (lf 123159866687700) (lf 3260743) (lf 100062269456424)) (node (node (lf 3557105689) (lf 138002668585002) (lf 3557105689) (lf 3557105689)) (lf 6913040483) (lf 100066027552796) (lf 1053936877918814252))) (node (node (node (lf 2214731785) (lf 864793391090106426) (lf 2214731785) (lf 2214731785)) (node (lf 57729259970569) (lf 2818785292) (lf 57729259970569) (lf 57729259970569)) (lf 132507192090855) (lf 819272)) (node (node (lf 10738704532) (lf 1080992560946430024) (lf 10738704532) (lf 10738704532)) (node (lf 9003002018649834406084) (lf 1044926379994988582) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3195139) (lf 83570937364504)) (node (node (lf 4228243495) (lf 138004279394316) (lf 4228243495) (lf 4228243495)) (lf 14832853197) (lf 3490139) (lf 105559827677224)) (node (node (lf 1564735) (lf 1130525565549002822) (lf 1564735) (lf 1564735)) (lf 131407143526599) (lf 14227767336) (lf 7527136372163099492404))) (node (node (node (lf 1237015) (lf 105559827742784) (lf 1237015) (lf 1237015)) (node (lf 5167996997) (lf 972858889278275604) (lf 5167996997) (lf 5167996997)) (lf 679987) (lf 126458467762266)) (node (node (lf 53328528777233) (lf 1008922872817385556) (lf 53328528777233) (lf 53328528777233)) (node (lf 135804250415255) (lf 7969930296323065118788) (lf 135804250415255) (lf 135804250415255)) (lf 3260687) (lf 864776894657396764)) (node (node (lf 1387137825643986964) (lf 137999849668634) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 69825364451359) (lf 3359091) (lf 1008918473160097832)) (node (node (lf 1144019871287689398) (lf 1744928776) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 66528037642343) (lf 11543543852) (lf 963869284357554228)))) (node (node (node (node (lf 548883) (lf 7896071254737473241142) (lf 548883) (lf 548883)) (node (lf 1630279) (lf 91262283989000) (lf 1630279) (lf 1630279)) (lf 1966313) (lf 119858981978166)) (node (node (lf 48930482233353) (lf 1053958868151468104) (lf 48930482233353) (lf 48930482233353)) (node (lf 62128917192781) (lf 855771894291628058) (lf 62128917192781) (lf 62128917192781)) (lf 8523800663) (lf 819738698689347608)) (node (node (lf 1474725) (lf 131949449314404) (lf 1474725) (lf 1474725)) (lf 66526426865737) (lf 3424565) (lf 98962757812264)) (node (node (lf 3691421737) (lf 137999849701414) (lf 3691421737) (lf 3691421737)) (lf 123710025179345) (lf 983047) (lf 819749695013699628))) (node (node (node (lf 79791760533807327459983364) (lf 963870383869182006) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 40136939708425) (lf 1044949469739221000) (lf 40136939708425) (lf 40136939708425)) (lf 827469) (lf 139650460008506)) (node (node (lf 10404224882845128286226) (lf 1080987063388209224) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 14430150867) (lf 118753161986074) (lf 14430150867) (lf 14430150867)) (lf 2056413) (lf 8633913979596758794264)) (node (node (lf 7046766601) (lf 138003608223752) (lf 7046766601) (lf 7046766601)) (lf 123159866671256) (lf 3211601) (lf 100063611633704)) (node (node (lf 8120705065) (lf 138004682096682) (lf 8120705065) (lf 8120705065)) (lf 15705358563) (lf 116558702215196) (lf 1053936877919043628))) (node (node (node (lf 82814444134824463330082835) (lf 1080966172667084858) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 57730333745161) (lf 738678302235164684) (lf 57730333745161) (lf 57730333745161)) (lf 1144046262788374758) (lf 17046683720)) (node (node (lf 120957017759892) (lf 1144046255204073544) (lf 120957017759892) (lf 120957017759892)) (node (lf 9003002018649834291348) (lf 8781695105466144456742) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3514795) (lf 8265096191712208519192)) (node (node (lf 1966252) (lf 137998775828502) (lf 1966252) (lf 1966252)) (lf 15101304989) (lf 3375457) (lf 1144019866924613672)) (node (node (lf 69823350956091) (lf 138003205521482) (lf 69823350956091) (lf 69823350956091)) (lf 135805726941351) (lf 15704342568) (lf 8633941016587685855284))) (node (node (node (lf 84023517546408279781031942) (lf 954868682172563520) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13960323268) (lf 972858889278406676) (lf 13960323268) (lf 13960323268)) (lf 2023651) (lf 139652607492186)) (node (node (lf 87046201075363972919787536) (lf 8634058128869695373398) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 9076770979996205891734) (lf 1044943972181033030) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227927) (lf 810733699665920028)) (node (node (lf 134152566636692) (lf 16844931098) (lf 134152566636692) (lf 134152566636692)) (lf 140202833862871) (lf 3539315) (lf 116554944118824)) (node (node (lf 12953575585) (lf 114354578096136) (lf 12953575585) (lf 12953575585)) (lf 57731273269289) (lf 139649520484396) (lf 1008905280631341108)))) (node (node (node (node (lf 1409359877) (lf 8633941017687197483062) (lf 1409359877) (lf 1409359877)) (node (lf 98530627489893313900199942) (lf 127550328487944) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7181262891) (lf 128655075131446)) (node (node (lf 119307280507029) (lf 1008923970718318664) (lf 119307280507029) (lf 119307280507029)) (node (lf 101553901350691461298487312) (lf 91262283989018) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 7986667575) (lf 1053925882802274328)) (node (node (lf 88859811120685952419553286) (lf 1080992561483350122) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 53332287234073) (lf 3309881) (lf 837769590141796392)) (node (node (lf 4362526745) (lf 1130517866820010022) (lf 4362526745) (lf 4362526745)) (lf 123709890961569) (lf 10201137176) (lf 819749696892747820))) (node (node (node (lf 9887797121270329483268) (lf 1008906380142968886) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 57730333745223) (lf 747678904554258444) (lf 57730333745223) (lf 57730333745223)) (lf 62129856929895) (lf 123158187999296)) (node (node (lf 18143888236565) (lf 128649974808648) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531272257522516036) (lf 8560172043696106668064) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 1720444884563640414) (lf 918817891968155672)) (node (node (lf 10994520702001000833058) (lf 16844537868) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1558297154224275482) (lf 3490133) (lf 981886979388424232)) (node (node (lf 11511308769138041061400) (lf 1130517868430622782) (lf 11511308769138041061400) (lf 11511308769138041061400)) (lf 1892455) (lf 10469965852) (lf 7896026217641687826484))) (node (node (node (lf 46731190509573) (lf 9371927876426256826426) (lf 46731190509573) (lf 46731190509573)) (node (lf 12175256455500821782594) (lf 104458571202572) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 1974385) (lf 13691191372)) (node (node (lf 6375612447) (lf 8855491109851092566092) (lf 6375612447) (lf 6375612447)) (node (lf 103367511432038939215151174) (lf 1044953867785797674) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260681) (lf 8634040080386325397528)) (node (node (lf 3959857203) (lf 1130507970141470742) (lf 3959857203) (lf 3959857203)) (lf 8265136760400524181660) (lf 3309923) (lf 123151745351720)) (node (node (lf 69823216705591) (lf 1130525566220091472) (lf 69823216705591) (lf 69823216705591)) (lf 8781695141208057757862) (lf 98967589650476) (lf 1008905279020531764))) (node (node (node (lf 117659959230615) (lf 105561170149440) (lf 117659959230615) (lf 117659959230615)) (node (lf 5436465223) (lf 7969714098252183502870) (lf 5436465223) (lf 5436465223)) (lf 2056371) (lf 15704342628)) (node (node (lf 123708011454617) (lf 1008923972329013334) (lf 123708011454617) (lf 123708011454617)) (node (lf 48934106603593) (lf 8781695123058330501190) (lf 48934106603593) (lf 48934106603593)) (lf 3244315) (lf 819740902141902876)) (node (node (lf 3691307031) (lf 138004279394330) (lf 3691307031) (lf 3691307031)) (lf 139653010940122) (lf 3424633) (lf 1080987063388209192)) (node (node (lf 6644342851) (lf 720658405899026440) (lf 6644342851) (lf 6644342851)) (lf 66527500738633) (lf 116560312827956) (lf 8855491096656953032756)))) (node (node (node (node (lf 4630683653) (lf 1008906378532159542) (lf 4630683653) (lf 4630683653)) (node (lf 1753287) (lf 972885277557686280) (lf 1753287) (lf 1753287)) (lf 16779141346) (lf 12482838586)) (node (node (lf 118757524684948) (lf 1144031961552699464) (lf 118757524684948) (lf 118757524684948)) (node (lf 15034097868) (lf 118753161723930) (lf 15034097868) (lf 15034097868)) (lf 16577781975) (lf 810731500642664472)) (node (node (lf 15436529831) (lf 137998775795720) (lf 15436529831) (lf 15436529831)) (lf 123709622509781) (lf 3522875) (lf 954863182198259752)) (node (node (lf 8120623129) (lf 1130534359494672422) (lf 8120623129) (lf 8120623129)) (lf 1013431976714698912) (lf 10201530392) (lf 918828887084433452))) (node (node (node (lf 9961593105864873607174) (lf 1035927977907241014) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 57729796874309) (lf 936831191234035724) (lf 57729796874309) (lf 57729796874309)) (lf 69826438324303) (lf 139650862661696)) (node (node (lf 1279039888305635348) (lf 1053968763756265544) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 117112149942421) (lf 8560262117887677497380) (lf 117112149942421) (lf 117112149942421)) (lf 1148555360443678942) (lf 1008889885857742872)) (node (node (lf 1417380) (lf 138001997414412) (lf 1417380) (lf 1417380)) (lf 137453719216338) (lf 3277145) (lf 954868679756480552)) (node (node (lf 1414164371814563866) (lf 1130534361105285182) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 128108608643239) (lf 12482723880) (lf 8855256909476329340980))) (node (node (node (lf 117110136316053) (lf 9371981919621785370682) (lf 117110136316053) (lf 117110136316053)) (node (lf 1679437) (lf 720657306387431444) (lf 1679437) (lf 1679437)) (lf 16175145169) (lf 14228062292)) (node (node (lf 6375596055) (lf 8634040113371674230868) (lf 6375596055) (lf 6375596055)) (node (lf 122610110881991) (lf 7674737355146901635140) (lf 122610110881991) (lf 122610110881991)) (lf 3244301) (lf 83570937593880)) (node (node (lf 12550856883) (lf 1130522263792844822) (lf 12550856883) (lf 12550856883)) (lf 69825498701915) (lf 3244399) (lf 131948912115752)) (node (node (lf 140200686117051) (lf 1130534362850115672) (lf 140200686117051) (lf 140200686117051)) (lf 1908841) (lf 11543314476) (lf 98964100153396))) (node (node (node (lf 18143619768329) (lf 112156897542216) (lf 18143619768329) (lf 18143619768329)) (node (lf 6375989323) (lf 7674728322658879438870) (lf 6375989323) (lf 6375989323)) (lf 9224480056518695862450) (lf 15436021862)) (node (node (lf 2617548835) (lf 1080981566367072342) (lf 2617548835) (lf 2617548835)) (node (lf 66526963769431) (lf 8781695132953935151192) (lf 66526963769431) (lf 66526963769431)) (lf 3211553) (lf 85769960620060)) (node (node (lf 105015642742935) (lf 1130507970812559392) (lf 105015642742935) (lf 105015642742935)) (lf 53332689952801) (lf 3219847) (lf 8053882920)) (node (node (lf 46734412161093) (lf 2818785288) (lf 46734412161093) (lf 46734412161093)) (lf 66528037642281) (lf 128654940913716) (lf 7084387493895012302902))))) (node (node (node (node (node (lf 155653) (lf 864791188845625398) (lf 155653) (lf 155653)) (node (lf 14228750533) (lf 1044923081459761160) (lf 14228750533) (lf 14228750533)) (lf 16108036326) (lf 12214403126)) (node (node (lf 5972893719) (lf 963886874261880904) (lf 5972893719) (lf 5972893719)) (node (lf 1712209) (lf 738678302235164698) (lf 1712209) (lf 1712209)) (lf 8121147495) (lf 702645111464624152)) (node (node (lf 55528894341157) (lf 126451891093604) (lf 55528894341157) (lf 55528894341157)) (lf 53332287332425) (lf 3309863) (lf 918833285130780712)) (node (node (lf 1107989974220062870) (lf 1130525562998865952) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1585320401054597152) (lf 3506559) (lf 810742495758942252))) (node (node (node (lf 40134926016521) (lf 8855355989767643299894) (lf 40134926016521) (lf 40134926016521)) (node (lf 44535120453701) (lf 114354578604040) (lf 44535120453701) (lf 44535120453701)) (lf 925797) (lf 128655343566906)) (node (node (lf 50031738724379) (lf 1144034160575987784) (lf 50031738724379) (lf 50031738724379)) (node (lf 6107619411) (lf 1044942872669356058) (lf 6107619411) (lf 6107619411)) (lf 2056427) (lf 8633895965198249279512)) (node (node (lf 57727112241161) (lf 16844931080) (lf 57727112241161) (lf 57727112241161)) (lf 1008925627905638552) (lf 3195211) (lf 1035927976698888232)) (node (node (lf 8120606761) (lf 138003205521450) (lf 8120606761) (lf 8120606761)) (lf 7181492323) (lf 102265050841116) (lf 94566053642284))) (node (node (node (lf 5435957257) (lf 981886979388538938) (lf 5435957257) (lf 5435957257)) (node (lf 57730333810761) (lf 104457765601292) (lf 57730333810761) (lf 57730333810761)) (lf 140203907735787) (lf 15704342600)) (node (node (lf 120957017759892) (lf 128650914381896) (lf 120957017759892) (lf 120957017759892)) (node (lf 9003002018649834406036) (lf 8560226090190170095654) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3219847) (lf 8265060162915189489688)) (node (node (lf 7449468967) (lf 138004682096652) (lf 7449468967) (lf 7449468967)) (lf 14832853149) (lf 3539291) (lf 1053947873035026472)) (node (node (lf 35738356244535) (lf 1130531063107223622) (lf 35738356244535) (lf 35738356244535)) (lf 131407143526567) (lf 14630469672) (lf 7896071253637961613364))) (node (node (node (lf 84022336846697872777953286) (lf 1053947873035092032) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 42336231399437) (lf 6051252713483388846100) (lf 42336231399437) (lf 42336231399437)) (lf 1666396739890462770) (lf 128657491050586)) (node (node (lf 53330676293661) (lf 1053958868151599188) (lf 53330676293661) (lf 53330676293661)) (node (lf 122609976631447) (lf 8560226106682844512324) (lf 122609976631447) (lf 122609976631447)) (lf 3293455) (lf 85766739132444)) (node (node (lf 99517816152213) (lf 16844668954) (lf 99517816152213) (lf 99517816152213)) (lf 105785658228184424664121374) (lf 3391859) (lf 112156897542184)) (node (node (lf 139650863194298) (lf 87963077804040) (lf 139650863194298) (lf 139650863194298)) (lf 62129454243881) (lf 128654404042796) (lf 8634058110177997701172)))) (node (node (node (node (lf 548899) (lf 8043645207327418089526) (lf 548899) (lf 548899)) (node (lf 47833655337027) (lf 91264431472648) (lf 47833655337027) (lf 47833655337027)) (lf 1925227) (lf 123157516910646)) (node (node (lf 5972959257) (lf 1080980466318344264) (lf 5972959257) (lf 5972959257)) (node (lf 62128917192777) (lf 87965896540186) (lf 62128917192777) (lf 62128917192777)) (lf 8523800631) (lf 864774695634141208)) (node (node (lf 56628540153895) (lf 1053968764695822438) (lf 56628540153895) (lf 56628540153895)) (lf 48933972287513) (lf 3522869) (lf 1053941275965161512)) (node (node (lf 3691421721) (lf 1130507971215212582) (lf 3691421721) (lf 3691421721)) (lf 123710025179297) (lf 85772107743256) (lf 7822239236948668891180))) (node (node (node (lf 79791760605864921497911300) (lf 8634058111277509328950) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 48933703852103) (lf 1044953867785797640) (lf 48933703852103) (lf 48933703852103)) (lf 827437) (lf 112163071557696)) (node (node (lf 10404368998033204142098) (lf 123153356161096) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 14698586323) (lf 972891874627551258) (lf 14698586323) (lf 14698586323)) (lf 16779215068) (lf 864774696171208728)) (node (node (lf 58827026571307) (lf 138004279394312) (lf 58827026571307) (lf 58827026571307)) (lf 52232909905947) (lf 3375445) (lf 1144014369366392872)) (node (node (lf 8120705049) (lf 1130511271360757822) (lf 8120705049) (lf 8120705049)) (lf 7047258211) (lf 119857237147676) (lf 819754093060210740))) (node (node (node (lf 1220629) (lf 8043744288718243676218) (lf 1220629) (lf 1220629)) (node (lf 58829979623499) (lf 747685501624123404) (lf 58829979623499) (lf 58829979623499)) (lf 139654084813034) (lf 119860458373196)) (node (node (lf 2214846491) (lf 1053954470105088076) (lf 2214846491) (lf 2214846491)) (node (lf 1761367) (lf 1044942872669356074) (lf 1761367) (lf 1761367)) (lf 3178761) (lf 8634031073187070640152)) (node (node (lf 16107700396) (lf 1130491477466808342) (lf 16107700396) (lf 16107700396)) (lf 14832804045) (lf 3440993) (lf 112155286896680)) (node (node (lf 69823350956087) (lf 138003608223818) (lf 69823350956087) (lf 69823350956087)) (lf 131407143297191) (lf 16107044904) (lf 8855301945472603127860))) (node (node (node (lf 118209782161559) (lf 963875881427320896) (lf 118209782161559) (lf 118209782161559)) (node (lf 14765654221) (lf 855765298027413524) (lf 14765654221) (lf 14765654221)) (lf 2023603) (lf 131956428636256)) (node (node (lf 106113677893785) (lf 981902374564741206) (lf 106113677893785) (lf 106113677893785)) (node (lf 9076798001593970114710) (lf 7969930297422576746566) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277079) (lf 7084369465202851627036)) (node (node (lf 1499191) (lf 138002668584986) (lf 1499191) (lf 1499191)) (lf 140202699612375) (lf 3252619) (lf 116556286296104)) (node (node (lf 12953567392) (lf 81365605449736) (lf 12953567392) (lf 12953567392)) (lf 66528037642341) (lf 100067638165556) (lf 1053941275965554740)))) (node (node (node (node (lf 4630585349) (lf 8855301946572114755638) (lf 4630585349) (lf 4630585349)) (node (lf 98531217785703672605851654) (lf 891820483057057800) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 61030076604459) (lf 131953610063926)) (node (node (lf 119307817394327) (lf 117654455763016) (lf 119307817394327) (lf 119307817394327)) (node (lf 101553901350691461298454544) (lf 972868784883023898) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 17114783975) (lf 1080947480969150488)) (node (node (lf 88859811120685952352403462) (lf 1144042956669255786) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 66526963769369) (lf 3391803) (lf 864791188308672552)) (node (node (lf 8120705079) (lf 1130522264866586662) (lf 8120705079) (lf 8120705079)) (lf 123709890896033) (lf 112160387203096) (lf 8633895976193365557292))) (node (node (node (lf 253969) (lf 1053942375477182518) (lf 253969) (lf 253969)) (node (lf 48933166964745) (lf 855765297221763084) (lf 48933166964745) (lf 48933166964745)) (lf 69826572574827) (lf 12885721152)) (node (node (lf 18143888236557) (lf 131948912345160) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531272257522515988) (lf 8560262115688654241824) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 1720444884563640382) (lf 954846689523990552)) (node (node (lf 10994736881380318609451) (lf 137999446966284) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1558295504352788506) (lf 3539285) (lf 102262634922024)) (node (node (lf 11511308769137906745368) (lf 1130522266477199422) (lf 11511308769137906745368) (lf 11511308769137906745368)) (lf 57731273482279) (lf 11543085096) (lf 8043600170231632674868))) (node (node (node (lf 46732801187861) (lf 102262635266106) (lf 46732801187861) (lf 46732801187861)) (node (lf 12175328513094859710530) (lf 972881979022753804) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 7584161873) (lf 139651667968076)) (node (node (lf 2080595991) (lf 1053954471044661324) (lf 2080595991) (lf 2080595991)) (node (lf 103367511432038939215151126) (lf 1071984262045827114) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293449) (lf 963853891194765336)) (node (node (lf 3959873587) (lf 1130512368188047382) (lf 3959873587) (lf 3959873587)) (lf 1826911) (lf 3391845) (lf 6711476264)) (node (node (lf 69823216705583) (lf 1130531063778312272) (lf 69823216705583) (lf 69823216705583)) (lf 9076843046387410583718) (lf 100067101294636) (lf 98962757976116))) (node (node (node (lf 14362787991) (lf 1035933475465379904) (lf 14362787991) (lf 14362787991)) (node (lf 6376005711) (lf 8560009908611962896406) (lf 6376005711) (lf 6376005711)) (lf 1859795) (lf 16107044964)) (node (node (lf 123156108116120) (lf 1035945570093285462) (lf 123156108116120) (lf 123156108116120)) (node (lf 66526426882133) (lf 1044953867785797706) (lf 66526426882133) (lf 66526426882133)) (lf 3440925) (lf 8633913981795782049820)) (node (node (lf 34638307581975) (lf 138004682096666) (lf 34638307581975) (lf 34638307581975)) (lf 139653010940118) (lf 3449251) (lf 123153356161064)) (node (node (lf 5033746499) (lf 972859988789870600) (lf 5033746499) (lf 5033746499)) (lf 66527500738601) (lf 119858847760436) (lf 1053941276905127988)))) (node (node (node (node (lf 73735) (lf 100062269603894) (lf 73735) (lf 73735)) (node (lf 1884359) (lf 1044942872669356040) (lf 1884359) (lf 1884359)) (lf 925803) (lf 112162668904506)) (node (node (lf 118757994471574) (lf 1008926169741606984) (lf 118757994471574) (lf 118757994471574)) (node (lf 16107839692) (lf 127550328487962) (lf 16107839692) (lf 16107839692)) (lf 16577781943) (lf 8633886957998994522136)) (node (node (lf 15436529831) (lf 16844537864) (lf 15436529831) (lf 15436529831)) (lf 119311441764505) (lf 3547567) (lf 963870381587218472)) (node (node (lf 4362510377) (lf 138001460477994) (lf 4362510377) (lf 4362510377)) (lf 1013431976446263456) (lf 10469310492) (lf 954857684640268332))) (node (node (node (lf 1140957193) (lf 8855491097756464660534) (lf 1140957193) (lf 1140957193)) (node (lf 44535120437257) (lf 87963077918732) (lf 44535120437257) (lf 44535120437257)) (lf 69826438324271) (lf 13690830920)) (node (node (lf 1279039888305635340) (lf 1080990361923141704) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 121510599237781) (lf 1044926379994726438) (lf 121510599237781) (lf 121510599237781)) (lf 1148555360443678910) (lf 83569595187224)) (node (node (lf 3154468903) (lf 16844931084) (lf 3154468903) (lf 3154468903)) (lf 137453853434066) (lf 3359067) (lf 963875879145439272)) (node (node (lf 137451705688242) (lf 138001997447238) (lf 137451705688242) (lf 137451705688242)) (lf 131407277777095) (lf 12885426216) (lf 819754096281436212))) (node (node (node (lf 117110136348821) (lf 9371999934020294885434) (lf 117110136348821) (lf 117110136348821)) (node (lf 44535388921925) (lf 738671705165348884) (lf 44535388921925) (lf 44535388921925)) (lf 132507124957392) (lf 139652204838996)) (node (node (lf 6375858207) (lf 963886876543598676) (lf 6375858207) (lf 6375858207)) (node (lf 122610110881943) (lf 7969885260326791331908) (lf 122610110881943) (lf 122610110881943)) (lf 3162383) (lf 1053925883742339096)) (node (node (lf 102266796671155) (lf 1130525562327777302) (lf 102266796671155) (lf 102266796671155)) (lf 53332690034719) (lf 3285391) (lf 8053653544)) (node (node (lf 140200686117047) (lf 1130531064717836382) (lf 140200686117047) (lf 140200686117047)) (lf 66527500755045) (lf 116559775957036) (lf 1144013269854912564))) (node (node (node (lf 2214797335) (lf 1053954470104891464) (lf 2214797335) (lf 2214797335)) (node (lf 7449731147) (lf 8560172038198548529174) (lf 7449731147) (lf 7449731147)) (lf 2007253) (lf 131957099724906)) (node (node (lf 2886000675) (lf 8634112174264247173210) (lf 2886000675) (lf 2886000675)) (lf 53332287348761) (lf 3244321) (lf 1080949680529866780)) (node (node (lf 855784546461073558) (lf 1130512368859136032) (lf 855784546461073558) (lf 855784546461073558)) (lf 53332287299617) (lf 3416479) (lf 1080990361923141672)) (node (node (lf 55530505183301) (lf 104457765601288) (lf 55530505183301) (lf 55530505183301)) (lf 62129453998121) (lf 131953475846196) (lf 837769591081353270))))) (node (node (node (node (node (lf 286725) (lf 7527136373262611120182) (lf 286725) (lf 286725)) (node (lf 1671365) (lf 747687700647411720) (lf 1671365) (lf 1671365)) (lf 1908966) (lf 112162400469046)) (node (node (lf 1677893641) (lf 1008922871206674504) (lf 1677893641) (lf 1677893641)) (node (lf 53331750395977) (lf 747685501624123418) (lf 53331750395977) (lf 53331750395977)) (lf 8121147479) (lf 8855139800492854706200)) (node (node (lf 12081004709) (lf 1080992560946430052) (lf 12081004709) (lf 12081004709)) (lf 66526963769429) (lf 3195179) (lf 954862082686615592)) (node (node (lf 9076653868811560468630) (lf 1130534359092019232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123710025212121) (lf 12214255623) (lf 8633886968994110799916))) (node (node (node (lf 40134926082057) (lf 954863184614424630) (lf 40134926082057) (lf 40134926082057)) (node (lf 48933166964805) (lf 127550328750088) (lf 48933166964805) (lf 48933166964805)) (lf 925773) (lf 131953878499386)) (node (node (lf 50031738740763) (lf 123152013983816) (lf 50031738740763) (lf 50031738740763)) (node (lf 6107586627) (lf 972886377069330458) (lf 6107586627) (lf 6107586627)) (lf 2056411) (lf 8855256894083166552088)) (node (node (lf 2751766537) (lf 138002668584968) (lf 2751766537) (lf 2751766537)) (lf 119311374647448) (lf 3293515) (lf 1053942375476805672)) (node (node (lf 8120606745) (lf 138003608223786) (lf 8120606745) (lf 8120606745)) (lf 106993846205060452603936802) (lf 105563585773596) (lf 918828888695078956))) (node (node (node (lf 1543675923) (lf 102261292859450) (lf 1543675923) (lf 1543675923)) (node (lf 48933703852041) (lf 4966268940) (lf 48933703852041) (lf 48933703852041)) (lf 140203907735783) (lf 16107044936)) (node (node (lf 14765260957) (lf 1144042956669141064) (lf 14765260957) (lf 14765260957)) (node (lf 9002984002601856041108) (lf 8560262118987189125158) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293443) (lf 8855355973274968883224)) (node (node (lf 7449600047) (lf 137998641610772) (lf 7449600047) (lf 7449600047)) (lf 15101305045) (lf 3277151) (lf 1080969471201902632)) (node (node (lf 35738356244527) (lf 1130534361642156102) (lf 35738356244527) (lf 35738356244527)) (lf 127008828350631) (lf 15033172008) (lf 8043645206227906461748))) (node (node (node (lf 84023517438318590189256710) (lf 1080969471201968192) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5167996941) (lf 6125039689778361270292) (lf 5167996941) (lf 5167996941)) (lf 2056437) (lf 131956025983066)) (node (node (lf 87045020344130017658339344) (lf 8855491114249139077204) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 118211661586583) (lf 8560262135479863541828) (lf 118211661586583) (lf 118211661586583)) (lf 3490067) (lf 85769960357916)) (node (node (lf 134152566751396) (lf 138001460477978) (lf 134152566751396) (lf 134152566751396)) (lf 123710025195735) (lf 3424627) (lf 1080976068271767592)) (node (node (lf 139650796044470) (lf 107756703023112) (lf 139650796044470) (lf 139650796044470)) (lf 66527500755017) (lf 131952938975276) (lf 981883682867068980)))) (node (node (node (node (lf 9518817198302440767492) (lf 8265006136212335362102) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56630687899719) (lf 1044926379994693640) (lf 56630687899719) (lf 56630687899719)) (lf 7449960491) (lf 12214632502)) (node (node (lf 5972893705) (lf 116556286296136) (lf 5972893705) (lf 5972893705)) (node (lf 101553310987325458780586000) (lf 972865486348091418) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 7986798679) (lf 83567715876888)) (node (node (lf 88858040197222780681601030) (lf 1080990362460094566) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 66526426865689) (lf 3424567) (lf 1080962874132037672)) (node (node (lf 8120623157) (lf 1130512369261789222) (lf 8120623157) (lf 8120623157)) (lf 123710025113761) (lf 10200875032) (lf 8043600165833586163756))) (node (node (node (lf 9887652997286160605188) (lf 981884782378696758) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 57729796874311) (lf 1071984262045827080) (lf 57729796874311) (lf 57729796874311)) (lf 630829) (lf 116561118134336)) (node (node (lf 10404369013426501148690) (lf 1144037459110920264) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 14698602707) (lf 1044953867785797658) (lf 14698602707) (lf 14698602707)) (lf 2089087) (lf 8633941001194523066392)) (node (node (lf 58827831877675) (lf 138004682096648) (lf 58827831877675) (lf 58827831877675)) (lf 52232909840411) (lf 3391829) (lf 864793387331960872)) (node (node (lf 8120508441) (lf 1130512370872401982) (lf 8120508441) (lf 8120508441)) (lf 6778806341) (lf 123155772080156) (lf 7527091336166825705524))) (node (node (node (lf 46731190509587) (lf 8265123232001670463546) (lf 46731190509587) (lf 46731190509587)) (node (lf 58829979639883) (lf 855771894291628044) (lf 58829979639883) (lf 58829979639883)) (lf 139654084813030) (lf 13691027532)) (node (node (lf 2214846487) (lf 1080976068271964236) (lf 2214846487) (lf 2214846487)) (node (lf 47834326425623) (lf 1044943972181000234) (lf 47834326425623) (lf 47834326425623)) (lf 3211529) (lf 954846691940007960)) (node (node (lf 1966272) (lf 1130494776001740822) (lf 1966272) (lf 1966272)) (lf 14832803997) (lf 3490145) (lf 116553870278696)) (node (node (lf 34638576148527) (lf 138004279394378) (lf 34638576148527) (lf 34638576148527)) (lf 135805189808295) (lf 983080) (lf 864790092555223092))) (node (node (node (lf 12215058583) (lf 981890279936835648) (lf 12215058583) (lf 12215058583)) (node (lf 14765629636) (lf 7969849205141493235732) (lf 14765629636) (lf 14765629636)) (lf 2056419) (lf 15033368672)) (node (node (lf 123705863938201) (lf 9371927891819419615318) (lf 123705863938201) (lf 123705863938201)) (node (lf 1777753) (lf 8560226107782356140102) (lf 1777753) (lf 1777753)) (lf 3293463) (lf 7527091322972686172188)) (node (node (lf 4228309031) (lf 138003205521434) (lf 4228309031) (lf 4228309031)) (lf 123160269373654) (lf 3375481) (lf 117655797940264)) (node (node (lf 4765294659) (lf 720657306387382280) (lf 4765294659) (lf 4765294659)) (lf 62129454227529) (lf 105565196386356) (lf 1080962874132430900)))) (node (node (node (node (lf 1409392645) (lf 864791192066850870) (lf 1409392645) (lf 1409392645)) (node (lf 98531217821735768226848774) (lf 107757106135048) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 137454927306978) (lf 12214796342)) (node (node (lf 119307817394325) (lf 1053959967663112264) (lf 119307817394325) (lf 119307817394325)) (node (lf 132506252353741) (lf 1044926379994693658) (lf 132506252353741) (lf 132506252353741)) (lf 17114783959) (lf 83570937102360)) (node (node (lf 1491111) (lf 1144046255204139120) (lf 1491111) (lf 1491111)) (lf 66526426767385) (lf 3440955) (lf 100060390408232)) (node (node (lf 3691323417) (lf 1130525563401519142) (lf 3691323417) (lf 3691323417)) (lf 1013431976714764496) (lf 10201366552) (lf 819749698234925100))) (node (node (node (lf 385041) (lf 1080963973644058678) (lf 385041) (lf 385041)) (node (lf 57729259986953) (lf 882787994900283404) (lf 57729259986953) (lf 57729259986953)) (lf 69826572574823) (lf 128655746220096)) (node (node (lf 15944730714125) (lf 8053882952) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531270608053633044) (lf 8560036937906308562980) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1720444884563509310) (lf 963853888912949272)) (node (node (lf 10994736881380318601250) (lf 16844668940) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 1126021967399051474) (lf 3359063) (lf 105557948629032)) (node (node (lf 34638576050203) (lf 1130525565012131902) (lf 34638576050203) (lf 34638576050203)) (lf 61029808136231) (lf 12080021544) (lf 8264961099116549947444))) (node (node (node (lf 99516339658901) (lf 8634112156672061128762) (lf 99516339658901) (lf 99516339658901)) (node (lf 12175328519692063703115) (lf 1044942872669356044) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 16175194345) (lf 119860995244116)) (node (node (lf 4228112411) (lf 1080976068808933452) (lf 4228112411) (lf 4228112411)) (node (lf 119311441748167) (lf 972881979022852158) (lf 119311441748167) (lf 119311441748167)) (lf 3178765) (lf 8855446045267516456984)) (node (node (lf 12282405043) (lf 137998776221718) (lf 12282405043) (lf 12282405043)) (lf 53332690034775) (lf 3457383) (lf 126450682888232)) (node (node (lf 69823216705567) (lf 1130534362313244752) (lf 69823216705567) (lf 69823216705567)) (lf 9076870068535266164902) (lf 102266124582956) (lf 1053941275965325364))) (node (node (node (lf 1253401) (lf 1053947873974894656) (lf 1253401) (lf 1253401)) (node (lf 7449747535) (lf 8560036930209727168534) (lf 7449747535) (lf 7449747535)) (lf 1859763) (lf 983140)) (node (node (lf 123158188531868) (lf 9371981935014948159574) (lf 123158188531868) (lf 123158188531868)) (node (lf 48934106603545) (lf 8560262142076933308496) (lf 48934106603545) (lf 48934106603545)) (lf 3490077) (lf 864776898415689756)) (node (node (lf 93696104730988573316399126) (lf 1130494776672829472) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 139652943790294) (lf 3506553) (lf 126450683117608)) (node (node (lf 6644392003) (lf 1044917583901540360) (lf 6644392003) (lf 6644392003)) (lf 57731139051561) (lf 123157382692916) (lf 9371999930721760002100)))) (node (node (node (node (lf 188423) (lf 1080963973643829302) (lf 188423) (lf 188423)) (node (lf 15436792007) (lf 936857579513495560) (lf 15436792007) (lf 15436792007)) (lf 876645) (lf 119859250413626)) (node (node (lf 118757994471572) (lf 119853479051336) (lf 118757994471572) (lf 118757994471572)) (node (lf 16107962577) (lf 891817184522125338) (lf 16107962577) (lf 16107962577)) (lf 16577650871) (lf 810731503863889944)) (node (node (lf 2751782949) (lf 137999446966280) (lf 2751782949) (lf 2751782949)) (lf 123709622509721) (lf 3162439) (lf 981884780365135912)) (node (node (lf 4362510361) (lf 138001997414442) (lf 4362510361) (lf 4362510361)) (lf 1013430876934635680) (lf 94568469331996) (lf 981879282807144492))) (node (node (node (lf 2214731789) (lf 1053942376416755766) (lf 2214731789) (lf 2214731789)) (node (lf 57730333745221) (lf 90162369609740) (lf 57730333745221) (lf 57730333745221)) (lf 110620845065368920025317422) (lf 14630469704)) (node (node (lf 1279038238836817932) (lf 126451891093576) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 119311307415701) (lf 8560145025396877279270) (lf 119311307415701) (lf 119311307415701)) (lf 1148555360443547838) (lf 1053925882802536472)) (node (node (lf 4228243499) (lf 138002668584972) (lf 4228243499) (lf 4228243499)) (lf 15101305051) (lf 3391835) (lf 981890277923356712)) (node (node (lf 16778772667) (lf 1130517868967493702) (lf 16778772667) (lf 16778772667)) (lf 131407277777063) (lf 589864) (lf 837768491569725492))) (node (node (node (lf 116558702772373) (lf 1080966173204283450) (lf 116558702772373) (lf 116558702772373)) (node (lf 5436448843) (lf 747678904554307604) (lf 5436448843) (lf 5436448843)) (lf 974931) (lf 14362280022)) (node (node (lf 1318945) (lf 981901275053113428) (lf 1318945) (lf 1318945)) (node (lf 135804250415303) (lf 8560181070686570725444) (lf 135804250415303) (lf 135804250415303)) (lf 3211535) (lf 9371999915328597213208)) (node (node (lf 1482805) (lf 1130534358420930582) (lf 1482805) (lf 1482805)) (lf 69825498701911) (lf 3309935) (lf 139646433034280)) (node (node (lf 140200551866551) (lf 1130534363252768862) (lf 140200551866551) (lf 140200551866551)) (lf 57731273498697) (lf 119858310889516) (lf 8634031088580233429044))) (node (node (node (lf 48930482233367) (lf 1080976068271767624) (lf 48930482233367) (lf 48930482233367)) (node (lf 6375989319) (lf 936831191234461718) (lf 6375989319) (lf 6375989319)) (lf 2007221) (lf 15704457322)) (node (node (lf 6644097059) (lf 9371981937213971415130) (lf 6644097059) (lf 6644097059)) (lf 66526426882121) (lf 3162407) (lf 810742494416699432)) (node (node (lf 1107989974220161190) (lf 137999447310368) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1585320401457315920) (lf 3359103) (lf 126451891093544)) (node (node (lf 55531042054213) (lf 4966268936) (lf 55531042054213) (lf 55531042054213)) (lf 66527500509225) (lf 12080578612) (lf 7896044233139708969014))))) (node (node (node (node (node (lf 548869) (lf 7822284278442500816950) (lf 548869) (lf 548869)) (node (lf 1736901) (lf 1044925280483049480) (lf 1736901) (lf 1736901)) (lf 16108036326) (lf 116560447045686)) (node (node (lf 2214797321) (lf 116554944118856) (lf 2214797321) (lf 2214797321)) (node (lf 62127843418185) (lf 87963749056538) (lf 62127843418185) (lf 62127843418185)) (lf 8121147447) (lf 810731499300388888)) (node (node (lf 1409189) (lf 128650914381924) (lf 1409189) (lf 1409189)) (lf 53332287332377) (lf 3375413) (lf 1008905279020367912)) (node (node (lf 4362526773) (lf 1130534359360454692) (lf 4362526773) (lf 4362526773)) (lf 123710025212113) (lf 12885426183) (lf 810742498980167724))) (node (node (node (lf 79790579942186610048679940) (lf 8486466144289054965814) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57729259987013) (lf 972891874627551240) (lf 57729259987013) (lf 57729259987013)) (lf 925741) (lf 12483231802)) (node (node (lf 50031738707987) (lf 1053965465221333064) (lf 50031738707987) (lf 50031738707987)) (node (lf 6107586579) (lf 114354578604058) (lf 6107586579) (lf 6107586579)) (lf 2056379) (lf 819738703118647320)) (node (node (lf 7046766629) (lf 138003205521416) (lf 7046766629) (lf 7046766629)) (lf 123159866687640) (lf 3178833) (lf 1080963973643681832)) (node (node (lf 4362412057) (lf 138004279394346) (lf 4362412057) (lf 4362412057)) (lf 15772475619) (lf 10469572636) (lf 8633995055385167888428))) (node (node (node (lf 1812127763) (lf 1053944574500208698) (lf 1812127763) (lf 1812127763)) (node (lf 57729796874249) (lf 118753161592844) (lf 57729796874249) (lf 57729796874249)) (lf 140203773485287) (lf 983112)) (node (node (lf 14765236372) (lf 131949449314376) (lf 14765236372) (lf 14765236372)) (node (lf 9003002017000365523092) (lf 8560289140584953397286) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3318163) (lf 7896161310237346398232)) (node (node (lf 16174817453) (lf 1130491477332590612) (lf 16174817453) (lf 16174817453)) (lf 15101305037) (lf 3318163) (lf 105561169854504)) (node (node (lf 35738356244511) (lf 138002668585034) (lf 35738356244511) (lf 35738356244511)) (lf 135805726941383) (lf 819240) (lf 8265006135112823734324))) (node (node (node (lf 84023517546408279848181766) (lf 105561169920064) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 44535388872717) (lf 7010483405318030360596) (lf 44535388872717) (lf 44535388872717)) (lf 2056439) (lf 14630715482)) (node (node (lf 87046200935750735069642768) (lf 1080980466855444564) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 122609976533143) (lf 8781695121958818873412) (lf 122609976533143) (lf 122609976533143)) (lf 3162391) (lf 6715389547731715719196)) (node (node (lf 134152566751380) (lf 138001997414426) (lf 134152566751380) (lf 134152566751380)) (lf 140202833862875) (lf 3473779) (lf 112158239719464)) (node (node (lf 1581121) (lf 4966154248) (lf 1581121) (lf 1581121)) (lf 66527500754985) (lf 11543707692) (lf 8634085131775761973300)))) (node (node (node (node (lf 872488965) (lf 864791190724673590) (lf 872488965) (lf 872488965)) (node (lf 56630687883331) (lf 1071947978161569800) (lf 56630687883331) (lf 56630687883331)) (lf 7181459531) (lf 126456051843126)) (node (node (lf 88520954929301) (lf 981902372551442504) (lf 88520954929301) (lf 88520954929301)) (node (lf 101553901283135817486237712) (lf 999887084514967578) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 7986798647) (lf 83569594925080)) (node (node (lf 88859811084653856798556166) (lf 1144040757646000230) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 66526963769417) (lf 3277113) (lf 98964099989544)) (node (node (lf 4362526761) (lf 137999849963558) (lf 4362526761) (lf 4362526761)) (lf 123709890961617) (lf 102264782405656) (lf 8264961094718503436332))) (node (node (node (lf 9887797112474236461060) (lf 9371927874227233570870) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 44535120453641) (lf 738671705165299724) (lf 44535120453641) (lf 44535120453641)) (lf 1957999) (lf 119859653066816)) (node (node (lf 1286173) (lf 126450683117640) (lf 1286173) (lf 1286173)) (node (lf 119861130461395) (lf 1071975465952673818) (lf 119861130461395) (lf 119861130461395)) (lf 69826438225983) (lf 864774699392434200)) (node (node (lf 58827831894059) (lf 137998641561612) (lf 58827831894059) (lf 58827831894059)) (lf 1558297154224275530) (lf 3424597) (lf 102259413696552)) (node (node (lf 11511056562061215858712) (lf 138001460576318) (lf 11511056562061215858712) (lf 11511056562061215858712)) (lf 13134550210374361710628) (lf 128653330300956) (lf 7822239241346715402292))) (node (node (node (lf 46731190542357) (lf 8634058113476532584506) (lf 46731190542357) (lf 46731190542357)) (node (lf 58829979607107) (lf 118753161723916) (lf 58829979607107) (lf 58829979607107)) (lf 139654017663206) (lf 131955086458956)) (node (node (lf 4228128799) (lf 112158239916108) (lf 4228128799) (lf 4228128799)) (node (lf 52232641372183) (lf 118753161986090) (lf 52232641372183) (lf 52232641372183)) (lf 3227913) (lf 8265105198911463276568)) (node (node (lf 1466419) (lf 137998775959574) (lf 1466419) (lf 1466419)) (lf 14832738461) (lf 3514795) (lf 119852807815208)) (node (node (lf 34638576148511) (lf 138004682096714) (lf 34638576148511) (lf 34638576148511)) (lf 9076870068535266394278) (lf 17046683688) (lf 981883680853655604))) (node (node (node (lf 14362542231) (lf 1008911877701107776) (lf 14362542231) (lf 14362542231)) (node (lf 5436465227) (lf 8560226080294565445652) (lf 5436465227) (lf 5436465227)) (lf 2056403) (lf 139653010145376)) (node (node (lf 123708011454621) (lf 8634085150467459645526) (lf 123708011454621) (lf 123708011454621)) (node (lf 53332287348821) (lf 8560262136579375169606) (lf 53332287348821) (lf 53332287348821)) (lf 3195163) (lf 819740900799725596)) (node (node (lf 4228309015) (lf 138003608223770) (lf 4228309015) (lf 4228309015)) (lf 1144037465621479638) (lf 3408249) (lf 119854821228584)) (node (node (lf 5033730115) (lf 1044916484389896200) (lf 5033730115) (lf 5033730115)) (lf 62129454227497) (lf 112162266251316) (lf 98964100382772)))) (node (node (node (node (lf 4630618117) (lf 9371810780636921724982) (lf 4630618117) (lf 4630618117)) (node (lf 98531217821735768159698950) (lf 936856480001851400) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16779165931) (lf 139650191573046)) (node (node (lf 87971199107220) (lf 117655797940296) (lf 87971199107220) (lf 87971199107220)) (node (lf 131956429430988) (lf 104457765732378) (lf 131956429430988) (lf 131956429430988)) (lf 17114783927) (lf 6715425574329711493144)) (node (node (lf 1884327) (lf 16844423176) (lf 1884327) (lf 1884327)) (lf 103972048106303450790821912) (lf 3506491) (lf 918834384642424872)) (node (node (lf 8120623145) (lf 1130531060959739942) (lf 8120623145) (lf 8120623145)) (lf 1013431976714764448) (lf 128653061865496) (lf 837764093523214380))) (node (node (node (lf 385055) (lf 100063612010550) (lf 385055) (lf 385055)) (node (lf 48933703852101) (lf 82468338319372) (lf 48933703852101) (lf 48933703852101)) (lf 69826438324327) (lf 12885884992)) (node (node (lf 18143888187405) (lf 139646433263688) (lf 18143888187405) (lf 18143888187405)) (node (lf 1531272257522401300) (lf 8560226089090658467876) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 140203773386943) (lf 981868287690866712)) (node (node (lf 1417261) (lf 138001460477964) (lf 1417261) (lf 1417261)) (lf 137453853442267) (lf 3424599) (lf 918839882200645672)) (node (node (lf 1414164371814629402) (lf 1130531062570352702) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 108203214782563847118798886) (lf 12214255656) (lf 819754094939258932))) (node (node (node (lf 117108525703317) (lf 8855473085556978401338) (lf 117108525703317) (lf 117108525703317)) (node (lf 12175328519692063694914) (lf 1044953867785797644) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16175194321) (lf 131955623329876)) (node (node (lf 6375596059) (lf 8265105231896812109908) (lf 6375596059) (lf 6375596059)) (node (lf 119311441748119) (lf 8560262132181328658494) (lf 119311441748119) (lf 119311441748119)) (lf 3195149) (lf 1008889887468552216)) (node (node (lf 12550840499) (lf 1130517865746268182) (lf 12550840499) (lf 12550840499)) (lf 53332690034767) (lf 3162479) (lf 128649974579240)) (node (node (lf 106115691405495) (lf 1103509466550960216) (lf 106115691405495) (lf 106115691405495)) (lf 9076870067985174806694) (lf 105564659515436) (lf 1080962874132201524))) (node (node (node (lf 1677910037) (lf 1080969471739166784) (lf 1677910037) (lf 1677910037)) (node (lf 5302214727) (lf 882787995303313430) (lf 5302214727) (lf 5302214727)) (lf 1728691) (lf 128658296356966)) (node (node (lf 123158188531864) (lf 9371999949413457674326) (lf 123158188531864) (lf 123158188531864)) (node (lf 53332287348809) (lf 8560289168072744091736) (lf 53332287348809) (lf 53332287348809)) (lf 3178785) (lf 85768618442780)) (node (node (lf 105015642841239) (lf 137999447048224) (lf 105015642841239) (lf 105015642841239)) (lf 1843297) (lf 3187075) (lf 131948912345128)) (node (node (lf 1613893) (lf 87963077918728) (lf 1613893) (lf 1613893)) (lf 66528037642313) (lf 12080414772) (lf 1080962874669400116)))) (node (node (node (node (lf 319495) (lf 100063611781174) (lf 319495) (lf 319495)) (node (lf 15436792007) (lf 972886377069330440) (lf 15436792007) (lf 15436792007)) (lf 876621) (lf 123157785346106)) (node (node (lf 32437673631771) (lf 1053962166686400584) (lf 32437673631771) (lf 32437673631771)) (node (lf 5839167571) (lf 104458571202586) (lf 5839167571) (lf 5839167571)) (lf 1693419988264484952) (lf 7084369463003828371480)) (node (node (lf 2751782921) (lf 16844668936) (lf 2751782921) (lf 2751782921)) (lf 123709622493337) (lf 3227975) (lf 1008906378532012072)) (node (node (lf 8120705077) (lf 16844931114) (lf 8120705077) (lf 8120705077)) (lf 1859683) (lf 98966515908636) (lf 94564711465004))) (node (node (node (lf 5435957261) (lf 1080963974181027894) (lf 5435957261) (lf 5435957261)) (node (lf 48933166948361) (lf 91262015455244) (lf 48933166948361) (lf 48933166948361)) (lf 110621361574202983892762670) (lf 15033172040)) (node (node (lf 121506840682645) (lf 1144040757645852744) (lf 121506840682645) (lf 121506840682645)) (node (lf 121510330671253) (lf 8560181054193896308774) (lf 121510330671253) (lf 121510330671253)) (lf 3162371) (lf 1080947480969412632)) (node (node (lf 7449468971) (lf 138003608223756) (lf 7449468971) (lf 7449468971)) (lf 14832853205) (lf 3440987) (lf 1008911876090232872)) (node (node (lf 16778748082) (lf 1130522267014070342) (lf 16778748082) (lf 16778748082)) (lf 128108608413863) (lf 13690830888) (lf 864790089333997620))) (node (node (node (lf 116560313417877) (lf 918839882200711232) (lf 116560313417877) (lf 116560313417877)) (node (lf 44535388921869) (lf 855765297221812244) (lf 44535388921869) (lf 44535388921869)) (lf 811091) (lf 123159932829786)) (node (node (lf 53328528777241) (lf 8634085149367948017748) (lf 53328528777241) (lf 53328528777241)) (node (lf 119311441649815) (lf 1044942872669405252) (lf 119311441649815) (lf 119311441649815)) (lf 3244303) (lf 819740897712603164)) (node (node (lf 3557072917) (lf 137999446966298) (lf 3557072917) (lf 3557072917)) (lf 69825364451415) (lf 3482023) (lf 954875276826345512)) (node (node (lf 105565935583414) (lf 81365202731016) (lf 105565935583414) (lf 105565935583414)) (lf 57731273498665) (lf 123156845821996) (lf 8634040095779488186420))) (node (node (node (lf 1677910025) (lf 112158239719496) (lf 1677910025) (lf 1677910025)) (node (lf 7449731143) (lf 8560226081394077073430) (lf 7449731143) (lf 7449731143)) (lf 2023543) (lf 16107110512)) (node (node (lf 1351717) (lf 1080983765390327898) (lf 1351717) (lf 1351717)) (lf 48934106505241) (lf 3227943) (lf 819754091852234792)) (node (node (lf 1107989974220161174) (lf 1130517866417356832) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1585320401457315872) (lf 3383707) (lf 128650914381864)) (node (node (lf 55531042086981) (lf 118753161592840) (lf 55531042086981) (lf 55531042086981)) (lf 16108036326) (lf 102266795671606) (lf 8043618185729653817398))))))
set_option maxRecDepth 524288 in
private def p15985 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4ec271c0fb023e138c01c4b47836a2d1a5bac32d133d2dce25084a308961f7c22b89bc96e3115c4d04b6f92ba26e40238b6d836a02b25b4c95112aa093c12b47dd895e1f725b2c1b50267104c127813296bf256c196895496bb257413d895496a326743ef8b4e8dbb1b7409e813f135a1f7c4dc46dd933626743ef86dc969f267c13d89a896831b745a04b47933e0cb44d24b41933604fc4dc4973804a2d7c4b942578826095a36ec13d0db904ce099842d04a51f7e25084a30fbd093e09e81b50012002c056824f02692cfe03c80470ad62d1a59ec07901992cde03c846496632d3c4e28277139d260626d803892db258c07d87fe92b308bc1494945836a213248cc919028605144c54919933205044dc48f78826213a3ffcb3f021d15ee209899a8ac715ec2b184628feb01fc23247e783921c42354c4a50942129c35481c3039621423f1c2cb06ee0dba3efc3cb089d1f7620989ca8dbb05144d446ad86f20a4a140c28116611aa625284a1094e20bc0e487fe8983003401c8b4109811a6e4b981b5135115665a880388aaf2d74072451380fa2562267c4cf09b111960238062887f0a8c1aa8330871715ec28940cd8036010406680e500c62cdc27d402596da05ac5b284a508ce1284251846f1236006c23281e7004a2cec4af811f02520104043896112e205e408b894916b20efc4b3838b013610fc4b782eb059e019c47484e70aee13dc47b835901d110fe25284a1087e0c741b8443f894a12841ba438b8946165a13ec2cb06de25ba012cb6d08e2119c0bf8465071625145b484a30b2e11945b6847108ce05f45b28025071625145b48965003604a4046897112da01bc16582db05be045c4b7896707620ef413e821512e6147c0a284af0ad6156421f446588ca1a6c59e855716ca128c0d388628d3711945b284a1094e00940f18557871625145b6847108ce25942ab809102fd155e25084a3094e1aa2232c96d167a119434d814c88cb1ab44b8896d16da11c4233896502fa006c36e84650aae02340144557899615dc2ab814d08a2116422a896b12e6051413a843d0fab0ec408b4465808611940a646dd801e24c2356c12916c91a6e124824512e2119622c896a87172d941c581a3094619f21c5c04b08e211940b3869b0952128c23787f307160b0c4b687dd06121f521c5c4a316ca1fcc0d487c909421fd424084a50fc62db4238846705da1ab44b7838b06de01ac36e817e8717128c25087f5094a1f8c35682ed09020e2c0f586dd8faa07041fe8b0116491ab61ac835f0fce0c743ef46a98dba1aa40e486ac8d37012c48c8b6509461a6c0d081a30db51a6e251869b010a246a48cc46508e2059a03ec07d1296022448c407d810201f448e495992b2260403c892696db246c5b2811f022a25825b5c06d16d3023c0f5453188ae112a264c4c90a612d9e19885810a7b15ec29e4b65894617222b8c5730ae114b62bd852c96c70c7404d4b61935e09ec4dc45438a32146c2a183308afb15fc2be8b2496bf258c2098968925324a448d4947808e01a2497c94716be24bc058893096bf02dc0598944928f251c4af80b512652d665ac89490196252a4a1c03912862cd25aec4fb099f15ac2674b5b84f6263a034c01d00722ccc0344b59819a034c4af4b57931e0ed44dd4b558af2135a5a9c9bd169227424a1c94309fd2d4626d857709a9216625384a3094221642198854969f09ec13f89ba969b00e410984df0ad6147a5a5c0fb021d2d2625284a105ce0dd25a3c4e900c5178602385e0968b2ccc01c45e18bc200e259bc56b09d12cce27489438ad6137a2f0c4e11612018a06cc5e112de03644a445e181a6035c4ad4503804e13f601c8b33099513e62f084fc898715dc27e4105820a2cec4c28943026e129c25081e303ce140c26180b312e5130e01e8b3701ca13e426184d7005a003c4964105967604125a1c5770a392d062bc84dc820b26145a081048a07021c49644e38a06138a082c9a9020a168e25484a7094603142d7812d0b452d064b980b31285261e275855b0a0117862bb84ca820b16cc2f08165020a261c08085d082cb11c4232810702c9140e08684c7898e140a59fc5030072131c2714b3d894e12840f14b3b894e128459cc1e903c52cde0658972966b03ec0864b338aee136a598c279139d12ce24084b316032c0424f4b2f894e12840f24b2d888a12ea58ac30f05160fdc58a44c9899215d2595c47b09552ca60358180964f120c1f2849e8173028c05c4b25890212d2591c055164311f4590420d891a08341684b2182aa059a58fc48b0969015e23d82a906360d3402b82c2963b11ec0ab805902cd2c6e15082b28acb159423144f389e614be2b9852e8a7715fc29d4b1986622c5e231853f0ae6159229ac57f0a6914262b98508962b127c1be854b8ae215cc2a54b1388fa0592588cb11144e08b450f4b11961628a41188a1c837f129c0df4b0f85ce0db2586c4a109552c2e121822b14412c262ad84ea8003001c000822d04222c14147429184de0a42583c08f00b92c1628e85770a4d0e4e1c984aa870f0e1c255492992460cb4494438d871a0dc2581c34f0955154e2bd8552960315b42bf857c95ff0d54151832e90330be417e881895fb2bf40c981a90e3e0be438d4afd95fa065c40482f910192bf639d82f90e7d2bee0c981a90e4d) (q (ReplayFast.packedGroup 6 0xddc1ba82cb003607cc108851d0a3e15dc2b584f70a4e137c149828d0496136405280a3007203960a180e489b3114425084a3094e216c21a84a710b2215a26bc00f03e6097c01784d909ae15ac2bc851f0a521f8a054c0a701521786020803b00861294250893d071a24ca06cc209094a11b423384a10946129c20683d70bc20e344be898512ea104c06c45e1938e2754209813289e31294250893d071a25da206c46d08ce12842518b4a8267082423684670946129c2f089908153256c0da80d5014e006c25284a102660dd4165840d169e26ec5a482d912aa2724023808100ca13a42b584f101522d1c3ef89cf04ea271c1c6893b92fa02cc49d4b4792aa07042388467094e263c0c28b46969f256c09981b50946129c1268622881b082413b8271026b2cc45bd89c68267256c09e80d5014e006c25284a10072137426f85790ad613bc282852309d2103409a813313762d244aa8375008e0b2c16c80650102272209ac40d12b604f406a801b0072137c2b584e909b615dc29380a7094a12841ba82cb12ba0a444a681350c5226ec5a4895485231294250837106ee0a424aec4a509420dd4165801b138a257416c804700ca02044ec42918942128c5b987df0896114422a8293048e270a09ac0a712b604f406a801b0072137c2b584e909ba15e428281b5129a03ec09a824b0521255e5a9895692bb27145a4895c8c5303543144291803600e426d85770a4e07042388467094e0a444ac89c5169206144ae8b4782e617fa4acc01b0942128c225844f08ae11541d88b4713a50a4625284a106e20ddc1ba84a305220a3422882450896276416c89c4881b256c09e80d5003600e426f856b0a3e13742bc85230a0a13bc0da80a7094a12844ac813306ea0dc416589b9081a08424dcc233045e27241c489c6881b1414005840d026904ce0da813d01aa04ca4acc95b027a035400d803909b615dc29380a7094a128425189b9139e112c5bd837108a2271c1bb89589697112c227845507a526e64ad813d01aa006c01c84df0ad6147c26e85790a0a13bc053824f1372264a59bc23313b126e600d84a5094208bc59b82109327006c25284a109460dd41b882cb0422085c11983b1089e27541c489d88fc7006c25284a1045e08443f1828c92b7029c4ad8b4f1372051406a80a700361294250803909be15ac28f84e9133e24fc4ce8b49129e0dd402382cb05b2019404089a2927f07cc00d84a509420dd41b882cb042208cc117893e929b006c25284a1131a2d244a68375008e0b2c16c80650102264a59ec993071226424c1c14501aa006c01c84df0ad6147c25284a1133e262459e899d1692260c4a74b3d8036129425081f3076a085c59bc2cb06e926e6053895b1351260e1ba804702e60b2c034495b894a1284251837106ee21543ef844b089e26744c18451077a256c4d3851d046a15dc293829316e1260e4ce8277133d256e25284a106ea0b2c00d84a3133e07cc10b83b1089d24fe4d083891345215625284a106ea0b2c06a846d08ce128c225844f08aa0f4c5a4899f13122dc44a7814104de18a6023817300d104c64ee813f04fe006c25084a70072137c2b584e9026226540f28b3b02d605e4271c983166e256a098c13f04fe138a053c131014e00ec49f45e187ae03661da8854814f029c09889dd139609ec00d84a1094e18a44da89a5027e26e44ca81e5167605ac0bc8983010e03642f08b5e9373029c09889dd134a04fc271c01b0942129c59d81e5130605ac06584e28c53029c09889dd04f6006c06a8145007213742bc84ef0a0a148c5b289a48a6310c446244eb810e03a2072c4a1094e262c0f18b3b03ce25d404380e4877704144dc432d801e00c2098c0a7065a273c14080d700361284253899f027e0eec4d781e502d614c401c84dd09be15e42b5850509d213fc27581308a6301045bb43bb8776267a275c17916762d7c59b897c8777128425381b5095e18a2098c13f0942129c4c78131135e07940b583ba8263263c07d813f036a14c409843bb8036047c59a40a796f6029c4e889a5077603540658b7d13690eee25084a3089e0ec405389cb04de010c00d84a7167a26d40f284eb0a4227043ef83bb132a276c09d80fb168f048c3ff452184de006c0f98520967b1284251844f076209bc021801b027a00e426e84df0af215ac27785050a3e13fc127861f13821f7c1dd8995167a276a30fc01b0a4308bc10944eb82d6272c13780430036147c290856b0ab6137c27580390276265459d817913062cdc5af428f8a4e0a3a298c4210269029e25084a30a62029c5a3832d0952129c4d789c716760e644be83790c3d2d1e25084a30a622dd409e832d01ae006c25084a3138e010c139803909b6137c2bb856b0a4e147c27f844b089e11441d8894313761f7c1dd898f139a2cf60918b4a928709cc021801b045e0a4c1aa8214814f028c0538943168e256c25084a716f226d40f281e302d6079c59e8b7d9676260a5bdc4a1094614c25a3cb47065a250c05380a30942129c5af89af03ca078c0b581e7167a2dde59d897c9287029425084a3094e2ddc5bc89b503ca05e44ca8531023e128425381e502d6006c4e880431396274413789a50276250a5bcc1b513492dde25084a30a622d1c19680a516ea271c139801b0942129c4d789c7008607940b58179131e) (ReplayFast.packedGroup 6 0x128c2258457132226840a080fb12b1000e0018113015a09d413780e5139d02b6089898b000600bc00d84a509420dd41b880e505960ddc48c83bb042e129423684670942128c104822f015a0ed41eb851d11fa23ec2bb81ef8866149c14941338af2148a089c003005e044c13a826f0156273a089c0d5000600bc00d84a509420dd416580ab123200e426e84df0af215ac27785050a46147c27480ad022625744a68b490c522da44c14113894a12841ba82cb005e02ac06a801b0072137c2b5851f015a136c2bb852706e20ddc4c6862912a60b6c4df8245051a26ec12f8938815b006c11780a8815712942538855005706d430e4003850600bc00d8007000626d44c580d7135e00ac48c83bb007213742bc852303de162a015c4a10946112c2278455076226dc4cd8247027600aa003c27304de272a001c20f005e12942508007123202ac00189951332002e25786688007129406a801b007213742bc8523005e12842538003048a002c05681b510a2094406a802f09ba15e4277813316de276404982df00dd02b6270855b0a8a13742bc852301aa00bc1b189a88017035400d803909be15ac27f800b04360ec40b68112800713742bc84ef09b615dc26580d5005e006c12781b5015a000c1ce425184ae14a2127c4a5005e12844d483bd134902ae25284a1094e27044e284af10a206d44ce4007805e129425084a3094e112c227845108aa0ec400380ab132e2624123821481570354017801b028200e426e85790a4600ac12389cd04a2097c4a0402b823e006c01c84db0aee132c01580050ffd001e06a801b000e00241278995132e091c4c480ab027a00e2055c02f0036136c26e85770af2132c29384ef00520a4c35680ab00ea0ddc4ba80af01e5093e00580d50036050401c87ff09ba048c2bc89cd09de141412789a68b17095c4cd41ef935e12a40f789ab04d60812294c4af13950d8e4d284af06c60a14128899e877b12bc451439d823e00aa107c02f0036129423684670942128c1048271045e103448c83d7041e26d44c583bb01ae0ed401c88fd11f6136c26f84330aee15ac293851f05260d74054420f8412103448c822f04e2006c06a803909be15ac28f80a909be15ac28f84dd0af2148c233820908da0f5c138802f041e187c1ce8b57076a095c4c4439d805e08bc25284a7135208560da8842841f129425081f3041e272c4e784af11f904ce14184a9073200bc25284a713ba26144d48379128902a61048211042a07cc5ab89ce814f0354017800903e602b40da899e805f029c2f08529026600bc25280a709420dc41ba80a90952129c05083bd03ca05e41ce83890a26026c2c780c50146162a1cec4a9137a0b641ce43bd805e14a40998b7301522d841de47d589ee03a2294c529026600bc25280a709420dc41ba80a9095211c423384a701421bcc1c481e503020b9c035897b137e24e406280890166162a294c529085e02a45b087d48a5304cc25280a709420dc41ba80a9077612a425084a3081a028416c844b08ae0e72099c0a9014e1294250837506e200bc09982e9077609d414182cb0952129c29481e5167605ac0bc84d50fc70e7416c899d12a604fc4a345298152029c25284a106ea0dc4017813305d20eec13a83bd8dba14a2174c4670942128c253846f0fbe113c4d683bd03ca270c0bc8b3b048e0ba44bd808702520c7434641338506029c0548133077609d437987d5923214a2379c4a509420dc41ba84a908e2119c2538b3b03ca0e7416d81808a5300bc05384a509420dd416580a90036085e4d68b4905b225444d9804701a6020401c8b3300c904ce05480a701cb0a0c25284a106e20dd425484a3081a0b64225839d08aa2cec49b826b136e26bc12f82470c7502960f989c6805f082425280a709420dc41ba80a90036119c253846f005e029405080e507762cc40a1813f09aa00e410b89af0266271a26ac4a1094e032c5ac897904ff05e40f2421783e60b2c00d84df0ad6147c3ea821682871294250837106ea119c253846f1342266c099c38903ca05e417440e589521284251844b08ae11544bf839d13a60c7411a80870b21029601784a5014e12841b8837706ea0b2c054801b094e09c411780d9077602944d7899f1676079409f897d02d605e4065894712a90296054801b014e1294250837505960dc41bb822f01b20eec13884a3094e07cc108851d0a3e15dc2b5852709be0a3412f824b01ca00e4052884681cb04fc49a40d984e21284251844b089e11441d887e2805f082405480a7003610341dd827f01ca050c26c851f0ad6137c01c80cb005e25f4050c4a509420e3459d89b0805f02a4104840d077609fc07281430036029c26c851f0ad6137c01c80a1014a032c28e857709aa12a425284a10946129c06c84f1001e00bc12581330de60e3406244d984fe082425284a106ea0b2c1b8801b09b207cc5ab89b90429050e09f81431311136613f84a509420dd416583710036084410b8233076a2cf2072c0a9041210341dd84d910b2006c05384a509420dd4165837106ee02a4104840d077608bc26c852904fe119c23683d7042a215c28e80a5014615dc01c84f701c921661048b5690af09fc42c87e3842a2c14149452984fe082426f856b0a3e2d5c10a44d9845e02a4104840d077609fc233846d07ae129405384a106e2))) (q (q (ReplayFast.packedGroup 6 0x15ac27b84e901d2019c1bb837904f900160028007808200240018b3b12bd0016002800312c204ec4b140058012000c012801b08e2119c25084a7167607940b5818112d225844af80050072001c12680a50159001626d84df0aee15ac26584ff00090026004800b800625ca004cb7b000625ac0048b7b000612a4252893104d6074c4b44009800625945bd800312d6000c004800b0fbe259a005c4a309422dec005844b08aa113c1d88023027a000c012801b0952129c4b0896912e209ac137824b0246186c32981d512d9002625184a116f6002c2258451089e0ec4011813d0006006c13880d9001200e426d84df0aee15ac293851f128625ba015cb430995008e00189628013036c4b740038012000c01d8041167624ca004c003007624dc25284a7005e0024001803b126e000c01d8041008613c401181131351008e5bd80030017010c01d893c801306d43988003005e129425380231085000e01784a50942128c00180090016011c5a88b7300560eec33484390cc500ae017802a808f002c10482770269002e138827504de273c3ef89ba8013000c03e800901aa135459d80a101ad002603e8003005e12a425284a10946129c004800b1676078c0f281e702d605e45b9810500f2198c0628413127616aa005c00900fa000c017801b16e61b7401c84df0ad613a40448065001600ae25284a70055002e25284a11352002c4cd400980fa000c01784a50942129c1048009038207940b58179014a041404f80470102085c1ba8143059604fc03440a589421294251844b16f611540c289d281030824233846f06a60bac040409f8012000c25084a703ca05e4017801b129e04fc4aa8039049e04cc26e4081894a12842518047059e23a4476843b00d1002603e802f003612942508081168200e426e84df0af215ac291851f04aa027c004825706e2039c4dc81f3049e264a04fc07d04a2020600d84a10946112c2278b7b08aa2dc41d889b1014a274c09e8235169901f6001802f094a1284253807d01aa034c26a8b3b01ae25441ba82e70c3a26b449b89af013e135a03ec283000612a425284a1094e02040e08b3b03ca05ac0bc80a700fa033408280a906ea0dc416587e28153006c4d280a9027e2d12066c4a509421f7c4e0837505d20dc203ec0a70102000c25084a703ca05e40b581e303ce2cec0e08283005e12a4252835300fa0e641dd87df01ca25ea053c081094200bc00d84a5094608bc06680a7041e0414098813f06e200e41bb84db0aee227c0f788a2841f128425284a30896036422a89db030b04a42e140a78102033410480030942129c0f2817902d6078c0f38b3b03820a0c01784a9094a119c251846f06a601f41cc82eb0776083c22581470cc604b42ee4081800600bc00d80a70dba00e426d84df0aee15ac29384e9030a08440448065805e129425084a7042a0dd401582cb0036267417382d9129e268c023808100c9085625284a3094e26944ee81b511ee272a108c7df052227020c2c01b0006029c36e803909ba15e4291802f042209440c24211800600bc25284a70fbe26b4015899c814f00bc00d822f014e08545a0803909ba15e429182550013137c2b5851f09ba15e429184ef005e006c25284a104ae0dd4165821101ce00245b64257805e27744d2824f1395085611780d9042a26d206cc22f00361294250837506e20b2c1bb80d8842b00bc25284a7042a2692053c02f0036029c5a0803909ba15e4291825104ab266c1dd824f135d094601784a50942129c30e8669095e1a6a053c283005e12a425280a7126e09ac4d781d384be192a053c4a10946113c1d8802f00361294253861d0cd2029c0e980388153006c271407d803602a409f803909b6137c2bb856b09ee13a43fa807c8153006c0548977129e2cfc27d424f83e6095a066c0030942129c0f2817902d6078c0f38b3b00f325dc4a78079008e03340598934842f04c44d2407d80fa252a107c4a50942129c428884d06ba212a0c2c99b077626bc209825d04a9039e26f856b0a3e24fc4cf40d781aa035c4da40a789be15ac28f84dd0af213bc290861f014e26ba056c105050209ec5988b491395001e14186f3000d000e001802f094a128c07380ad13222dec4c781050cc6104c4c440e780062cec01784a9094a0a0c3798399015a25d44ca80e586f2197a056c02f094a047c2e140058036021c08f8027000a0432055c13b166902a64bb807d86f213aa001c00300fa26c40178b7b01130eec4d784a5094615ec331407d800600bc252847108ce128425180d5011202a41ba837101560ddc0568b3116920b640c28b5d0d5201f45ad8173105e10e4415407d894a12844ea895d13b20e34273807d130a15dc3ea40ad84122cc2054c0a90502277413d89ca81531284251844b08ae274413c89c681130354001802f003602b405589190072137c2b5851f09d202a426c894d015a000c06a801b005e02ac48c803909be15ac28f84e90152136426d857709ee1294250837106ee0dd4165835308e2119c3148957071a0e240448b49030a252c28986a901d102264bd89bf0112039c059893881531294250837505960dc400d89d512ba0e2459b80a8815b035400180ad005e129425084a3094e039408981b5109e1f744284113934a00bc25284a10015039601784a5094e00ac4d440ad8942) (ReplayFast.packedGroup 6 0x2d453441d383a60b04078841714da02d452942c186f2299c05a8a4c83a72a8452f8a43082e02dc0788a88817701cc00282eb02560e3405d81df027a1684303860101460b0413886170392074c55042c181ea106209ec06d00ea01cc09e82c10386074421d83bc858301841da80a3090e054c14781b714be2a5c52185150a2e00540ea8179032605d4316858707ae04ec150830904e227ec1988639007600a413c836109f904f61da806d00ea028c54c8aa1027a073c00d40bb800a01b405d80f10139085e1c48a8883a70c2430141af884a181205dc1e700e60014175812b071a01b403a846508da028c05d8607081a298452389ff00a6014401d813f83a606bc013813f09a5074e08f8115152502ee03982eb08da02ec06ec1970b8902ee24381530146037403982eb00c2001c0db85150a2e15c40ea852f02d205e40c281750176065c00f85c105420c141618331153227fc24f82b1070609941ad8357027600ec1208453042d001e003807305d601b403a81cd039e006c182818d08c5006e5308aa9148e27fc0cb816d002a006c01d80271526132c08d82c103a62abc13b83cb154911b62d085ad0b520c140348467831a09f42cf4465800a119220cc5a1081a028c20c4465813a01b220cc41914c1118e13e85f088bf0a8418282b308332a3405b8a46800b04ac0028b2f0831113e215860c887709c431c4439853a09aa002c0050256106620a84aa878f0f1c304441588fa11ec02f43c7832618ba1dac1930b490e6e1ac833085270ab406a412b871a01b4039839b076a10541da806d00e6015c1c681df01d60a4c1e380c1018a012c02a834302561814214860c8257054c243818d0be217bc2fa85f305420c14159852b0256107c1cf80d90bf1105e32a83050cbd105620a80eb03d510560028057078211f402a809f09560f1c23a834f0686036420b819307ae18ac31784150c69105e303860b0c0a18243088305082b092c5678ad5036a2aa2206c607060a182a1ebc62d060a18c21e3c34901da03121e0c3c10c02067c2f543c1832606342f643bd87760c1431681c30c0d0eee31881c30c150ed603683b501d60ede30a8637031e17321dac06d0182015430a85fd074b06242e6439d89920aca1cdc091012603021c6c38d0bfd0e66108836908ae0e6a1c6c627032e16e21c4ca5f016e290a1bcc0b1016628ca0fdc7690ebe07ec3a64113803e03e408943778afa15b2016c4cf005902fe05f81ea86eb075c0ac807c81930d3c064437380aa027a1b8c3f3093d0d9602c809e86c70d1425540a9868a02a219dc2ab01510ce61ac837e837f055c0df433788be0ac219ac4a309550cce0ab809e85d3055417440ad855202b2175c2a901b50ba624e806b02fd0b2607781ea81a70d0406942c788f62c32162c15700f90b0e1508332858309ec0e94293869e03120b3c34101a904be1db8167025d0a461d380a080570d240644021802608a4010802b00510a3e54f8a6b016a294201fc2ad067a0d940694031807e005c1338030851b0f041e3847885030ea423c427d88fa12aa0b9c34b165504361a684aa817f02fc255403982e600e44c3810c84eb05545894273857e12aa138c49506d20392137c3490955095e22180a484ab036423a809f02110946226824f8896084e1d380d880cb003c05980648157084c055421783a60a3a10ac1bd0261084e2808133035d02160428026842312541b480e6841f0a840fc82b0830701bc24e817c82f705ec2358182800309c4000420987b22c42001c003125104461228b0a804f006c0134029803600a2086c01f021900860108212821f007c0874063803e044200ec01d00c507ce2b9856483df15cc29b41d58ae614320e9c5771301044e2bb8112837b146c28c41bb8a36142a024c54f009106162a7854c82f3153c2a041698a9e13d20b3c55f0aa904ae2bf812a8247151c09141438a8e157209fc5470a2104d62ad85388267156c28741318ad2118a097c56708c504ae2b08462824715441d2404989ca0122006c4c50019044e25f800c80cb010400d80648157007c055410589422cb2074c4a10975039e25084b881cb128425e40db88f60b0a06cc4a30831035e252833681ab129419c40d3894a0cd2066c47b059102b623d82c4815311ec16040a788f60b1a052c4a3082d02862518414813f11f40b3408988fa05a2040c4a7037901f625381ba80f3129419d40698006249a033c003125501962ab8026808f023c036403981aa007c0b98464805f0dc41b982ad067100960028b3b094e12840f18025000a2cec001891d123612a425180c5122e02cc2d740258006247c48d891d095212842518413125a031448b844b0166051c2d1859c800b001c0028003124100160128005036a000c25184a7124624b42098622804b000c4918005036a000c5bd89250952129c48b826b04be186a011c0031245002e40c87fc80131564018400792d2258c2088024800b247c001c0090006128425381e502f2001459d8b5880070014004800308e2119c25084a7167607940c0895f01a225bc5a4840d001500160038005094e002425081e300060094251800b12c604bc095844b028e1752002c009000a128425381e502f2000c4b4800b129201fc2508009094e07940b581e303ce000c00d84a516762dec4af896b04de00e426d84df0aee)) (q (ReplayFast.packedGroup 6 0x27da00ac38d000201cc002861502a60184001812b0b6200240f281af0cce028c0db851503aa05d405b80150b9a047c4f54015807a04ac000807300da00142d880b7071a18540a98061000600240f281af0cce028c0db851503aa05d428b81790a5e06f42c4801513f227f409d80fb074a17f402c865905420ad40988049066207c400b80d104f2130200ac12b082a00f400085b1016e0e3430a815300c2000c0398005001207940d78667014606dc28a81d502ea142424a84a103ce01b403a800f023e009c26584d1026606cc0ae816102b6017c1548479073e07cc15282a7022500262d8861502a600240db85150a2e07540bc8b6b0c2a079c036807500e60b2c030800714be024c55089fb002a05d422e847f09161a040d780e50cce0d4c1984015948600ec00a8a970276047c07d8027099613442618133026a043c0d983b100a60c5c119821b1539002630a80730146199c156803f02ce06bc03c866d16d619443408353051e0de458f825d0b0606141c0400580020eda001c001071a000c30a81c30c6d000e0398001071a18540e88681092a07040018667025616c405180090032041408d86790b9a00140858a908033000400485e7084e19fa004c1c116d60062002c5e7029204b412b867c800701cc0d7861503a21a02000c12b071a01cc0018005008e000400f801b0146013400481af084e1992004c1c100122dac05d404d8ba617740e881af0bd1006e0a58073009a12540e080e505b609c4036807516d6006c30984270ba5006e0e681cf0036033c213842b0ce5033e2f285df060a04fc2ed404d84a202940dc401f80020e340958005008e070400f8b6b009a03f40e881970b9d02ee03980a301b901360e08073092a06bc074810504ae115402685b70ba6183c308860907ce04b40518a9a809b01cc24a81c1020a046c0d780bb036a028c2e1804d0cc102ee03984950382041408d8257017619dc2e483e702162a5205dc1cf039a01cc24a81c1020a046c07282db04e201b403a801b017604b40b68a908177177c18785d8803f00041c680730256001402381c1001206bc1388257078e03d41dd80a3003e070c31a84210bad007e2e986010c22038c0968a86800300141c680bb028e0004004c0090c2e072430040098386074431c4001800602ec08a814708a204dc039838d0256001402381c1059612540d7827101ca03a412b83c701ea0b9c16d845708aa028c0008611038618d2000c3bb01c20934125813d06960ef45498a8d154a291c5558aad003e0504067803d0002002209ec62b03861812070caa915160dec55340dd81c203741ab82ad05b601e2070c66903a2182206ec03f067e10340e8866f060a196a05dc005038200340a6813916d60952002c12b000a011a026c3e702162aea023c5a1032e166a002c005000604ac1c6806d00e601340f281af027a011c04880e104ae051c06e81c501fa028c0a981b70a2a14bc05d845f00b2065c2e041c58cc610842ee40e1809606bc0e280e10c12065c2e140e180ea07d4070813f8696071a070c0a303ce017c0ae820f0c16103454689ff148e0384007813e841f028c0a981b70a2a14bc0cb85c508be17020fac0a30c2619ac0a9818d036e17ec28a80590a5e117c32b41c5835e0d141a381c70c2619940a980a3036e145c0b48179017a071c0e28664838f1094211864c838b195c3278265058503760e280dd0c15071618e8398835f0ab41b58078827b001402681e5035e095c09e8147032e16cc21085c8837306e433d84270bc506e620d84210bc906be0028149003304e412a8018827b113c2e98139028e184c12a812388361842026c04d03a503f622785d2809b07ac023809f011211d406c804c80a30fcc1f585ca809b041c00cc147001b0034211841d0cf50036338841b0ce500160028601035216da002c12b076a077c001812b071a01cc00283c7055a00fc03c833f06820b6c0c983d70c56294c1328ad4800f0b0410b400582a601b403980a314862a7c0db85150a5e064c1e08005063a0d141a3813d0c5a18ac02582a104c60ad2002ca4301ea18c454480b714be024402c845f0c59000e095838d00da01cc002831d0122024c003800303be003400c83b50146085a00cc5a10c02182c05180e315110036001800700da0014049809100e60c6c18e82db02560e3403a83bb001a16842c286070c02028c07181c5038e296451d8a8b151e27dc0d4805104f200ec281400d871a01cc002800303be0b8416d819303a2039431c4003800a01cc16d8007000604ac00684670b4100361c6806d000a0244026800700e60b84049831b063a0b6c1768061014607ac0e081e501ce003414e81b70032121c309826b035d01360a7815302a2027c2f540198a2a15c4297849f04d6006432b8645041e193a00cc3f7084a18ea006c0a3088611140dc8153090e065c0db85150a2e07540bc8175003e14bc2b8849f0b820a8416181f305620acc0fa80fd0756103c1d98019009a048c00641b98c0e180c308860f164e15bc1c5853d0372104416141d3817617ac0d185b6817706340cb85b4800f01b4002807301260244149812b0c1216ac49781d2800b01cc149812b071a001405d86090b560f1c00381e50942074e0c6827d0be5001e03982930c120bac03681d303a219a4138865f082e001c1abc1b5149e) (ReplayFast.packedGroup 6 0xc1435c41b595a22b5c0da8aac82270c0c089838311c10836151835f04190e7e38e83590e3d069e02a808883230e7c0d3818f03221a520d3c6a7034e1ca21cfc8150e8e0654357439b8356064c0d4868887330d3c1364369890623d2185c39f07350bd61cc836906160bd444b43a586120c54363426584ca222417e88d8873f0e7c36882f10d790e7e18582f511290e6e46c86cb05fe22221ccc8db0d9a0bfc44643698d820bc436942778312062e0c58694838f071c3f941ff83fe0e62020c36901810086020827700410e660fe887e872b10ac3c3438f85420a8c46d438d88c20cc21c4c73903261c62141c49d165107d614187e883e707d40cf81f283eb07d43e2425d84ba1f920f7c2a303de0cc2169c48905460d7c5b384b48217042c56141ef83de0b4a1c1c31111190e060d4871686fb065c34f415782ae0dca0ecc04b164102060ec808086f7061c435437985420cc21b0c2a107350c0e181811286b70c14184830d0d710c0e183830b115506760c6871e825704ac3ec86c1033a219a173c30305ce061c0c487468607067c0d1818d0e25044e36b86c106061b32087c361021e044c1ad436186f60de41b0437b91ae238417e888486f30bcc184889086c322ac17888f086b7236c17b888c86af055c02d809e865b0c4c17c830f0d690c5e18b8301062a224218bc6b905fa1b3a173c72903362052167c285061e0df20eec283031a067c406415984320f4a0a5c35d05f2052a03ec15903ba01f20f7c1ef0a7d0b3616683eb07ee22c2166c90507e22302141c28310dd097612e886c858f06340d187208587126423c42c1853e23aa129c253093d0ad638481970f6d0ac60c68788854b0d1c15242ab89360602153c78508561faa152c29507290a4e0788396851f0a3c149842b08521e9a149c7a9085a232a147c41f083a10843d24283830e20c213dc263120d09e620f841d119d05d60cf817484e3068c39b426b83521c0a132c2f306122252131c42911a509760c3882c84a715bc29e8afe84a30ff41f28774849b0d2c163424b81461bda118c18d03461c9a0e3c1c710e9085e1bf854b093d083e1f583ed118508264308193103507d60c6880a83db07b43e341f383261eca0f8c305061222a20f6c1930f6907563df81cb0f55073e21984371175044e17c830f110504460898110839b065c3da41c78336067c3bf41c58a7615220ddc41d10a506e6039809a82d305a446041b386060bbc44a41af86060c1445a417583461d0a0a0c1970d2d04be0c681a503461a22096c2f711b1043e181830505de225a068c7cb0f72064c3fb40cf91ca108c47140bb9222108c4834085810a1fac20d87ec810b108c20e87f080c709ec0674039828200e2022c28302e900ee11a810e806f04b4097403588f602ea019c347003d009e01d832c803b076c068401182e201fc08f8045002200d400e80370066018c27c8026806b004408f84ed1612131c2688063006a0212065c0cb035e109421188ca835f032c482842911a1032e20d80ca82f312342428489121d05d6117813c82db05a429888be82d310d421988b882bf057c1f083f90ea9057e3ad83e31179044e0898208825704ac3df81a50d5504ae0cf81ab0d3104460898a29022228aa089c12b0225056e24e82e7030100b60ff81fd0e95003e007802c8297120458084b0805b00ec016802682870a84158413f871e12aa09ec13d04760904576413d95b2091c56e413b869a0baa087c22d021d04d6118823d142504be0978adb04922b72097c23f04822bba096c229046a08cc572412b846608bc11a8af4804b28841128a1a80470094011411b9446098c4f44113822609141238aee82272bac1248aec821f089c50b410588fa2c0a07ec3d508d20f4207dc0fb13da277c05989ea81f703ec4f180b513ed03ee05b80b113c103be1a0827c81c30d2c13e402183da008206ec08313e103560a3810681a3125c07440cf84a610f40a18524811f023c03740cb883e107446640c582a6028c58c40c1888a124c07340bd8906127a05dc2a9093a11e2049c49703b60392030c481093d013600c8147080200640a38093009a018421185c680c3065c211860c809b01e408a8061000219e430a85cd091e042c0a98abb152a29d40ca8189036a16642fe8abd03ca19d41d080bb035e199c05185b100aa013205dc6790442197455f82cf059a2b1c09784b70862029433e40798032051c03c80938cfe184c0cb85ca80f301941f583f90b8d01962e683ef0ce9018600c81470c4a108c310404d81d6030201ec0f103d5006601e80190bcd01262498104808f011c51c825b1469011e12f826314f100fe0658064802b0d1c00a403d807a113c0cb842b0b8d00f62e981970b65007e103826c8037298c0598a2e802b0a541354009869203bc0624003867e000a002c1bb0a65000e15580d4800300141c6812b0002000c00481e500e606bc24a85b10c2a199c0a980a3036e145c0bc801508ba123c198867906a6039c2238445002f19f420d867e802b0e34001812b000201cc00285b10c2a054c00481e5035e199c05181b70a2e05a400a80bd148a29040258017147a0954208867c803310ac33a4017809603fc0af80890bf900561c6800100e6001430a815300c2000c09585b1001207940d78667014606dc28a81d502ea00542e6811f03d2)))) (q (q (ReplayFast.packedGroup 6 0x2841f38752817b22d40d782108143110c15080bd0ade14b429e814304c20cbc1a980e708d20282108c2f3114a0844449443b8852227221bc4a104f90fd61f4887d084621e21f4c425085222ca0ffc88d03fe22d21efc19f0fa50b2e4318085033e230a029c0531119037e16580de83f707ec4f2408793ea021c539407b80fe01ec50143dd868e09f219fc1e503d5029e02d80a6819b016c06642fb85f60cfc48183f511790cfe1f483df11690bee3ad877907ba1df2022c04514520cfc576425585f6025a128cabb023e2842116c47508d604541e940db828e1022026c0db06ca11ac23a805916422c7400c8251022a01340a3840907a5036e02c808906ca11dc06d834b01aa09540654045808a08b451044358e5e065c3fd43c788561e5a066c34d019902d638081a90f7d006e05a801a859b108c3eb420f8fa6063440d40b7859a241c1078910816b02d405b80b11479019623d810f13ad01460288065118e0f1c3c041e3837e078a219c433086a21ac0cb873a886b064c0c7876c88671c6c41481a9101110b621688370e4206a4407442d885a1de4218c18f10e110b60cb81930e81109e41f8877038621720fcc1f9084e1bac0cb86f4884f063c0d486f083f31b7c37281930dc1011e02381f9146e099c53e441990ee20fc0c787808573065c40942af85720aba208c35906aa22621d2cae71596104c56f42fb83d22ce40ef8155092e0602165c2cb05c222ac17d86c0860f1c7c39483050e310c061d2830081bf0b843698897062223c2002c0051635013e06f8307009d0f3637684290ddd0de6214880486ef0c1458d41c586f207141bb43c386b206da17ac1c305e90c6e40b81970e910bd605182a105d7150c1dd41b7814606da054c2a901510b460e183ba84e31d8c211876484d709c40cf826a858720d420e883a84ef21843e9819f11690976151835f05a1094618d8218845b08b4208423388f60b0a0bfc49702fd05e6240817882c3058417a422b831a09da112c3f104a1088e44788a306ba226a0f9c1f304b9037606e8223046608ac1128a1681bb0374175823f046e2872175cad9048a284a06ec0dd15b50a9e02c82ea8527128408641c781460d820bac445003902160ba8084830f0d141494175854e051c0ba40dd81ba2baa0bac1c702ea1c2c0d487c881a303440c38813033e20fa0c3c187031a21da1d2c3a5121a10dc48843a5886610d44854301921e2454218891285fb111c148416182c20bf41d2416182c20c04186888282c31acc17986b482a305440b0438d822e06021b4c41d0f41059e05183ba81a70dac15680d2824f03642398166823b049c08e425f8d26108c34741318742123409841b7964a16041c5853d071a06da0fdca1704be28520fcc04714ed00b6016876303f600b40fc8752805b00b40fd435b88860072072c49301c907d60ef80e483bb07740fa41278242049a08ec127023e047450340e9888603a2141c15505050376111823b143d022e04580dc85d70c6c175431588ea11a40be430f89560a6c1a3829c86070f141e68478845f0f0c1b44223844628641178ae08447088c1148a268227044c181835b062a0c3c36442dd80ba2c8207cc2dd05aa11e206ec0dd140201fc53840dd811a037201cc0f90071049e0938ab502522812093c125024e283220bc4290f3110564408429116d104611782231435103e0d4863487db067c2da42c385520b0a03cc3ed00f20fcc1f885bc846b016c207407980f217dc1f681a30b8d01e61f685c700f206a43194079846a100403c440f869a031a09cc10902711036214841f0ce110060838274801b084c00643f986922c321ecc4290b2508d61f6814700a301442e383f90ce5014602883ec82ff076c0bf41cb840e09a2017c4a5005d07260e481cb0bfd04f61ec82350279006e00d8a5a816b292454180b514c50cc6151833087ef02d452543ed8cea0fdc33c864707da19fc1e583fd883a19f21fdca090826283a1fbc3dd0c8d0e561ca87ee875f10ac37e4337866e0eba1f7c4230fdd0fae0cc86be87cb051c00c43e3864a03c419043e1830e207a1ebc7af032e1c120e6c1a30399010e0d187188027010c009405380a61be21eac42910fd0f4645a8423118d043623d810c814f0d3405343cb88820a421e4c0b7016228fa059ca3114ba02cc532415f82be0f241e5877707c21dd21e5c3db07d61dea1e4c3e707e60fe4480415f82be1d6c3bc83ed0f01057e0af88c7078f0fd4484415f87f6057a045c07b010e022c4f943bd868a2caa1ddc153036d0ede035809a876b125c1da438f82aa0e3a1dac15506e62c840ed836502fe2c1c0f543b380b62c82077c4a501dd028622180a0873b028c21f433f84522b8a19dc39d093d00a619f833a802708ec009802886ff11f413742b3902206a439240b989420d8a027c2a1009e0acc27980b885270c7c149437781c60dfa113c37700c107b601b8a19044e28aa0eec1dd03d90da61e4847882f305e41b4437d835a0df2138c2710f8100be01780d6832b06540d087ba875701bc0c0432b8716158c19581b6871f045c141417b964605540bd418380d204120bdc18302f50e0e0c7876e865b06a40c9872a844f089c50f42c1871e0b0446e431786261f9c38942e1865a0c5a16bc2e105ae11e2189c1cb03a21cb2181c3030d660c4c4424303861a) (q (ReplayFast.packedGroup 6 0x48610c80dc808b04a414a8121008904a6094811f04a22b242098ac080fb01f4111841111590a9e1ec8594854b0f7406541cf800a1052039c09f00e6025a0b6c16d039d01161fd8a0a807700ec0224295944a28442098a2c804b00dc012429195e22ba42098acc84ef09dc18882f70da509de36b82ff11e1097620e86d8839f073c46441b3876a0822096c12d112a222417788a6825b04b40d982f111dd04b609688de82d305a44624225844a0974159426783521c7a12ec193044a065c3a1424d86960a9a118c1970e6d028607680a0844b107421640b5816a0bea0bfc48904b905de0aa817e80e705dc039412382460b0a09dc05b0275085656880ab158908460cb82310f71083e1088199041d084639381ad0d49083e0cb8692841303c40dc41ff95f60ae43a241fb8e7e064c38f40b381660f241fb8a8483e30694388413d890604f20f2c19f10110746196831a835f06bc3c8841d0f2506be210842b106506ae02e809e834b065c0c9872c827b12142438826807704f401d8a13047228720a1c1430736066438941438d16064c3444127824e06340cc8686824f1bfc0d28688820b063438a40fd843203f2061c147010102f6370872d01461cf205ac225041208940d58752810302d440e81970eb1014e04088b508b6014c0a38081103e219c0c7875a8103014c00280bd00fe02040c68105024e1f6c3de87d30fa21ba40e883c30f9e051c0614127820a02040cb80bd000a049c21a86e30eba07443a883c30e9e10a4077874a824f0844040410580fe00140f281048103206c029808100fd041601e821481af129419e827c81a70c7415240c388560414077878281530c6405440bd800a01fc10a80eb067d02060a3845c80ff01fc0c981970e6901fe0ff880280fb088c1ac835f1121014e1e88053041e01f40c682cc80fb01f410740538102014c03f804d07d602d621181fa80ff020403f81fa810301f40fd405387a2014c107807d049a014c211820e80a7020405a8429084621f40938052816b22cc1fa8127087d02061e880510186035c00280b508a2099c04080bd01a60c3421181f10d7e079401e40bd83a20bb4443889d0dee06bc18681b70d760d4c07880bd072d02d6040848708a2054c133806103a215bc1c583bb016a108c44581431141099e0028267116d092e25183dc818701441e880d704960014040819703321d4c13383f5069e09dc06186b284ef121c21d815303a2050c35b80c381d6030a0a1c22700c215bc2968143075a0caa133c4231191092e1768009022604ae0758055013902d6125889c80ff064c220406586aa0a8c0624005816a01fc0328641085612840028267020a0a541a5835b04fa04aa133c07f028e0192095c2b10f05019603280b5916a0014250842902e621fa032c005094204ac032819f0169019600284a100ca04ae095886080cb001403280591642064c0ffc1a90e29019600280650d7612840b981fe83570f9c457412b885205cc42f406580ea04ac03288b5000a128413e834b07a9019603a812b04ce0014250827d069606ac03242678356218212dc345086d09360c687d6842b08540cc81970d19085635081ad0e2907ee108881a82370164590407f800a09341fa407780fe01dc4f74047808e01fc0fd811b04b6099c4f34103945601fc54040d78206108c46380d7103908261f983db0ea9020640d807d88462072002c07d0102001203ec20910c201f420e825710c50826104807d042a0b2c45a426187aa22d210ac20900fa0b2c1ef4209837e00120ffc4290d61057e23e83f88207082445a40bd868e0fd203ec005017a108c43288c700fa10f2027c8c710fe07fc02788aa817b001445a8861032601f440d4053883a108c4604005800a014c05e82570682128413e810305e6107404281a30ead040e029810304ae22c421082608207001402980bd04ae040c07784528207001405e80ef04ed02f602980bd0206095c02941058856105a05ec87904ae02f2081c429065d014e029864481af064c43240d38846222a061c05501850196214885e80a7108c00288b300a60d0406b841b11622c3406982fd0642057c1ff806481af0d9c1a080d681430154064405387d221e2027c28915c1005610a82d0800b110c0028369110d00160508447000a00541828646802b005431f400588860a440828443078e014c0028447009e110c22b805388020062002c8b50f461f640298103000911762158788820b0284223804f0886041445a845b88561e8a082c4a1020a115e320842b052a1e0c1ad82b0878f0f1c4224443888e051c027436988561e6a027c04f088e221c20e825711110a4644e842b0f3906be0d788a4809f0a4430c8447009e0282165c41d04ae0b2a027c04f04ae1074461886303521d5a0e2c3cb0809013e44e88b510c222941ef83050942041437b80a3009e071435d835306aa03044498193071e206a148c44701420a441b4845304ed0da625083dc852b10ac1b44291852a110c22d82910809114e20e82ca800b00140a8445188762112227c4a10209111e32084230c8911062118864887f108c459841b116110f60c9881c8877108c42440a187ea028443c8257065f107443d42f3883a230a130c1470f3d08460cb8752814310ec21483f5110e028405ec41f1161028645a8443017a02841e588ae8143) (ReplayFast.packedGroup 6 0x10041f28011806e004414e81ca806f0384008c01300222c840418297007600dc01f838f00b900fe0098083052e0044590803b006e055423e805d076a0ba414181c103ae0c0c15682d5007e0efc03d403f8c8e18642d3863f0c7a0f0c324403782aa11f4154821b040a10240448303051a0aac16f80370b7a0114321403b81060a5c008801300760e3c5908407007e001404e80ca8077004c0088b2101060a5c023804d040601c401d83f480e3020c204404780ba055414b8089081200fc321841b0c8900fe01d807d02210086100809480230084041801104360464100808080430044041801309320084199809f022a11d40278409079e08b401f8001013100fe199801305be0b6412a80e5049d00b607d811f016500860088083081200b4010811502c600fc0df8052807f004c041829708fa01ec04380ca8043045408e40118106004404f847501b2032a008c0110436020c008811508fa09cc0404011809a045404180130762011c04f8409045a0ccc14b805100a6081405682df007e01dc0108a6f158600445144047809a045400982a901060a5c23e81bf008e058c044807900020814204805301e600ec013828d0b2e01142c64047809a045414b8409023a08142c685bf0002011a016c29700a20804016807100e62b8a027c3290226013a033c05100cd01a609d811300d102360468329006d013e204804e811b0aa4053407d857a017203dc203006f01f403d8249047a090c50b402583da00dc09a8024807f00fc4fa4087894612641d380f907a5013e14b8201009d020605a8405052e00ec0408071103e021c08588bc8113128c1d3823280fb01ec03e823f046e28a203eca1b048a2b8a039c073050a0a2c3b240738ee20a1c3b0404f80f6013a038c0810eb5004e03e801308fa01c41648073064a0ecc597826e80e301c4190407d80260224102807c811304ac00480890305013e040804e80fb01f400980cd00e605840c1407d88fa004c066807302c201a403e84aa809f0a5c027407b80f6023411c823b14550236513824115e901f6041801306920a5c03980cd02c202ac0098349068601e4204807c810f231c43f8289115501ce075805500e5020e06a8086807f29fc11d8a7a8053040c046808313e9008605286d5050e1b0a009c021002611f419a8029057e027c23a80d8805300fc009802109460ef404783cb0051023e01f81c5004100fe009808f0042128c23e8363007e0812047c409011d00a602683270051023e01084a3002611f41b18071042600a2010c08f162611c4009817300420a3a055c40900a201ec515823b15e9023e01081068113022406f4021828e004c047802108fa100c05a80aa811f051c0108013009a100c04780b5043a02dc088803f052d02de00280df08922be40b681688053013405a8028807f0d2c21c4029805201f4044803e80fb001406f807d06de2bda055c06706c50296142828b0d89023e0098071809a0c9a010c01308fa051c06d805100ce0d8c01080711642027c08a846b08ea0562038c47d04e50086009804d064e008414b807081130b8413b40718026013410c80dd00de03cc045859080430d2c13640138026021c06a80138812004c0b0802107c60144515808f04be047c56282dd0229004e010840900a2004a01ec68508461a0a010c03d004201c4045840902c2014451581e702ba0b7408a8133023e2b12010c03d00420224109809d889a029201ec409064a0c8401e81c10042092c23e80510426080419082ed094604fc052842f043e00ec0e784b304c1025601d805280f72b945708247143101ce03981ea804301ec010808784ea0f9203dc0d50041009e03d80868043009c010830b02e2102405b808f0db61b443658691053e12140cb833b03b21a8a047c071020500860b88027081202dc009802101130ed40dc4021804205c401380b70812004c04e804b00ce02241ee8201011e099405d408f88922be401f81688113112405b8409025a2be41808179093e15bc2968169007e07dc15b80ce804305c401380b70812004c0dc83b102e2009c05b8409002601d410c82070042099407e402194562acc5778af300422b9201fc21f03d900e610c81ec804f02ac01382dd0836083a013c079004e09d40448409007e01d40788095011e043c5568a8114562ae409281e9022a2b5c01c8ac4807f09d403a807903ce0454094811d040200b45588a55143600fc5514129962611c413a83dd0251004e078807502920c8409b801280630a541d282290521009e0b58171020e04dc03c840900ea004e103810f14ae28ac0098ae5099a2d54018802715ea096414b4171864205ae03c840900ce0a92099ca81158a05c410a40ab815609740388161064a1024028810280e30b7403840ab881202ac078810f064201440f482c5036a06ea055c05100ea10240f3815d026606c408b8223041206cc0b5830108922b4c5648a2d023e02aa111c0510812019c23e83dd027e0804130821f007506c60f38409021e0c84515807502ba045c0948ac502d6047c10a41338812014403380fd025208241ee820100ce11f409f82190076191a07ec05100ea079c0ae816b076a06c4103813306ea1344009803d0446026c225827f01f9088e033847d040e08641ee813f00760982009c10f06422b945158013053a2bd2094c3210371))) (q (q (ReplayFast.packedGroup 6 0xcc008403d828e06ba01dc0010045006600c818d07ad00e601e8039007500f60008023007300441f280ef078100de0d4880c806b065c0c683ae80631b9c3c7878b0f1a0c141bb836101620ce2008c011005b10a4000802d032608c2016c381100900462148010805300a40c681e480531f0c0c987b0802300440d1818d0e2d009e18f83b6804b0b1c15a402388460032008c0110e0500860978127035a050200ec01d03520fb200ec5ed034616ea00cc0430f5d0036108800c802f07340ce87068023065c3d6400d8e4e0634386400b871206a40cb8806800b0034227800d0022008400b800b001a2c8c00c817501820a4c10180f7054e0ca40458b0f006e001200cc019002e002c006814d03b600740bd40198042005c01a8021001600345918235021e080c0134017801a113c00b800b001a2c8c24b8155094211f401281170032016c0c083ab04060ea414082d705c60b94073845500450096000814c8043057c006401784ae0064006800b094211f40a681db017d0036005800d076a00a400b811b00d600840608041088a0dac03c843706a2084c07a809b000a081c16c826908b200c42e4840f0cf90086006800b071e005e0058029001a0ed401683cb004a03bc0108017081a06a4315402580160034014802d16420164012803586da0302012c4370182128423e83dd070e0e141018024805b002c0148155001a125c5908059022e0604110809104ae00b40778034805b0034005849702aa045c0c08091094211f401682af050100d6101802d880a008a014c00b001a0ed40a6400d8052002c0aa802d001a006421b805d094200d415f82bb078a0ee4011401d82aa128423e801d012605dc171822e801b00a40058155005a12840068041018210dc00280190556056c0d582db02e60afc01bc29901b90036006802d822e00a40058155094200b40d5803504ae0ea2016c00b092e05540be81db029900a600c800b0052017424b81550756045c00180c104b60db2013c323004d00a6006800b00de125c0aa838c804f00142048038804b048400240199642002e0df800a80230d0c21b400b8002002c227801904ae00440058015004a01541a780c6804b01142168047032e0de200bc27904f500560c88013828606a41be400b8016125400983e5002a0dac0fa4015802600540ef8048802b005c112800b004a009c126802d007e08943be87290ede123c1508014804f005c00cc2250032013a012c0010052005e009800b092a009a009c001007a004620c803d0846013a005c00b0022012400081de8023004400582fd002d004600582fd0025002e0008011001612840128037044a00fe01f841d0ce900de112877f0e8e00dc077841f0ecd0096112804d07ba035c1608025002b08943bf877d0e521ccc37287470ede0e8c0a980a30029009613c803e80270004112401184ae004401280ef00250046012805301de0042029c025032e03bc039805280a3108c41f4025800201440058257004a013a016c02d10d10146000805080a71ddc21287628023004441a84251041014612b803d885a00ee21181fe801700040018053029e11f405c800b009a00ec01e804f00a220a441688390de20a8c1ce83a1162d0146028807700fa013421980a305460d5406282eb0742070c4394051809a1ca4032876e809f1de42188836801711f405c804f00ce002c028819700e1014609e806900a207e4051843305f20a8c1aa81ef02de0baa005c1f100f6002c036407b832e07c2033c1fb032e019a029c00300a6000403d407d831e1bd203dc365032101963be876d0dca0e840324077870621b201dc86f00761dca029c04f0002014a039c42904e1014e23e80b900a6019c034807195fa01b609e83710ade14f40368071035220241ce87f880e312840b983cc80db06a44054069827a1c7438986df0e361c8c07182f906aa0f6c10b406784ce2032029c1970326066404f80590d1501460c9873c809f0004216404d809a20a42468838809b123c24888f2808f10a439b4045835210b40c984290e2d00fe112883d031e21d201ec7331002063c420403b831e20c201bc76f0ee61db41aa876f0ed61b9439482f50e6500b6412818f0ed500a61128190804b108c48688f910ba239c484883f00520a7c01240298df62174213883f02ce23fa013c1df01d100960a981bd0261008e0128004803309e4131401380262424211842911a9004e2128423119d004621484231045003e2518172800300040048013001e00041d98b230022020c007801300020ecc591847d040e0e6418780188043171c20e85c880331024046863b08521902007c001001e0b24597800106fe003e0098001001e11c41b9809f00b600461948068801f00640a38019026e0004057801102ae0d5c20481130652014408a8a2b158a047c52b800f00da00a2008c00100260044075804d00aa04ac04b80c908120b7c14b80208023000423e8b03021a013a000c02300260004008802701e20b7405483dd0409009e0008011002611f41b182dd063a0eda000c3e5002600440288409022a0f7423e8363006e0004199829b00a6008403d82df063a009c016403784fa11f40f4839307220b1403d80528003004400981bf00022d8c02e402d84be00b401e4011802200dc0a38164806f00442048066802300dc0a38010806f) (ReplayFast.packedGroup 5 0x7c010801300aa03b4015401380020072006c021001a0046000800e801b006400280208017057401f8009801e00240a38395001e000c0c480388013003c004800b03120fba005c00f004900260198037001900160048005001d00260018011001600240038429002e09aa005c009000600440058013061200c2009c003000e00d40d380ff00120044005804100620fc40fe80610ade154c29683368013000c00382350006001c1a6803500ae0044020801b081600ec013801305f20d741138023001200bc01e400985f201842ba818506ba0b3c2b685350296089c0a2848102fe00241068b150416018a009c0030025008e0118028804b108c0018836801b003400187450e4e064c3c0401d80060092004c4850011003e007801c8083000c0e8403f80060b9a019c0330fed00f600181f2801b000400687808077000c00881dc806f000c0c4883e806b000c00ac0110029007e00a8001003e00d2010c0030c29007e03a8037000600840ca80030042007a01cc83708561e540a38050806f000400a40358006008434e822b0d4d0036001800c80671fb4019800301a10096003842c801f000c00780248067000c007400b8006002a018c00300fd00a60ea87da804f000c01487e106f620a2011c0030046067c1f040238006200c0c68866803f1ca40c5870e802b000c00a401b80220892004c2f904a5000e00180090033171c31981a90ce9002600080030bee171c0d186748007007c0018275020e0014211867f028e078c00c83fc8007007c2e685fd02120684080819b0b3218dc1ba86270046002407885b10036012c02f81510006061c2838667004e0d4c29d80a306621972011c01f0bfa17340cd8637021217f42e681010062051c01140318c8e19b403c867f08120a741458ab6804710ac2f3401f803e041c13a842b0b66068c2e8401f8272000409c800503c6107400c840f0b91006610980d9022e0c5200bc34f003d004e1f883f3020a1c02003c00707e201fc000800707e2030c00383f307e2004c0c687008027001c1f8845c800f004400381d1000a0f02008c001001f0f940114007802200e4007801703f2004c0df8007032e064c0d283130e7a02f40db83c305a6108c1a9873f0866034c0ff4007801e12b401c8017037e078400981f9003200c402c860101ea07240034031801600c41828037060d00c6030856f0a7a00c40d4839f062e089a018c80b0ff2071c4064019802e003c11284a307ba004200bc3c1001f0004007841d010a063401e8122801f0044007803b006600c40008019060a005a018c039006601840008147006a15d40c2856f0a7a14b421580308067)) (q (ReplayFast.packedGroup 1 0x240e9802d000a001c05080148013004400c4001801200040068197031e18da004c00d0016065c0c780090f99003600680030016003c3dd400d801a) (ReplayFast.packedGroup 0 0x85cd0006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15985 : (runProg 6 (evenMask 217) (s15985,get4 s15985 0) p15985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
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
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h64 h69 h79 h84 h88 h94 h100 h114 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u68 := (R (R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84) u100 100)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have good : Claims4 f s15985 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5429 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z1759 u97 97) u100 100) u114 114),(R Z6789 u68 68),(R (R (R Z1759 u97 97) u100 100) u114 114),(R (R (R Z1759 u97 97) u100 100) u114 114)⟩,(R (R (R Z2714 u84 84) u114 114) u124 124),(R u69 Z4320 69)⟩,⟨⟨Z555,(R Z5662 u100 100),Z555,Z555⟩,⟨(R u7 Z1997 7),Z7288,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3019 57),(R (R u69 Z4732 69) u124 124)⟩,⟨⟨Z879,(R Z5854 u114 114),Z879,Z879⟩,Z2252,Z3503,(R (R Z5076 u84 84) u100 100)⟩,⟨⟨(R Z1391 u92 92),Z6336,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R (R Z2478 u46 46) u64 64),Z3882,(R (R Z5190 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5458 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z6867 u68 68),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,(R u62 (R u54 Z2781 54) 62),(R (R u69 Z4400 69) u114 114)⟩,⟨⟨Z603,(R Z5684 u100 100),Z603,Z603⟩,⟨(R u57 Z2089 57),(R Z7366 u77 77),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 (R u121 Z3151 121) 126),(R Z4801 u100 100)⟩,⟨⟨(R u28 Z979 28),(R Z5996 u68 68),(R u28 Z979 28),(R u28 Z979 28)⟩,(R (R Z2289 u100 100) u124 124),Z3647,(R (R Z5096 u84 84) u114 114)⟩,⟨⟨(R u28 Z1408 28),(R Z6476 u85 85),(R u28 Z1408 28),(R u28 Z1408 28)⟩,(R u57 Z2509 57),(R u69 Z4064 69),(R Z5254 u100 100)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z5519 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1834,(R (R (R Z6920 u70 70) u77 77) u85 85),Z1834,Z1834⟩,Z2852,(R (R (R u69 Z4492 69) u100 100) u114 114)⟩,⟨⟨(R (R (R Z699 u70 70) u77 77) u94 94),(R Z5702 u100 100),(R (R (R Z699 u70 70) u77 77) u94 94),(R (R (R Z699 u70 70) u77 77) u94 94)⟩,⟨Z2183,(R Z7621 u101 101),Z2183,Z2183⟩,Z3319,(R (R Z4847 u100 100) u124 124)⟩,⟨⟨(R u7 Z1146 7),(R Z6096 u70 70),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u126 Z2382 126),Z3739,(R (R Z5121 u84 84) u114 114)⟩,⟨⟨Z1553,Z6644,Z1553,Z1553⟩,Z2651,(R (R u69 Z4152 69) u84 84),Z5341⟩⟩,⟨⟨⟨Z493,(R (R Z5592 u100 100) u114 114),Z493,Z493⟩,⟨(R u54 Z1930 54),(R Z7064 u77 77),(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R u57 Z2947 57),(R u69 Z4632 69)⟩,⟨⟨Z773,(R Z5772 u124 124),Z773,Z773⟩,⟨Z2225,Z7808,Z2225,Z2225⟩,Z3386,(R Z4908 u84 84)⟩,⟨⟨(R (R Z1313 u30 30) u58 58),(R Z6244 u77 77),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2417,Z3833,(R Z5141 u84 84)⟩,⟨⟨(R Z1602 u79 79),(R (R (R Z6715 u68 68) u70 70) u77 77),(R Z1602 u79 79),(R Z1602 u79 79)⟩,Z2671,(R (R u69 Z4232 69) u114 114),(R Z5388 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5434,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1765,(R (R Z6806 u68 68) u85 85),Z1765,Z1765⟩,(R (R (R (R Z2718 u84 84) u100 100) u114 114) u124 124),(R u69 Z4340 69)⟩,⟨⟨Z564,(R Z5668 u100 100),Z564,Z564⟩,⟨Z2044,(R Z7298 u77 77),Z2044,Z2044⟩,(R u57 Z3030 57),(R Z4753 u84 84)⟩,⟨⟨(R (R (R (R Z914 u66 66) u81 81) u84 84) u114 114),(R (R Z5860 u114 114) u124 124),(R (R (R (R Z914 u66 66) u81 81) u84 84) u114 114),(R (R (R (R Z914 u66 66) u81 81) u84 84) u114 114)⟩,Z2256,Z3566,(R (R Z5082 u84 84) u114 114)⟩,⟨⟨(R u28 Z1396 28),(R Z6404 u85 85),(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2485,(R (R u69 Z3966 69) u124 124),(R Z5210 u100 100)⟩⟩,⟨⟨⟨Z163,(R Z5479 u124 124),Z163,Z163⟩,⟨Z1822,(R Z6876 u68 68),Z1822,Z1822⟩,(R u62 (R u54 Z2789 54) 62),(R u69 Z4420 69)⟩,⟨⟨(R Z620 u5 5),(R Z5690 u100 100),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u121 Z2112 121),(R (R Z7384 u77 77) u101 101),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 Z3198 126),Z4822⟩,⟨⟨(R u28 Z990 28),(R Z6020 u68 68),(R u28 Z990 28),(R u28 Z990 28)⟩,(R (R Z2294 u100 100) u124 124),Z3690,(R (R Z5100 u84 84) u124 124)⟩,⟨⟨(R u28 Z1412 28),(R Z6492 u85 85),(R u28 Z1412 28),(R u28 Z1412 28)⟩,(R (R (R Z2556 u81 81) u97 97) u114 114),(R u69 Z4084 69),(R Z5299 u114 114)⟩⟩,⟨⟨⟨Z410,(R Z5529 u100 100),Z410,Z410⟩,⟨Z1838,(R Z6932 u70 70),Z1838,Z1838⟩,(R Z2872 u103 103),(R (R u69 Z4512 69) u100 100)⟩,⟨⟨(R (R Z704 u70 70) u94 94),(R Z5706 u100 100),(R (R Z704 u70 70) u94 94),(R (R Z704 u70 70) u94 94)⟩,⟨Z2188,Z7632,Z2188,Z2188⟩,Z3337,Z4861⟩,⟨⟨(R u88 (R (R (R Z1231 u72 72) u84 84) u87 87) 88),(R Z6172 u77 77),(R u88 (R (R (R Z1231 u72 72) u84 84) u87 87) 88),(R u88 (R (R (R Z1231 u72 72) u84 84) u87 87) 88)⟩,(R u126 Z2390 126),Z3758,(R Z5126 u84 84)⟩,⟨⟨Z1557,(R Z6660 u101 101),Z1557,Z1557⟩,Z2657,(R (R u69 Z4176 69) u84 84),Z5348⟩⟩,⟨⟨⟨Z519,(R Z5615 u124 124),Z519,Z519⟩,⟨(R (R (R Z1973 u70 70) u101 101) u118 118),(R Z7114 u85 85),(R (R (R Z1973 u70 70) u101 101) u118 118),(R (R (R Z1973 u70 70) u101 101) u118 118)⟩,(R u121 Z2955 121),(R u69 Z4648 69)⟩,⟨⟨Z783,Z5792,Z783,Z783⟩,⟨Z2239,(R Z7821 u101 101),Z2239,Z2239⟩,Z3425,(R Z4940 u100 100)⟩,⟨⟨(R (R Z1340 u92 92) u94 94),(R (R Z6272 u77 77) u101 101),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,Z2433,Z3841,(R (R Z5151 u84 84) u114 114)⟩,⟨⟨(R u88 Z1640 88),(R (R Z6726 u68 68) u70 70),(R u88 Z1640 88),(R u88 Z1640 88)⟩,Z2676,(R u69 Z4252 69),(R Z5401 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5439,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1787,(R (R Z6827 u68 68) u85 85),Z1787,Z1787⟩,(R u54 Z2729 54),(R u69 Z4356 69)⟩,⟨⟨Z576,(R Z5673 u100 100),Z576,Z576⟩,⟨Z2054,(R (R Z7320 u77 77) u85 85),Z2054,Z2054⟩,(R u57 Z3034 57),(R Z4764 u84 84)⟩,⟨⟨Z942,(R Z5869 u124 124),Z942,Z942⟩,Z2260,Z3586,(R Z5088 u84 84)⟩,⟨⟨(R u28 Z1400 28),Z6432,(R u28 Z1400 28),(R u28 Z1400 28)⟩,Z2493,(R (R u69 Z4004 69) u100 100),(R Z5216 u114 114)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z5492 u124 124),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1826,(R Z6888 u70 70),Z1826,Z1826⟩,Z2826,(R u69 Z4444 69)⟩,⟨⟨Z653,(R (R Z5694 u100 100) u114 114),Z653,Z653⟩,⟨(R (R Z2157 u46 46) u58 58),Z7466,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R (R Z3232 u61 61) u64 64),(R Z4838 u100 100)⟩,⟨⟨(R Z1044 u5 5),(R (R Z6040 u70 70) u77 77),(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R (R Z2318 u46 46) u61 61),Z3713,(R Z5107 u84 84)⟩,⟨⟨(R u28 Z1417 28),Z6584,(R u28 Z1417 28),(R u28 Z1417 28)⟩,Z2613,(R (R u69 Z4116 69) u124 124),Z5318⟩⟩,⟨⟨⟨Z458,Z5565,Z458,Z458⟩,⟨(R Z1893 u5 5),(R (R Z7003 u70 70) u101 101),(R Z1893 u5 5),(R Z1893 u5 5)⟩,Z2878,(R (R u69 Z4548 69) u124 124)⟩,⟨⟨(R u7 Z714 7),Z5747,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z2210,(R Z7683 u85 85),Z2210,Z2210⟩,Z3355,Z4872⟩,⟨⟨(R u57 Z1242 57),Z6200,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2396,Z3773,(R (R Z5131 u84 84) u100 100)⟩,⟨⟨Z1566,Z6680,Z1566,Z1566⟩,Z2662,(R u69 Z4192 69),(R Z5356 u100 100)⟩⟩,⟨⟨⟨(R (R Z543 u67 67) u73 73),(R (R Z5641 u114 114) u124 124),(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨(R u7 Z1984 7),Z7198,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2960 121),(R (R u69 Z4680 69) u114 114)⟩,⟨⟨Z803,(R Z5800 u124 124),Z803,Z803⟩,⟨Z2244,Z7832,Z2244,Z2244⟩,Z3445,(R Z4964 u124 124)⟩,⟨⟨(R u28 Z1349 28),(R Z6288 u77 77),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R (R Z2451 u79 79) u103 103),Z3860,(R Z5175 u84 84)⟩,⟨⟨(R u1 Z1669 1),(R Z6749 u68 68),(R u1 Z1669 1),(R u1 Z1669 1)⟩,Z2680,(R u69 Z4276 69),Z5412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z5447 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R Z6859 u68 68),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103)⟩,(R (R (R Z2770 u85 85) u101 101) u118 118),(R (R u69 Z4376 69) u100 100)⟩,⟨⟨(R (R Z596 u68 68) u92 92),(R Z5679 u100 100),(R (R Z596 u68 68) u92 92),(R (R Z596 u68 68) u92 92)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R Z7339 u77 77) u85 85),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,(R u121 Z3058 121),(R Z4787 u100 100)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5964 u68 68),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,Z2269,Z3596,(R Z5092 u84 84)⟩,⟨⟨(R u28 Z1404 28),Z6448,(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R Z2504 u128 128),(R (R u69 Z4044 69) u124 124),(R Z5247 u100 100)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z5501 u124 124),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1830,(R Z6912 u70 70),Z1830,Z1830⟩,Z2839,(R u69 Z4468 69)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5698 u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z2171,Z7562,Z2171,Z2171⟩,(R Z3258 u128 128),(R Z4842 u100 100)⟩,⟨⟨(R (R (R (R Z1127 u70 70) u85 85) u94 94) u118 118),(R Z6076 u70 70),(R (R (R (R Z1127 u70 70) u85 85) u94 94) u118 118),(R (R (R (R Z1127 u70 70) u85 85) u94 94) u118 118)⟩,(R (R Z2346 u77 77) u101 101),Z3729,(R Z5117 u84 84)⟩,⟨⟨(R (R Z1471 u30 30) u61 61),Z6600,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2643,(R (R u69 Z4136 69) u84 84),Z5324⟩⟩,⟨⟨⟨Z482,Z5580,Z482,Z482⟩,⟨Z1924,(R Z7053 u77 77),Z1924,Z1924⟩,(R u88 Z2923 88),(R (R u69 Z4584 69) u124 124)⟩,⟨⟨(R u7 Z723 7),Z5757,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2220,Z7798,Z2220,Z2220⟩,Z3375,(R (R Z4892 u114 114) u124 124)⟩,⟨⟨(R u121 Z1274 121),Z6220,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2404,Z3821,(R (R Z5135 u84 84) u100 100)⟩,⟨⟨Z1583,Z6700,Z1583,Z1583⟩,Z2666,(R (R u69 Z4208 69) u100 100),(R (R Z5361 u100 100) u124 124)⟩⟩,⟨⟨⟨Z551,(R (R Z5657 u100 100) u114 114),Z551,Z551⟩,⟨(R u7 Z1992 7),Z7267,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2964 121),(R (R u69 Z4704 69) u124 124)⟩,⟨⟨(R u1 Z814 1),(R Z5814 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2248,Z7851,Z2248,Z2248⟩,Z3470,(R (R Z5000 u100 100) u124 124)⟩,⟨⟨Z1384,Z6316,Z1384,Z1384⟩,Z2463,Z3868,(R (R (R Z5181 u84 84) u114 114) u124 124)⟩,⟨⟨Z1723,(R (R (R Z6767 u68 68) u77 77) u85 85),Z1723,Z1723⟩,Z2684,(R u69 Z4300 69),Z5418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5431 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),(R Z6791 u68 68),(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩,(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R u69 Z4324 69) u100 100)⟩,⟨⟨(R u28 Z556 28),(R Z5663 u100 100),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z2030,(R Z7293 u77 77),Z2030,Z2030⟩,(R u57 Z3020 57),(R Z4745 u114 114)⟩,⟨⟨Z882,(R (R Z5855 u114 114) u124 124),Z882,Z882⟩,Z2253,Z3505,(R Z5077 u84 84)⟩,⟨⟨(R Z1392 u92 92),Z6340,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R (R Z2480 u46 46) u64 64),Z3885,(R Z5196 u100 100)⟩⟩,⟨⟨⟨Z160,Z5461,Z160,Z160⟩,⟨Z1819,(R (R Z6869 u68 68) u101 101),Z1819,Z1819⟩,(R u62 (R u54 Z2783 54) 62),(R u69 Z4408 69)⟩,⟨⟨Z609,(R Z5686 u100 100),Z609,Z609⟩,⟨(R u57 Z2095 57),(R Z7375 u77 77),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 (R u121 Z3155 121) 126),Z4809⟩,⟨⟨Z980,(R (R Z6008 u68 68) u101 101),Z980,Z980⟩,(R Z2291 u124 124),Z3663,(R Z5097 u84 84)⟩,⟨⟨(R u28 Z1409 28),(R Z6480 u85 85),(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R u57 Z2518 57),(R u69 Z4068 69),(R (R Z5256 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z5524 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1835,(R (R Z6923 u70 70) u77 77),Z1835,Z1835⟩,Z2853,(R (R u69 Z4500 69) u100 100)⟩,⟨⟨(R (R Z701 u77 77) u94 94),(R (R Z5703 u100 100) u124 124),(R (R Z701 u77 77) u94 94),(R (R Z701 u77 77) u94 94)⟩,⟨Z2185,Z7625,Z2185,Z2185⟩,Z3320,Z4852⟩,⟨⟨(R u7 Z1148 7),(R Z6100 u70 70),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u126 Z2384 126),Z3741,(R Z5123 u84 84)⟩,⟨⟨Z1554,Z6648,Z1554,Z1554⟩,Z2652,(R (R u69 Z4160 69) u84 84),Z5343⟩⟩,⟨⟨⟨Z514,(R Z5594 u100 100),Z514,Z514⟩,⟨Z1931,Z7068,Z1931,Z1931⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R u69 Z4636 69)⟩,⟨⟨Z774,(R Z5775 u114 114),Z774,Z774⟩,⟨Z2228,Z7810,Z2228,Z2228⟩,Z3388,(R (R Z4909 u84 84) u100 100)⟩,⟨⟨Z1322,(R (R Z6248 u77 77) u85 85),Z1322,Z1322⟩,Z2425,Z3835,(R (R Z5142 u84 84) u114 114)⟩,⟨⟨(R (R Z1603 u79 79) u87 87),(R (R Z6716 u68 68) u70 70),(R (R Z1603 u79 79) u87 87),(R (R Z1603 u79 79) u87 87)⟩,Z2673,(R u69 Z4240 69),Z5393⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5435,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1767,(R (R Z6812 u68 68) u101 101),Z1767,Z1767⟩,Z2719,(R u69 Z4344 69)⟩,⟨⟨(R u28 Z565 28),(R Z5669 u100 100),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z2047,(R (R Z7301 u77 77) u101 101),Z2047,Z2047⟩,(R u57 Z3031 57),(R Z4755 u84 84)⟩,⟨⟨Z926,(R Z5864 u124 124),Z926,Z926⟩,Z2257,Z3570,(R Z5084 u84 84)⟩,⟨⟨(R u28 Z1397 28),Z6416,(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2487,(R u69 Z3976 69),Z5212⟩⟩,⟨⟨⟨Z164,Z5484,Z164,Z164⟩,⟨Z1823,(R Z6879 u68 68),Z1823,Z1823⟩,(R u62 (R u54 Z2790 54) 62),(R u69 Z4428 69)⟩,⟨⟨(R Z621 u5 5),(R (R Z5691 u100 100) u124 124),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u121 Z2115 121),(R Z7388 u77 77),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R Z4826 u100 100)⟩,⟨⟨Z1027,(R Z6024 u68 68),Z1027,Z1027⟩,Z2308,Z3707,(R Z5101 u84 84)⟩,⟨⟨(R u28 Z1413 28),Z6572,(R u28 Z1413 28),(R u28 Z1413 28)⟩,(R u54 Z2561 54),(R u69 Z4092 69),(R Z5315 u100 100)⟩⟩,⟨⟨⟨Z440,Z5551,Z440,Z440⟩,⟨Z1879,(R Z6933 u70 70),Z1879,Z1879⟩,(R (R Z2875 u87 87) u103 103),(R u69 Z4524 69)⟩,⟨⟨(R u7 Z707 7),(R Z5739 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z2189,(R Z7665 u85 85),Z2189,Z2189⟩,Z3351,Z4864⟩,⟨⟨(R u88 (R (R Z1232 u72 72) u87 87) 88),Z6176,(R u88 (R (R Z1232 u72 72) u87 87) 88),(R u88 (R (R Z1232 u72 72) u87 87) 88)⟩,(R u126 Z2391 126),Z3760,(R (R Z5127 u84 84) u100 100)⟩,⟨⟨Z1560,(R Z6664 u101 101),Z1560,Z1560⟩,Z2658,(R (R u69 Z4180 69) u84 84),Z5349⟩⟩,⟨⟨⟨Z529,(R Z5623 u124 124),Z529,Z529⟩,⟨(R (R (R Z1974 u70 70) u101 101) u118 118),(R Z7139 u101 101),(R (R (R Z1974 u70 70) u101 101) u118 118),(R (R (R Z1974 u70 70) u101 101) u118 118)⟩,(R u121 Z2957 121),(R u69 Z4664 69)⟩,⟨⟨Z796,(R Z5794 u124 124),Z796,Z796⟩,⟨Z2241,Z7823,Z2241,Z2241⟩,Z3427,Z4953⟩,⟨⟨Z1341,(R Z6276 u77 77),Z1341,Z1341⟩,Z2439,Z3854,(R (R Z5155 u84 84) u124 124)⟩,⟨⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z6732 u68 68) u77 77),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,Z2677,(R u69 Z4256 69),(R Z5404 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5440,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1788,(R Z6856 u68 68),Z1788,Z1788⟩,Z2735,(R u69 Z4360 69)⟩,⟨⟨Z579,(R (R Z5674 u100 100) u114 114),Z579,Z579⟩,⟨Z2055,(R Z7328 u77 77),Z2055,Z2055⟩,(R u121 Z3055 121),(R Z4765 u84 84)⟩,⟨⟨Z943,(R Z5871 u124 124),Z943,Z943⟩,Z2261,Z3591,(R Z5089 u84 84)⟩,⟨⟨(R u28 Z1401 28),Z6436,(R u28 Z1401 28),(R u28 Z1401 28)⟩,Z2495,(R u69 Z4008 69),Z5218⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5495 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1827,(R Z6892 u70 70),Z1827,Z1827⟩,Z2827,(R (R u69 Z4448 69) u114 114)⟩,⟨⟨Z654,(R (R Z5695 u100 100) u114 114),Z654,Z654⟩,⟨(R (R Z2159 u46 46) u58 58),Z7484,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R (R Z3233 u61 61) u64 64),(R Z4839 u100 100)⟩,⟨⟨(R Z1047 u5 5),(R Z6044 u70 70),(R Z1047 u5 5),(R Z1047 u5 5)⟩,(R (R Z2320 u46 46) u61 61),Z3715,(R (R Z5113 u84 84) u124 124)⟩,⟨⟨(R u28 Z1420 28),Z6588,(R u28 Z1420 28),(R u28 Z1420 28)⟩,Z2617,(R (R u69 Z4124 69) u84 84),Z5319⟩⟩,⟨⟨⟨Z459,(R (R Z5575 u114 114) u124 124),Z459,Z459⟩,⟨(R Z1894 u5 5),(R Z7005 u70 70),(R Z1894 u5 5),(R Z1894 u5 5)⟩,(R u54 Z2890 54),(R u69 Z4552 69)⟩,⟨⟨(R u7 Z716 7),(R Z5748 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2212,(R Z7687 u85 85),Z2212,Z2212⟩,Z3357,(R Z4874 u124 124)⟩,⟨⟨(R u57 Z1248 57),Z6208,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2401,Z3776,(R (R (R Z5132 u84 84) u100 100) u114 114)⟩,⟨⟨Z1568,Z6684,Z1568,Z1568⟩,Z2663,(R u69 Z4196 69),(R (R Z5357 u100 100) u114 114)⟩⟩,⟨⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),(R Z5645 u124 124),(R (R (R Z545 u67 67) u73 73) u79 79),(R (R (R Z545 u67 67) u73 73) u79 79)⟩,⟨(R u7 Z1986 7),Z7200,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2961 121),(R (R u69 Z4684 69) u114 114)⟩,⟨⟨(R (R Z806 u72 72) u79 79),(R Z5809 u124 124),(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨Z2245,(R Z7838 u101 101),Z2245,Z2245⟩,Z3454,Z4975⟩,⟨⟨Z1358,(R Z6292 u77 77),Z1358,Z1358⟩,(R (R Z2452 u79 79) u103 103),Z3861,(R (R Z5176 u84 84) u124 124)⟩,⟨⟨(R u1 Z1672 1),(R Z6760 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2681,(R u69 Z4284 69),(R Z5413 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5448 u100 100) u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R Z6861 u68 68),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103)⟩,(R u62 (R u54 Z2774 54) 62),(R u69 Z4380 69)⟩,⟨⟨(R (R Z597 u68 68) u92 92),(R Z5680 u100 100),(R (R Z597 u68 68) u92 92),(R (R Z597 u68 68) u92 92)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R Z7341 u77 77) u85 85),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,(R u121 Z3059 121),Z4795⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R (R Z5968 u68 68) u77 77),(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,Z2272,Z3620,(R Z5093 u84 84)⟩,⟨⟨(R u28 Z1405 28),(R Z6460 u85 85),(R u28 Z1405 28),(R u28 Z1405 28)⟩,(R Z2505 u128 128),(R (R u69 Z4052 69) u84 84),(R Z5248 u100 100)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5503,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1831,(R (R Z6917 u70 70) u77 77),Z1831,Z1831⟩,Z2840,(R (R u69 Z4472 69) u100 100)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5699 u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z2175,(R Z7576 u85 85),Z2175,Z2175⟩,(R Z3259 u128 128),(R (R Z4843 u100 100) u114 114)⟩,⟨⟨(R u7 Z1141 7),(R (R Z6080 u70 70) u101 101),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2347 u77 77) u101 101),Z3733,(R Z5118 u84 84)⟩,⟨⟨(R (R Z1495 u85 85) u94 94),(R Z6632 u101 101),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,Z2645,(R (R u69 Z4140 69) u84 84),(R Z5325 u124 124)⟩⟩,⟨⟨⟨Z485,Z5583,Z485,Z485⟩,⟨Z1925,(R Z7054 u77 77),Z1925,Z1925⟩,(R (R Z2925 u118 118) u128 128),(R u69 Z4588 69)⟩,⟨⟨(R u7 Z725 7),(R Z5759 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z2222,Z7799,Z2222,Z2222⟩,Z3382,(R Z4899 u124 124)⟩,⟨⟨(R (R Z1282 u73 73) u81 81),Z6224,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,Z2405,Z3823,(R (R (R Z5136 u84 84) u100 100) u124 124)⟩,⟨⟨Z1586,Z6704,Z1586,Z1586⟩,Z2668,(R u69 Z4216 69),(R Z5362 u100 100)⟩⟩,⟨⟨⟨(R u28 Z552 28),(R Z5659 u100 100),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u7 Z1993 7),Z7270,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z2997 121) 126),(R u69 Z4712 69)⟩,⟨⟨(R u1 Z823 1),Z5828,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2249,Z3471,(R Z5054 u124 124)⟩,⟨⟨(R Z1388 u92 92),Z6324,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2472,Z3875,(R Z5184 u84 84)⟩,⟨⟨Z1724,(R (R Z6770 u68 68) u77 77),Z1724,Z1724⟩,Z2685,(R u69 Z4304 69),(R Z5419 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5432,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R (R Z1761 u66 66) u97 97) u100 100) u114 114),(R Z6793 u68 68),(R (R (R (R Z1761 u66 66) u97 97) u100 100) u114 114),(R (R (R (R Z1761 u66 66) u97 97) u100 100) u114 114)⟩,(R (R (R (R Z2716 u84 84) u100 100) u114 114) u124 124),(R u69 Z4328 69)⟩,⟨⟨(R u28 Z560 28),(R Z5665 u100 100),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z2041,(R Z7294 u77 77),Z2041,Z2041⟩,(R u57 Z3021 57),Z4748⟩,⟨⟨(R (R (R Z912 u81 81) u84 84) u114 114),(R Z5857 u114 114),(R (R (R Z912 u81 81) u84 84) u114 114),(R (R (R Z912 u81 81) u84 84) u114 114)⟩,Z2254,Z3519,(R Z5078 u84 84)⟩,⟨⟨Z1393,Z6348,Z1393,Z1393⟩,Z2481,(R u69 Z3914 69),Z5204⟩⟩,⟨⟨⟨Z161,(R Z5471 u124 124),Z161,Z161⟩,⟨Z1820,(R (R Z6872 u68 68) u101 101),Z1820,Z1820⟩,(R u62 (R u54 Z2786 54) 62),(R u69 Z4412 69)⟩,⟨⟨Z615,(R (R Z5687 u100 100) u114 114),Z615,Z615⟩,⟨(R u57 Z2100 57),(R Z7379 u77 77),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u126 (R u121 Z3156 121) 126),Z4810⟩,⟨⟨(R u28 Z984 28),(R Z6012 u68 68),(R u28 Z984 28),(R u28 Z984 28)⟩,(R (R Z2292 u100 100) u124 124),Z3668,(R Z5098 u84 84)⟩,⟨⟨(R u28 Z1410 28),(R Z6484 u85 85),(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2530,(R u69 Z4072 69),(R Z5262 u114 114)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R Z5526 u100 100) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1836,(R (R (R Z6926 u70 70) u77 77) u101 101),Z1836,Z1836⟩,Z2856,(R (R u69 Z4504 69) u100 100)⟩,⟨⟨(R (R (R Z702 u70 70) u77 77) u94 94),(R Z5704 u100 100),(R (R (R Z702 u70 70) u77 77) u94 94),(R (R (R Z702 u70 70) u77 77) u94 94)⟩,⟨Z2186,Z7628,Z2186,Z2186⟩,Z3325,Z4856⟩,⟨⟨(R u7 Z1149 7),(R Z6108 u77 77),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u126 Z2386 126),Z3754,(R Z5124 u84 84)⟩,⟨⟨Z1555,Z6652,Z1555,Z1555⟩,Z2655,(R (R u69 Z4164 69) u84 84),Z5344⟩⟩,⟨⟨⟨Z515,(R Z5595 u100 100),Z515,Z515⟩,⟨(R u54 Z1934 54),Z7069,(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R u121 Z2950 121),(R u69 Z4640 69)⟩,⟨⟨Z779,Z5783,Z779,Z779⟩,⟨Z2230,Z7813,Z2230,Z2230⟩,Z3408,(R (R Z4919 u84 84) u124 124)⟩,⟨⟨(R (R Z1336 u92 92) u94 94),(R Z6260 u77 77),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,Z2428,Z3837,(R Z5145 u84 84)⟩,⟨⟨(R (R Z1605 u79 79) u87 87),(R (R Z6723 u68 68) u70 70),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,Z2674,(R u69 Z4244 69),(R Z5395 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5436,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1773,(R Z6816 u68 68),Z1773,Z1773⟩,(R u54 Z2723 54),(R (R u69 Z4348 69) u114 114)⟩,⟨⟨(R u28 Z566 28),(R (R Z5670 u100 100) u124 124),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z2052,(R Z7303 u77 77),Z2052,Z2052⟩,(R u57 Z3032 57),(R (R Z4756 u84 84) u100 100)⟩,⟨⟨Z938,(R Z5866 u124 124),Z938,Z938⟩,Z2258,Z3575,(R Z5085 u84 84)⟩,⟨⟨(R u28 Z1398 28),Z6424,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2489,(R (R u69 Z3980 69) u84 84),Z5214⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z5486 u124 124),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1824,(R Z6883 u68 68),Z1824,Z1824⟩,(R u62 (R u54 Z2792 54) 62),(R u69 Z4432 69)⟩,⟨⟨(R Z625 u5 5),(R Z5692 u100 100),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u121 Z2121 121),(R Z7393 u77 77),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3211,Z4834⟩,⟨⟨Z1032,(R Z6028 u68 68),Z1032,Z1032⟩,Z2310,Z3708,(R Z5102 u84 84)⟩,⟨⟨(R u28 Z1414 28),Z6576,(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R u54 Z2566 54),(R u69 Z4096 69),Z5316⟩⟩,⟨⟨⟨Z447,Z5559,Z447,Z447⟩,⟨Z1885,(R Z6937 u70 70),Z1885,Z1885⟩,(R (R Z2876 u87 87) u103 103),(R (R u69 Z4532 69) u114 114)⟩,⟨⟨(R u7 Z710 7),(R Z5740 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z2204,(R Z7671 u85 85),Z2204,Z2204⟩,Z3352,(R Z4866 u124 124)⟩,⟨⟨(R u88 (R (R (R Z1233 u72 72) u84 84) u87 87) 88),Z6184,(R u88 (R (R (R Z1233 u72 72) u84 84) u87 87) 88),(R u88 (R (R (R Z1233 u72 72) u84 84) u87 87) 88)⟩,(R u126 Z2393 126),Z3762,(R (R Z5128 u84 84) u100 100)⟩,⟨⟨Z1564,(R Z6668 u101 101),Z1564,Z1564⟩,Z2659,(R (R (R u69 Z4184 69) u84 84) u124 124),(R Z5350 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),(R Z5630 u124 124),(R (R (R Z540 u67 67) u73 73) u79 79),(R (R (R Z540 u67 67) u73 73) u79 79)⟩,⟨(R (R (R Z1975 u70 70) u101 101) u118 118),Z7141,(R (R (R Z1975 u70 70) u101 101) u118 118),(R (R (R Z1975 u70 70) u101 101) u118 118)⟩,(R u121 Z2958 121),(R (R u69 Z4668 69) u124 124)⟩,⟨⟨Z797,Z5795,Z797,Z797⟩,⟨Z2242,Z7825,Z2242,Z2242⟩,Z3428,Z4955⟩,⟨⟨(R u28 Z1346 28),(R Z6280 u77 77),(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R (R Z2449 u79 79) u103 103),Z3858,(R (R Z5163 u84 84) u124 124)⟩,⟨⟨(R u1 Z1663 1),(R Z6733 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2678,(R u69 Z4264 69),(R Z5405 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5441 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1790,(R (R Z6857 u68 68) u101 101),Z1790,Z1790⟩,(R (R Z2766 u101 101) u118 118),(R (R u69 Z4364 69) u124 124)⟩,⟨⟨Z585,(R Z5676 u100 100),Z585,Z585⟩,⟨Z2070,(R Z7330 u77 77),Z2070,Z2070⟩,(R u121 Z3056 121),(R (R Z4766 u84 84) u124 124)⟩,⟨⟨(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),(R Z5872 u124 124),(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87)⟩,Z2262,Z3593,(R (R Z5090 u84 84) u100 100)⟩,⟨⟨(R u28 Z1402 28),Z6440,(R u28 Z1402 28),(R u28 Z1402 28)⟩,(R Z2501 u128 128),(R (R u69 Z4028 69) u114 114),(R Z5220 u124 124)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5496 u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1828,(R Z6909 u70 70),Z1828,Z1828⟩,Z2830,(R u69 Z4456 69)⟩,⟨⟨Z657,(R (R (R Z5696 u100 100) u114 114) u124 124),Z657,Z657⟩,⟨(R (R Z2161 u46 46) u58 58),Z7499,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R (R Z3234 u61 61) u64 64),(R Z4840 u100 100)⟩,⟨⟨(R Z1049 u5 5),(R (R Z6056 u70 70) u85 85),(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R Z2342 u101 101),Z3716,(R (R Z5115 u84 84) u100 100)⟩,⟨⟨Z1461,Z6592,Z1461,Z1461⟩,Z2632,(R (R u69 Z4128 69) u84 84),Z5320⟩⟩,⟨⟨⟨Z478,Z5577,Z478,Z478⟩,⟨(R Z1895 u5 5),(R Z7014 u70 70),(R Z1895 u5 5),(R Z1895 u5 5)⟩,(R u88 Z2911 88),(R u69 Z4560 69)⟩,⟨⟨(R u7 Z719 7),(R Z5750 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z2217,(R Z7783 u101 101),Z2217,Z2217⟩,Z3372,Z4886⟩,⟨⟨(R u121 Z1265 121),(R Z6212 u101 101),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2402,Z3789,(R (R Z5133 u84 84) u100 100)⟩,⟨⟨Z1569,Z6688,Z1569,Z1569⟩,Z2664,(R u69 Z4200 69),(R Z5359 u100 100)⟩⟩,⟨⟨⟨Z546,(R Z5648 u124 124),Z546,Z546⟩,⟨(R u7 Z1987 7),Z7225,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2962 121),(R (R (R u69 Z4688 69) u114 114) u124 124)⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z5810,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z2246,Z7844,Z2246,Z2246⟩,Z3456,(R Z4989 u124 124)⟩,⟨⟨Z1367,Z6300,Z1367,Z1367⟩,(R (R Z2453 u79 79) u103 103),Z3863,(R (R Z5178 u84 84) u114 114)⟩,⟨⟨(R u1 Z1678 1),(R Z6762 u68 68),(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z2682,(R u69 Z4288 69),Z5414⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5451 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),(R Z6864 u68 68),(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,(R u62 (R u54 Z2777 54) 62),(R u69 Z4392 69)⟩,⟨⟨(R (R Z598 u68 68) u92 92),(R (R Z5681 u100 100) u114 114),(R (R Z598 u68 68) u92 92),(R (R Z598 u68 68) u92 92)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R Z7363 u77 77),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,(R u121 Z3060 121),(R Z4797 u124 124)⟩,⟨⟨(R u28 Z972 28),(R Z5972 u68 68),(R u28 Z972 28),(R u28 Z972 28)⟩,Z2275,Z3642,(R Z5094 u84 84)⟩,⟨⟨(R u28 Z1406 28),(R Z6468 u85 85),(R u28 Z1406 28),(R u28 Z1406 28)⟩,(R Z2506 u128 128),(R u69 Z4056 69),(R Z5250 u100 100)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5504 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1832,(R (R Z6918 u70 70) u77 77),Z1832,Z1832⟩,Z2848,(R (R u69 Z4484 69) u100 100)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5700 u100 100) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z2177,Z7603,Z2177,Z2177⟩,(R Z3260 u128 128),(R Z4845 u100 100)⟩,⟨⟨(R u7 Z1143 7),(R Z6084 u70 70),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u126 Z2377 126),Z3735,(R Z5119 u84 84)⟩,⟨⟨(R (R (R Z1497 u77 77) u85 85) u94 94),Z6636,(R (R (R Z1497 u77 77) u85 85) u94 94),(R (R (R Z1497 u77 77) u85 85) u94 94)⟩,Z2646,(R (R (R u69 Z4144 69) u84 84) u100 100),(R Z5328 u100 100)⟩⟩,⟨⟨⟨(R (R Z488 u66 66) u73 73),(R Z5584 u124 124),(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨(R u54 Z1927 54),(R Z7055 u77 77),(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R u57 Z2940 57),(R (R u69 Z4616 69) u124 124)⟩,⟨⟨Z758,(R Z5766 u124 124),Z758,Z758⟩,⟨Z2223,Z7801,Z2223,Z2223⟩,Z3384,Z4900⟩,⟨⟨Z1288,Z6232,Z1288,Z1288⟩,Z2407,Z3824,(R (R Z5137 u84 84) u100 100)⟩,⟨⟨Z1592,Z6708,Z1592,Z1592⟩,Z2669,(R u69 Z4224 69),Z5378⟩⟩,⟨⟨⟨Z553,(R Z5660 u100 100),Z553,Z553⟩,⟨(R u7 Z1995 7),(R Z7278 u101 101),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z2998 121) 126),(R (R u69 Z4716 69) u124 124)⟩,⟨⟨(R u1 Z827 1),Z5831,(R u1 Z827 1),(R u1 Z827 1)⟩,Z2250,Z3498,(R Z5057 u84 84)⟩,⟨⟨(R Z1389 u92 92),(R Z6328 u101 101),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R (R Z2475 u46 46) u64 64),Z3880,(R (R Z5185 u84 84) u124 124)⟩,⟨⟨Z1726,(R (R (R Z6773 u68 68) u77 77) u101 101),Z1726,Z1726⟩,Z2686,(R (R u69 Z4308 69) u124 124),Z5422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5433,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R (R Z1762 u66 66) u97 97) u100 100) u114 114),(R Z6804 u68 68),(R (R (R (R Z1762 u66 66) u97 97) u100 100) u114 114),(R (R (R (R Z1762 u66 66) u97 97) u100 100) u114 114)⟩,(R (R (R Z2717 u84 84) u100 100) u124 124),(R u69 Z4332 69)⟩,⟨⟨(R u28 Z563 28),(R (R Z5666 u100 100) u114 114),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z2042,(R (R Z7295 u77 77) u85 85),Z2042,Z2042⟩,(R u57 Z3022 57),(R Z4752 u84 84)⟩,⟨⟨(R (R (R (R Z913 u66 66) u81 81) u84 84) u114 114),(R (R Z5858 u114 114) u124 124),(R (R (R (R Z913 u66 66) u81 81) u84 84) u114 114),(R (R (R (R Z913 u66 66) u81 81) u84 84) u114 114)⟩,Z2255,Z3563,(R Z5081 u84 84)⟩,⟨⟨(R u28 Z1395 28),Z6400,(R u28 Z1395 28),(R u28 Z1395 28)⟩,Z2482,(R u69 Z3922 69),(R Z5206 u124 124)⟩⟩,⟨⟨⟨Z162,Z5476,Z162,Z162⟩,⟨Z1821,(R Z6874 u68 68),Z1821,Z1821⟩,(R u62 (R u54 Z2787 54) 62),(R (R u69 Z4416 69) u124 124)⟩,⟨⟨Z618,(R Z5689 u100 100),Z618,Z618⟩,⟨(R u57 Z2102 57),(R (R Z7383 u77 77) u101 101),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u126 (R u121 Z3157 121) 126),(R Z4811 u124 124)⟩,⟨⟨(R u28 Z985 28),(R Z6016 u68 68),(R u28 Z985 28),(R u28 Z985 28)⟩,(R (R Z2293 u100 100) u124 124),Z3689,(R Z5099 u84 84)⟩,⟨⟨(R u28 Z1411 28),(R Z6488 u85 85),(R u28 Z1411 28),(R u28 Z1411 28)⟩,(R u121 Z2544 121),(R (R u69 Z4076 69) u100 100),Z5264⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z5528 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1837,(R (R Z6928 u70 70) u77 77),Z1837,Z1837⟩,Z2862,(R (R (R u69 Z4508 69) u100 100) u124 124)⟩,⟨⟨(R (R (R Z703 u70 70) u77 77) u94 94),(R (R Z5705 u100 100) u124 124),(R (R (R Z703 u70 70) u77 77) u94 94),(R (R (R Z703 u70 70) u77 77) u94 94)⟩,⟨Z2187,Z7630,Z2187,Z2187⟩,Z3326,Z4859⟩,⟨⟨(R u88 Z1223 88),Z6112,(R u88 Z1223 88),(R u88 Z1223 88)⟩,(R u126 Z2388 126),Z3756,(R (R Z5125 u84 84) u124 124)⟩,⟨⟨Z1556,(R Z6656 u101 101),Z1556,Z1556⟩,Z2656,(R (R (R u69 Z4168 69) u84 84) u114 114),Z5345⟩⟩,⟨⟨⟨Z518,(R (R Z5596 u100 100) u124 124),Z518,Z518⟩,⟨Z1937,Z7073,Z1937,Z1937⟩,(R u121 Z2954 121),(R (R u69 Z4644 69) u124 124)⟩,⟨⟨Z780,(R Z5786 u124 124),Z780,Z780⟩,⟨Z2233,Z7817,Z2233,Z2233⟩,Z3422,Z4922⟩,⟨⟨(R (R Z1337 u92 92) u94 94),(R Z6268 u77 77),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,Z2430,Z3839,(R (R Z5146 u84 84) u124 124)⟩,⟨⟨Z1606,(R (R (R Z6725 u68 68) u70 70) u101 101),Z1606,Z1606⟩,Z2675,(R (R u69 Z4248 69) u124 124),Z5399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5437 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1779,(R Z6817 u68 68),Z1779,Z1779⟩,(R u54 Z2725 54),(R u69 Z4352 69)⟩,⟨⟨Z573,(R Z5672 u100 100),Z573,Z573⟩,⟨Z2053,(R Z7304 u77 77),Z2053,Z2053⟩,(R u57 Z3033 57),(R (R Z4762 u84 84) u114 114)⟩,⟨⟨Z940,(R Z5868 u124 124),Z940,Z940⟩,Z2259,Z3585,(R (R Z5086 u84 84) u124 124)⟩,⟨⟨(R u28 Z1399 28),(R Z6428 u101 101),(R u28 Z1399 28),(R u28 Z1399 28)⟩,Z2491,(R u69 Z3996 69),Z5215⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5487,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1825,(R Z6887 u70 70),Z1825,Z1825⟩,Z2825,(R u69 Z4440 69)⟩,⟨⟨Z652,(R (R Z5693 u100 100) u114 114),Z652,Z652⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7394 u77 77),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3231,(R Z4836 u124 124)⟩,⟨⟨Z1038,(R Z6032 u70 70),Z1038,Z1038⟩,(R (R Z2316 u46 46) u61 61),Z3710,(R (R Z5103 u84 84) u100 100)⟩,⟨⟨(R u28 Z1415 28),(R Z6580 u101 101),(R u28 Z1415 28),(R u28 Z1415 28)⟩,(R Z2584 u58 58),(R u69 Z4108 69),Z5317⟩⟩,⟨⟨⟨Z453,Z5562,Z453,Z453⟩,⟨Z1888,(R (R Z6978 u70 70) u85 85),Z1888,Z1888⟩,(R (R Z2877 u87 87) u103 103),(R u69 Z4544 69)⟩,⟨⟨(R u7 Z713 7),(R (R Z5741 u114 114) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z2207,(R (R Z7674 u85 85) u101 101),Z2207,Z2207⟩,Z3353,Z4869⟩,⟨⟨Z1235,(R Z6188 u85 85),Z1235,Z1235⟩,(R u126 Z2394 126),Z3763,(R (R Z5130 u84 84) u100 100)⟩,⟨⟨Z1565,(R Z6672 u101 101),Z1565,Z1565⟩,Z2661,(R (R u69 Z4188 69) u84 84),(R Z5355 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z541 u67 67) u73 73) u79 79),(R Z5636 u124 124),(R (R (R Z541 u67 67) u73 73) u79 79),(R (R (R Z541 u67 67) u73 73) u79 79)⟩,⟨(R u7 Z1981 7),Z7165,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2959 121),(R u69 Z4672 69)⟩,⟨⟨Z800,Z5798,Z800,Z800⟩,⟨Z2243,Z7828,Z2243,Z2243⟩,Z3443,(R Z4960 u114 114)⟩,⟨⟨(R u28 Z1347 28),(R Z6284 u77 77),(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R Z2450 u79 79),Z3859,(R (R Z5170 u84 84) u124 124)⟩,⟨⟨(R u1 Z1666 1),(R Z6746 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2679,(R u69 Z4272 69),(R (R Z5406 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5442,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1791,(R Z6858 u68 68),Z1791,Z1791⟩,(R (R (R Z2769 u85 85) u101 101) u118 118),(R u69 Z4368 69)⟩,⟨⟨(R (R Z593 u68 68) u92 92),(R (R Z5678 u100 100) u124 124),(R (R Z593 u68 68) u92 92),(R (R Z593 u68 68) u92 92)⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R Z7334 u77 77) u85 85),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,(R u121 Z3057 121),Z4784⟩,⟨⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R (R Z5956 u68 68) u70 70),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87)⟩,Z2266,Z3595,(R Z5091 u84 84)⟩,⟨⟨(R u28 Z1403 28),Z6444,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R Z2503 u128 128),(R u69 Z4036 69),(R Z5223 u100 100)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5497 u114 114) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1829,(R (R Z6911 u70 70) u101 101),Z1829,Z1829⟩,Z2836,(R (R u69 Z4464 69) u124 124)⟩,⟨⟨Z663,(R (R Z5697 u100 100) u114 114),Z663,Z663⟩,⟨(R (R Z2162 u46 46) u58 58),Z7559,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3257,(R Z4841 u100 100)⟩,⟨⟨Z1076,(R Z6068 u70 70),Z1076,Z1076⟩,(R (R Z2345 u77 77) u101 101),Z3719,(R Z5116 u84 84)⟩,⟨⟨(R (R Z1470 u30 30) u61 61),Z6596,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2635,(R (R u69 Z4132 69) u84 84),(R Z5321 u114 114)⟩⟩,⟨⟨⟨Z479,Z5578,Z479,Z479⟩,⟨(R Z1897 u5 5),(R Z7032 u70 70),(R Z1897 u5 5),(R Z1897 u5 5)⟩,(R u88 Z2914 88),(R u69 Z4580 69)⟩,⟨⟨(R u7 Z720 7),Z5754,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2219,Z7792,Z2219,Z2219⟩,Z3373,(R Z4887 u124 124)⟩,⟨⟨(R u121 Z1268 121),Z6216,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2403,Z3818,(R (R Z5134 u84 84) u100 100)⟩,⟨⟨Z1580,Z6694,Z1580,Z1580⟩,Z2665,(R u69 Z4204 69),(R Z5360 u100 100)⟩⟩,⟨⟨⟨(R u28 Z549 28),(R Z5650 u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u7 Z1990 7),(R Z7266 u101 101),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2963 121),(R u69 Z4696 69)⟩,⟨⟨(R (R Z809 u72 72) u79 79),Z5813,(R (R Z809 u72 72) u79 79),(R (R Z809 u72 72) u79 79)⟩,⟨Z2247,Z7849,Z2247,Z2247⟩,Z3469,(R (R Z4996 u100 100) u114 114)⟩,⟨⟨Z1379,(R Z6304 u85 85),Z1379,Z1379⟩,Z2454,Z3866,(R (R Z5180 u84 84) u114 114)⟩,⟨⟨Z1712,(R (R Z6764 u68 68) u77 77),Z1712,Z1712⟩,Z2683,(R (R u69 Z4292 69) u114 114),(R Z5415 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5452 u100 100) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R Z6865 u68 68),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,(R u62 (R u54 Z2780 54) 62),(R u69 Z4396 69)⟩,⟨⟨Z602,(R Z5683 u100 100),Z602,Z602⟩,⟨(R u57 Z2086 57),(R (R Z7364 u77 77) u101 101),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3092 u58 58) u64 64),Z4800⟩,⟨⟨(R u28 Z978 28),(R (R Z5984 u68 68) u85 85),(R u28 Z978 28),(R u28 Z978 28)⟩,Z2281,Z3645,(R Z5095 u84 84)⟩,⟨⟨(R u28 Z1407 28),(R (R Z6472 u85 85) u101 101),(R u28 Z1407 28),(R u28 Z1407 28)⟩,Z2507,(R u69 Z4060 69),(R (R Z5252 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z5506 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1833,(R (R Z6919 u70 70) u77 77),Z1833,Z1833⟩,Z2851,(R (R u69 Z4488 69) u100 100)⟩,⟨⟨Z691,(R Z5701 u100 100),Z691,Z691⟩,⟨Z2180,Z7616,Z2180,Z2180⟩,Z3317,(R Z4846 u100 100)⟩,⟨⟨(R u7 Z1145 7),(R Z6092 u70 70),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u126 Z2380 126),Z3737,(R Z5120 u84 84)⟩,⟨⟨(R (R (R Z1498 u77 77) u85 85) u94 94),Z6640,(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,Z2649,(R (R u69 Z4148 69) u84 84),(R Z5340 u100 100)⟩⟩,⟨⟨⟨(R (R Z491 u66 66) u73 73),(R Z5587 u100 100),(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨Z1928,(R Z7059 u77 77),Z1928,Z1928⟩,(R u57 Z2945 57),(R u69 Z4624 69)⟩,⟨⟨Z771,Z5770,Z771,Z771⟩,⟨Z2224,(R Z7806 u101 101),Z2224,Z2224⟩,Z3385,(R Z4906 u84 84)⟩,⟨⟨(R u28 Z1302 28),(R Z6236 u77 77),(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2413,Z3830,(R Z5138 u84 84)⟩,⟨⟨(R (R Z1600 u79 79) u87 87),(R (R Z6713 u68 68) u70 70),(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,Z2670,(R u69 Z4228 69),Z5386⟩⟩,⟨⟨⟨(R u28 Z554 28),(R (R Z5661 u100 100) u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u7 Z1996 7),Z7285,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3018,(R (R u69 Z4724 69) u124 124)⟩,⟨⟨Z864,(R Z5835 u124 124),Z864,Z864⟩,Z2251,Z3501,(R Z5073 u84 84)⟩,⟨⟨(R Z1390 u92 92),Z6332,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R (R Z2477 u46 46) u64 64),Z3881,(R (R Z5188 u84 84) u124 124)⟩,⟨⟨Z1729,(R (R Z6775 u68 68) u77 77),Z1729,Z1729⟩,(R (R (R Z2713 u100 100) u114 114) u124 124),(R u69 Z4316 69),Z5423⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15985 ok15985)
