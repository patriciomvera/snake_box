import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s23237 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117657073008712) (lf 57349) (lf 57349)) (node (lf 88859811120685952352403462) (lf 7896125297933001785398) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121509793800333) (lf 693631312589963276) (lf 121509793800333) (lf 121509793800333)) (lf 7986798647)) (node (node (lf 42334217805837) (lf 7084360458003596869660) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243499) (lf 8265096213702441074752) (lf 4228243499) (lf 4228243499)) (node (lf 14564384979) (lf 7674737329858134196246) (lf 14564384979) (lf 14564384979)) (lf 3440955)) (node (node (lf 12147925139) (lf 8633895976193365557292) (lf 12147925139) (lf 12147925139)) (node (lf 4362526773) (lf 9150548947436481200212) (lf 4362526773) (lf 4362526773)) (node (lf 193520556769312) (lf 8560226095687728234544) (lf 193520556769312) (lf 193520556769312)) (lf 3473779)) (node (node (lf 10478020867438799962124) (lf 954862082686779444) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 117111747289283) (lf 7674521149379438624776) (lf 117111747289283) (lf 117111747289283)) (lf 13355992207901063921738) (lf 981883684142137396))) (node (node (node (lf 1138823) (lf 1117004866834595916) (lf 1138823) (lf 1138823)) (node (lf 319497) (lf 9150566945342316298294) (lf 319497) (lf 319497)) (node (lf 101553310987325458780586000) (lf 7231871351402665394188) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1933532)) (node (node (lf 81605370723245044590002182) (lf 7084387479601361141788) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 8634085138372831739968) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287332425) (lf 7674728324857902694426) (lf 53332287332425) (lf 53332287332425)) (lf 3408201)) (node (node (lf 10256632915856606773254) (lf 918828887084433452) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 94905178115550791936065562) (lf 9150621008329054142554) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1892579) (lf 3506557)) (node (node (lf 4228112411) (lf 8265096207105371308084) (lf 4228112411) (lf 4228112411)) (node (lf 126458200121478) (lf 8560027915313891016712) (lf 126458200121478) (lf 126458200121478)) (lf 15906726093) (lf 918834388602028086))) (node (node (node (lf 11074084997) (lf 1080981567373705302) (lf 11074084997) (lf 11074084997)) (node (lf 102816082665643) (lf 1008908577555415098) (lf 102816082665643) (lf 102816082665643)) (node (lf 14698586323) (lf 7231817312605183361044) (lf 14698586323) (lf 14698586323)) (lf 3260687)) (node (node (lf 3288604689) (lf 1080949679992668188) (lf 3288604689) (lf 3288604689)) (node (lf 12282405043) (lf 1080980466318344264) (lf 12282405043) (lf 12282405043)) (node (lf 1558312547386998810) (lf 7969741127546529169444) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3424599)) (node (node (lf 14563942551) (lf 9150593961442522431532) (lf 14563942551) (lf 14563942551)) (node (lf 4094009373) (lf 765696606900404250) (lf 4094009373) (lf 4094009373)) (lf 129757943185604) (lf 1053928084040663068)) (node (node (lf 15100813469) (lf 8855446060660679245876) (lf 15100813469) (lf 15100813469)) (node (lf 48933166948361) (lf 936823494652968968) (lf 48933166948361) (lf 48933166948361)) (lf 1657386792527921232) (lf 1116992772206690358))) (node (node (node (lf 1630343) (lf 1080990363466727526) (lf 1630343) (lf 1630343)) (node (lf 90673421238057828838834188) (lf 954868679756546112) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510330785989) (lf 7674728321559367811092) (lf 121510330785989) (lf 121510330785989)) (lf 3260711)) (node (node (lf 10134659219) (lf 7822230229749414133804) (lf 10134659219) (lf 10134659219)) (node (lf 99517749035156) (lf 1117021358502264904) (lf 99517749035156) (lf 99517749035156)) (node (lf 15101305037) (lf 7453367402570055188518) (lf 15101305037) (lf 15101305037)) (lf 3408231)) (node (node (lf 102814874558611) (lf 9150404814656219037748) (lf 102814874558611) (lf 102814874558611)) (node (lf 4765294659) (lf 1044949471014486096) (lf 4765294659) (lf 4765294659)) (lf 1908841) (lf 1053936880133685292)) (node (node (lf 15235080355) (lf 8043645207327418089526) (lf 15235080355) (lf 15235080355)) (node (lf 981896882577490058) (lf 6272559594774731063308) (lf 981896882577490058) (lf 981896882577490058)) (lf 974931) (lf 954868683447631936)))) (node (node (node (node (lf 548869) (lf 126452897726536) (lf 548869) (lf 548869)) (node (lf 819750800901554310) (lf 8633995060882726027318) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8707800064226900869260) (lf 7674539165976971395084) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2040040)) (node (node (lf 95118293082253) (lf 7896017197248293535772) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450159) (lf 9150539929242110165056) (lf 1450159) (lf 1450159)) (node (lf 14564384919) (lf 7231844337501482516506) (lf 14564384919) (lf 14564384919)) (lf 3244351)) (node (node (lf 117110136283283) (lf 837764093523214380) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120705079) (lf 9150621005030519259220) (lf 8120705079) (lf 8120705079)) (node (lf 15101305041) (lf 972888576092618814) (lf 15101305041) (lf 15101305041)) (lf 3408249)) (node (node (lf 121506840682645) (lf 1035926877187407924) (lf 121506840682645) (lf 121506840682645)) (node (lf 117111747289221) (lf 693629113566707720) (lf 117111747289221) (lf 117111747289221)) (lf 15772442827) (lf 1053941277911760948))) (node (node (node (lf 1204363) (lf 981901276328181844) (lf 1204363) (lf 1204363)) (node (lf 3288637449) (lf 9150620988537844842550) (lf 3288637449) (lf 3288637449)) (node (lf 132505178579089) (lf 7453250294686092181516) (lf 132505178579089) (lf 132505178579089)) (lf 3318163)) (node (node (lf 1433745) (lf 864776895194464284) (lf 1433745) (lf 1433745)) (node (lf 864788446912544912) (lf 8855473088855513284672) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709622509781) (lf 7969930273233320935450) (lf 123709622509781) (lf 123709622509781)) (lf 3490125)) (node (node (lf 84023517546408279781031942) (lf 7822338316140471222316) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550750362) (lf 9150666047623862812768) (lf 12550750362) (lf 12550750362)) (lf 15772475619) (lf 774704907143184412)) (node (node (lf 10671579287) (lf 9150539922645040398388) (lf 10671579287) (lf 10671579287)) (node (lf 57729259987013) (lf 7674593206973476683784) (lf 57729259987013) (lf 57729259987013)) (lf 16175177901) (lf 963870384875814966))) (node (node (node (lf 13221601413) (lf 1035947770391609434) (lf 13221601413) (lf 13221601413)) (node (lf 129205167055019) (lf 1116994970222919738) (lf 129205167055019) (lf 129205167055019)) (node (lf 14430134467) (lf 7969687075554907602964) (lf 14430134467) (lf 14430134467)) (lf 3227927)) (node (node (lf 11879456909) (lf 8855401011470265925660) (lf 11879456909) (lf 11879456909)) (node (lf 12550856883) (lf 1053959967663112264) (lf 12550856883) (lf 12550856883)) (node (lf 121510733439131) (lf 7969786163542802956324) (lf 121510733439131) (lf 121510733439131)) (lf 3391835)) (node (node (lf 14563942537) (lf 9150666019036560490540) (lf 14563942537) (lf 14563942537)) (node (lf 11732412989545260630046) (lf 936839989810561062) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 129757942939812) (lf 810742500255236140)) (node (node (lf 12953329809) (lf 8855491096656953032756) (lf 12953329809) (lf 12953329809)) (node (lf 57729796874249) (lf 8560172030501967134728) (lf 57729796874249) (lf 57729796874249)) (lf 13577312604388730732592) (lf 102263910105146))) (node (node (node (lf 1138699) (lf 1117021359509012586) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 1035933474257174592) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307415701) (lf 5903651740395191353366) (lf 119311307415701) (lf 119311307415701)) (lf 3391789)) (node (node (lf 10403111059) (lf 8486313016404165951532) (lf 10403111059) (lf 10403111059)) (node (lf 4228309031) (lf 8855401037858544992332) (lf 4228309031) (lf 4228309031)) (node (lf 14832738461) (lf 8560181054193896308774) (lf 14832738461) (lf 14832738461)) (lf 3391851)) (node (node (lf 6862900449933387776138) (lf 9150422829054728552500) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13624713411) (lf 6124949611188743929864) (lf 13624713411) (lf 13624713411)) (lf 66527500755017) (lf 819754097288069172)) (node (node (lf 1351717) (lf 8855301946572114755638) (lf 1351717) (lf 1351717)) (node (lf 1053962173196812426) (lf 7305577262904345001996) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 111830139851395718072385586) (lf 1035933476740448320)))) (node (node (node (node (lf 286739) (lf 136348502523976) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 8265096208204882935862) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465227) (lf 720652910354235404) (lf 5436465227) (lf 5436465227)) (lf 1007723)) (node (node (lf 112710479093893) (lf 8855247889082935050268) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450033) (lf 8634040102376557953088) (lf 1450033) (lf 1450033)) (node (lf 972895731106496662) (lf 7969714100451206758426) (lf 972895731106496662) (lf 972895731106496662)) (lf 3375425)) (node (node (lf 12147925125) (lf 7822284272944942678060) (lf 12147925125) (lf 12147925125)) (node (lf 991285) (lf 9150566962934502342742) (lf 991285) (lf 991285)) (node (lf 15101206689) (lf 7969930296323065118788) (lf 15101206689) (lf 15101206689)) (lf 3506553)) (node (node (lf 990879889489084564) (lf 7896125296833490157620) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630279) (lf 7231844327605877866504) (lf 1630279) (lf 1630279)) (lf 1941613) (lf 1116991672695062580))) (node (node (node (lf 1597587) (lf 1053958870366240852) (lf 1597587) (lf 1597587)) (node (lf 401417) (lf 864793387868880954) (lf 401417) (lf 401417)) (node (lf 131955422757008) (lf 7674638245168773726220) (lf 131955422757008) (lf 131955422757008)) (lf 3178761)) (node (node (lf 1433735) (lf 8486367050803601473564) (lf 1433735) (lf 1433735)) (node (lf 1080969475564880016) (lf 9150666030031676768320) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 16711885015) (lf 7305703374689027883040) (lf 16711885015) (lf 16711885015)) (lf 3375445)) (node (node (lf 14429708439) (lf 8855355984270085161004) (lf 14429708439) (lf 14429708439)) (node (lf 4094124085) (lf 747674512212148236) (lf 4094124085) (lf 4094124085)) (lf 15772442787) (lf 837755301926486044)) (node (node (lf 53330676293661) (lf 8855401024664405458996) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120453641) (lf 7674611221371986198536) (lf 44535120453641) (lf 44535120453641)) (lf 1974507) (lf 1008906381149601846))) (node (node (node (lf 7231862348606289805445) (lf 1117012563684425818) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8633913991695816810634) (lf 9150548933142830039098) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8043744303020015894674) (lf 7231844334202947633172) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3293467)) (node (node (lf 14026940553) (lf 9150620974244193681436) (lf 14026940553) (lf 14026940553)) (node (lf 12550824083) (lf 1053962166686400584) (lf 12550824083) (lf 12550824083)) (node (lf 14698504347) (lf 8560054953404329705510) (lf 14698504347) (lf 14698504347)) (lf 3318163)) (node (node (lf 118757323341960) (lf 7527091336166825705524) (lf 118757323341960) (lf 118757323341960)) (node (lf 35738356162593) (lf 936845487368699952) (lf 35738356162593) (lf 35738356162593)) (lf 13208400238713586335782) (lf 864785695783780396)) (node (node (lf 8265006124671624773776) (lf 8043618185729653817398) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 58829979623499) (lf 7969930263337716285448) (lf 58829979623499) (lf 58829979623499)) (lf 132507057856721) (lf 1053944576715079738))) (node (node (node (lf 614411) (lf 6641602571436743295004) (lf 614411) (lf 614411)) (node (lf 1062946280693907620) (lf 7896125303430559924288) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 972894631594852500) (lf 7674593214670058078230) (lf 972894631594852500) (lf 972894631594852500)) (lf 3375413)) (node (node (lf 14161240211) (lf 6863008545114027376684) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 9150593979034708475980) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843359) (lf 7969786166841337839658) (lf 1843359) (lf 1843359)) (lf 3408241)) (node (node (lf 8043618172539877081226) (lf 7896071253637961613364) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161600707) (lf 6124985639985762959368) (lf 14161600707) (lf 14161600707)) (lf 8121098345) (lf 864790093830291508)) (node (node (lf 12148056227) (lf 963870381587365942) (lf 12148056227) (lf 12148056227)) (node (lf 44535388872717) (lf 8559955859918876213260) (lf 44535388872717) (lf 44535388872717)) (lf 15168323762) (lf 1116998269764829248)))) (node (node (node (node (lf 1138821) (lf 981896878281670732) (lf 1138821) (lf 1138821)) (node (lf 7046750245) (lf 8855401025763917086774) (lf 7046750245) (lf 7046750245)) (node (lf 53331750395977) (lf 7674566187574735667212) (lf 53331750395977) (lf 53331750395977)) (lf 1007677)) (node (node (lf 7526974222789667537028) (lf 8264961085922410414108) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7583834161) (lf 8486484164185122619456) (lf 7583834161) (lf 7583834161)) (node (lf 66526426882133) (lf 7453250302382673575962) (lf 66526426882133) (lf 66526426882133)) (lf 3162439)) (node (node (lf 117110136348821) (lf 8486367059599694495788) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638576050203) (lf 8855491115348650704982) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 8560226107782356140102) (lf 1859683) (lf 1859683)) (lf 3391869)) (node (node (lf 1302559) (lf 8633995059783214399540) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 6493992579054663139336) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7584194637) (lf 864791193073483830))) (node (node (node (lf 4630585349) (lf 1117009265149542484) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 9150449853951027707962) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 6272568606372032331796) (lf 5839167571) (lf 5839167571)) (lf 3178765)) (node (node (lf 2214731789) (lf 918820090991411228) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 963886874261880904) (lf 3959857203) (lf 3959857203)) (node (lf 1117015867454570708) (lf 6272640672762163413028) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3490133)) (node (node (lf 10805764245) (lf 8855401020266358947884) (lf 10805764245) (lf 10805764245)) (node (lf 4362575917) (lf 972854493581082636) (lf 4362575917) (lf 4362575917)) (lf 15906709701) (lf 918820095219302428)) (node (node (lf 12953329823) (lf 8855419039062914973748) (lf 12953329823) (lf 12953329823)) (node (lf 48933703852101) (lf 7969786148149640167432) (lf 48933703852101) (lf 48933703852101)) (lf 1925295) (lf 1053942377423388726))) (node (node (node (lf 581639) (lf 1080987064931844192) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 9150620990736868098106) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974708232082422267924) (lf 7305658332095684329492) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3522845)) (node (node (lf 7674638256168252833928) (lf 6862999537914772619308) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 93091568025196665124454420) (lf 1080987063388209224) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14832853205) (lf 8560081975002093977638) (lf 14832853205) (lf 14832853205)) (lf 3473761)) (node (node (lf 50031738724379) (lf 8264961099116549947444) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581232) (lf 936857582399258694) (lf 1581232) (lf 1581232)) (lf 128108608413863) (lf 954857688331354156)) (node (node (lf 12013838499) (lf 864791188845625398) (lf 12013838499) (lf 12013838499)) (node (lf 120410282221763) (lf 5682263784414951669772) (lf 120410282221763) (lf 120410282221763)) (lf 958563) (lf 105562176553024))) (node (node (node (lf 1663115) (lf 774704902646890524) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 8855355995265201438784) (lf 1433647) (lf 1433647)) (node (lf 48934106488855) (lf 891795194289569814) (lf 48934106488855) (lf 48934106488855)) (lf 3424567)) (node (node (lf 46732801122323) (lf 7822239236948668891180) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282380438) (lf 9150666036628746534988) (lf 12282380438) (lf 12282380438)) (node (lf 123159933796510) (lf 7674728336952530599984) (lf 123159933796510) (lf 123159933796510)) (lf 3506545)) (node (node (lf 33537319477275) (lf 8633941016587685855284) (lf 33537319477275) (lf 33537319477275)) (node (lf 8338874188302428700867) (lf 6051207670890045292552) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16712016103) (lf 954862086109429812)) (node (node (lf 12148056197) (lf 1053942375476953142) (lf 12148056197) (lf 12148056197)) (node (lf 112713566560397) (lf 7674521151578461880332) (lf 112713566560397) (lf 112713566560397)) (lf 8121147495) (lf 112159514787912))))) (node (node (node (node (node (lf 90117) (lf 119856096297032) (lf 90117) (lf 90117)) (node (lf 100617059360931) (lf 8043699250522946633782) (lf 100617059360931) (lf 100617059360931)) (node (lf 130305886822541) (lf 7231817308207136849932) (lf 130305886822541) (lf 130305886822541)) (lf 7986667575)) (node (node (lf 81000834017446539126980612) (lf 810733699665920028) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 8486457142587358347328) (lf 4228243495) (lf 4228243495)) (node (lf 119311441748167) (lf 6125039693076896153626) (lf 119311441748167) (lf 119311441748167)) (lf 3473723)) (node (node (lf 14295408787) (lf 8855256905078282829868) (lf 14295408787) (lf 14295408787)) (node (lf 450613) (lf 8634058127770183745620) (lf 450613) (lf 450613)) (node (lf 193520556703776) (lf 891820483057057854) (lf 193520556703776) (lf 193520556703776)) (lf 3506547)) (node (node (lf 10478020865789331144716) (lf 963869282075738164) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13758931139) (lf 8559964864919107715080) (lf 13758931139) (lf 13758931139)) (lf 13355992207901063921706) (lf 1008905281637974068))) (node (node (node (lf 1204359) (lf 1117004867103031372) (lf 1204359) (lf 1204359)) (node (lf 860199) (lf 8855446061760190873654) (lf 860199) (lf 860199)) (node (lf 101553901283135817486237712) (lf 7453232280287582666764) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3162371)) (node (node (lf 1187979) (lf 837755297430192156) (lf 1187979) (lf 1187979)) (node (lf 132504104607917) (lf 8855446067257749012544) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769429) (lf 7969885237237047148570) (lf 66526963769429) (lf 66526963769429)) (lf 3162443)) (node (node (lf 10256777031044682629126) (lf 954857684640268332) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 102816351084699) (lf 9150639022727563657306) (lf 102816351084699) (lf 102816351084699)) (lf 1925347) (lf 3539325)) (node (node (lf 4228112407) (lf 8486457135990288580660) (lf 4228112407) (lf 4228112407)) (node (lf 1035945575395639430) (lf 6494001586253917896712) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 15906726061) (lf 918834388870463542))) (node (node (node (lf 13221568645) (lf 1080981567642140758) (lf 13221568645) (lf 13221568645)) (node (lf 102815948431523) (lf 1035930175722291258) (lf 102815948431523) (lf 102815948431523)) (node (lf 14295916739) (lf 7305604288900155785236) (lf 14295916739) (lf 14295916739)) (lf 3293455)) (node (node (lf 5436088337) (lf 1116978477548503068) (lf 5436088337) (lf 5436088337)) (node (lf 12550840499) (lf 1117009263874179144) (lf 12550840499) (lf 12550840499)) (node (lf 12765696388194831515674) (lf 8560036937906308562980) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3473751)) (node (node (lf 14563860617) (lf 9150620983040286703660) (lf 14563860617) (lf 14563860617)) (node (lf 35738356244535) (lf 891797396467007514) (lf 35738356244535) (lf 35738356244535)) (lf 129757943185572) (lf 1080949681804935196)) (node (node (lf 106113677893777) (lf 9150593965840568942644) (lf 106113677893777) (lf 106113677893777)) (node (lf 57729259970569) (lf 7305793433487435923464) (lf 57729259970569) (lf 57729259970569)) (lf 1657386792527921200) (lf 1116992772475125814))) (node (node (node (lf 1122313) (lf 1117019160485757030) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307602444) (lf 963875879145504832) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121510330785941) (lf 7674737328758622568468) (lf 121510330785941) (lf 121510330785941)) (lf 3309863)) (node (node (lf 10403094675) (lf 7896017206044386557996) (lf 10403094675) (lf 10403094675)) (node (lf 12148048020) (lf 1117024657037197384) (lf 12148048020) (lf 12148048020)) (node (lf 15101304989) (lf 7674728331454972461094) (lf 15101304989) (lf 15101304989)) (lf 3424615)) (node (node (lf 120407060603027) (lf 7084387492795500675124) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033730115) (lf 5460866824533992112136) (lf 5033730115) (lf 5033730115)) (lf 66528037642343) (lf 1080958477897957420)) (node (node (lf 12013887651) (lf 8265006136212335362102) (lf 12013887651) (lf 12013887651)) (node (lf 1053954476615417994) (lf 6493920523659648335884) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 974899) (lf 981890281211904064)))) (node (node (node (node (lf 155659) (lf 128652189450312) (lf 155659) (lf 155659)) (node (lf 1035923583015338118) (lf 8855355989767643299894) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898132620) (lf 7969687071156861091852) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2040024)) (node (node (lf 112710479126669) (lf 8264952078723155656732) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745452199) (lf 8043744292016778559552) (lf 11745452199) (lf 11745452199)) (node (lf 14430134471) (lf 7305631313796454940698) (lf 14430134471) (lf 14430134471)) (lf 3277119)) (node (node (lf 10537312389) (lf 9150422824656682041388) (lf 10537312389) (lf 10537312389)) (node (lf 991287) (lf 9150639019429028773972) (lf 991287) (lf 991287)) (node (lf 15101304993) (lf 7674737355146901635140) (lf 15101304993) (lf 15101304993)) (lf 3424633)) (node (node (lf 121506840682637) (lf 1053941275965325364) (lf 121506840682637) (lf 121506840682637)) (node (lf 13758931077) (lf 7969687068957837836296) (lf 13758931077) (lf 13758931077)) (lf 15772442795) (lf 1053941278180196404))) (node (node (node (lf 1335435) (lf 1008922873824018516) (lf 1335435) (lf 1335435)) (node (lf 7046832165) (lf 8855491097756464660534) (lf 7046832165) (lf 7046832165)) (node (lf 132506252353681) (lf 7674611223571009454092) (lf 132506252353681) (lf 132506252353681)) (lf 3482023)) (node (node (lf 1302667) (lf 7822284264148849655836) (lf 1302667) (lf 1302667)) (node (lf 1080969475564880044) (lf 9150620994035402981440) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 136903762043093) (lf 8560262112390119358490) (lf 136903762043093) (lf 136903762043093)) (lf 3178833)) (node (node (lf 12282159251) (lf 8043699245025388494892) (lf 12282159251) (lf 12282159251)) (node (lf 102816283967642) (lf 9150666050922397696102) (lf 102816283967642) (lf 102816283967642)) (lf 15504007363) (lf 810733704162213916)) (node (node (lf 1302683) (lf 8265105214304626065460) (lf 1302683) (lf 1302683)) (node (lf 40136939708425) (lf 7969741112153366380552) (lf 40136939708425) (lf 40136939708425)) (lf 1941709) (lf 963870385144250422))) (node (node (node (lf 11074183301) (lf 1053962168901124186) (lf 11074183301) (lf 11074183301)) (node (lf 129205167022243) (lf 9150503897146556252218) (lf 129205167022243) (lf 129205167022243)) (node (lf 14430134419) (lf 6125039689778361270292) (lf 14430134419) (lf 14430134419)) (lf 3277079)) (node (node (lf 14026940557) (lf 9150548916650155622428) (lf 14026940557) (lf 14026940557)) (node (lf 12282388643) (lf 1080981565829988424) (lf 12282388643) (lf 12282388643)) (node (lf 121510733373595) (lf 8560081973902582349860) (lf 121510733373595) (lf 121510733373595)) (lf 3440987)) (node (node (lf 87970997764232) (lf 6863008549512073887796) (lf 87970997764232) (lf 87970997764232)) (node (lf 1581121) (lf 936839990213214246) (lf 1581121) (lf 1581121)) (lf 1892455) (lf 819749699509993516)) (node (node (lf 15100813457) (lf 9150639001836842729524) (lf 15100813457) (lf 15100813457)) (node (lf 57730333745161) (lf 7674737322161552801800) (lf 57730333745161) (lf 57730333745161)) (lf 16175145169) (lf 918836587893719098))) (node (node (node (lf 106507) (lf 1117021359777448042) (lf 106507) (lf 106507)) (node (lf 130304007577765) (lf 1053947873035092032) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510330671253) (lf 6272586621870053474326) (lf 121510330671253) (lf 121510330671253)) (lf 3440941)) (node (node (lf 12013723795) (lf 8633886968994110799916) (lf 12013723795) (lf 12013723795)) (node (lf 4228309015) (lf 8634058123372137234508) (lf 4228309015) (lf 4228309015)) (node (lf 8265136760400524181660) (lf 7969930279830390702118) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3441003)) (node (node (lf 8043492070650799079562) (lf 864790089333997620) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161584323) (lf 7231754255613330292744) (lf 14161584323) (lf 14161584323)) (lf 8121032807) (lf 819754097556504628)) (node (node (lf 3557138469) (lf 9150449851752004452406) (lf 3557138469) (lf 3557138469)) (node (lf 44535388921925) (lf 7453151215494289850380) (lf 44535388921925) (lf 44535388921925)) (lf 1859795) (lf 1053947875249963072)))) (node (node (node (node (lf 548883) (lf 136348770959432) (lf 548883) (lf 548883)) (node (lf 3288653861) (lf 9150539923744552026166) (lf 3288653861) (lf 3288653861)) (node (lf 5436465223) (lf 7231844329804901122060) (lf 5436465223) (lf 5436465223)) (lf 1007707)) (node (node (lf 112711552835717) (lf 9150395794262824747036) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362477613) (lf 8855401031261475225664) (lf 4362477613) (lf 4362477613)) (node (lf 1777753) (lf 6272640667264605274138) (lf 1777753) (lf 1777753)) (lf 3408193)) (node (node (lf 14295408773) (lf 7896071249239915102252) (lf 14295408773) (lf 14295408773)) (node (lf 991297) (lf 9150593984532266614870) (lf 991297) (lf 991297)) (node (lf 123709890961569) (lf 8560226106682844512324) (lf 123709890961569) (lf 123709890961569)) (lf 3187075)) (node (node (lf 990879889489084556) (lf 8043699249423435006004) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 56630687899719) (lf 7305631303900850290696) (lf 56630687899719) (lf 56630687899719)) (lf 7584194667) (lf 1116991672963498036))) (node (node (node (lf 1597603) (lf 1080980467862077524) (lf 1597603) (lf 1597603)) (node (lf 860209) (lf 7822284280641524072506) (lf 860209) (lf 860209)) (node (lf 1080987069898653840) (lf 8560081960708442816524) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3227913)) (node (node (lf 1433759) (lf 8633941003393546321948) (lf 1433759) (lf 1433759)) (node (lf 1080969475564863632) (lf 954875276826345544) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15101272277) (lf 7305793446681575456800) (lf 15101272277) (lf 15101272277)) (lf 3391829)) (node (node (lf 14429905047) (lf 9150503889449974857772) (lf 14429905047) (lf 14429905047)) (node (lf 4094124077) (lf 765688910319009804) (lf 4094124077) (lf 4094124077)) (lf 15638225093) (lf 864776899690758172)) (node (node (lf 10625612834976808796176) (lf 9150548929844295155764) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57730333745223) (lf 7231916385199915925512) (lf 57730333745223) (lf 57730333745223)) (lf 1974503) (lf 1008906381418037302))) (node (node (node (lf 73735) (lf 1035951068658057312) (lf 73735) (lf 73735)) (node (lf 8633913990596238000266) (lf 8634058113476532584506) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1744981) (lf 7305631310497920057364) (lf 1744981) (lf 1744981)) (lf 3375389)) (node (node (lf 11879587985) (lf 9150638988642703196188) (lf 11879587985) (lf 11879587985)) (node (lf 6863008549520194945170) (lf 1080983764853276744) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 120410684874907) (lf 7305703377987562766374) (lf 120410684874907) (lf 120410684874907)) (lf 3375457)) (node (node (lf 118757994446984) (lf 7822239241346715402292) (lf 118757994446984) (lf 118757994446984)) (node (lf 4362477601) (lf 936845487771353136) (lf 4362477601) (lf 4362477601)) (lf 128108608643239) (lf 94567060275244)) (node (node (lf 2886000675) (lf 8264979114614571089974) (lf 2886000675) (lf 2886000675)) (node (lf 58829979639883) (lf 8560226073697495678984) (lf 58829979639883) (lf 58829979639883)) (lf 132507057856689) (lf 1116994971229945914))) (node (node (node (lf 1155211) (lf 6715389547731715719196) (lf 1155211) (lf 1155211)) (node (lf 1062946280693907596) (lf 8265060184905422045248) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 990909030104334484) (lf 7453250300183650320406) (lf 990909030104334484) (lf 990909030104334484)) (lf 3424565)) (node (node (lf 7748434236364146507923) (lf 7084369473998944649260) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730988573316399126) (lf 9150621000632472748108) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1794263) (lf 7969885246033140170794) (lf 1794263) (lf 1794263)) (lf 3441009)) (node (node (lf 1286173) (lf 8043645206227906461748) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 7231790284410349322248) (lf 15235342531) (lf 15235342531)) (lf 7584161865) (lf 98965106786356)) (node (node (lf 99517413499013) (lf 981884780365283382) (lf 99517413499013) (lf 99517413499013)) (node (lf 12249124497688531386436) (lf 5682272791614206427148) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 991349) (lf 1116998270033264704)))) (node (node (node (node (lf 1204357) (lf 1008918476045942860) (lf 1204357) (lf 1204357)) (node (lf 401447) (lf 9150548930943806783542) (lf 401447) (lf 401447)) (node (lf 62127843418185) (lf 6272631652368769122316) (lf 62127843418185) (lf 62127843418185)) (lf 892989)) (node (node (lf 7527046280383705464964) (lf 8633895967397272535068) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751783085) (lf 8634058116775067467840) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287348809) (lf 7969759136447480545306) (lf 53332287348809) (lf 53332287348809)) (lf 3227975)) (node (node (lf 117110136283269) (lf 8633941012189639344172) (lf 117110136283269) (lf 117110136283269)) (node (lf 94905178124558541550665770) (lf 9150666042126304673878) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7181492323) (lf 8560262136579375169606) (lf 7181492323) (lf 7181492323)) (lf 3416479)) (node (node (lf 2214846487) (lf 8855355988668131672116) (lf 2214846487) (lf 2214846487)) (node (lf 127008023044291) (lf 7305649318299359805448) (lf 127008023044291) (lf 127008023044291)) (lf 7584194605) (lf 864791193341919286))) (node (node (node (lf 4630683653) (lf 981902375839809622) (lf 4630683653) (lf 4630683653)) (node (lf 32438613270563) (lf 918836583665827898) (lf 32438613270563) (lf 32438613270563)) (node (lf 6107603027) (lf 6125012668180596998164) (lf 6107603027) (lf 6107603027)) (lf 3162383)) (node (node (lf 2214731785) (lf 981870486714122268) (lf 2214731785) (lf 2214731785)) (node (lf 3959873587) (lf 981901273039798344) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 6494001601647080685604) (lf 1794139) (lf 1794139)) (lf 3539285)) (node (node (lf 10134659209) (lf 8634058105779951190060) (lf 10134659209) (lf 10134659209)) (node (lf 4362575901) (lf 936830094608564244) (lf 4362575901) (lf 4362575901)) (lf 15906709669) (lf 954848892238331932)) (node (node (lf 123708011454623) (lf 9150566944242804670516) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729796874309) (lf 8560081958509419560968) (lf 57729796874309) (lf 57729796874309)) (lf 1892527) (lf 1053942377691824182))) (node (node (node (lf 1122439) (lf 1080987065200279648) (lf 1122439) (lf 1122439)) (node (lf 24741897609229) (lf 9150639005135377612858) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308434414017740820) (lf 7969759133148945661972) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3178785)) (node (node (lf 1204243) (lf 7084360466799689891884) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 1117015860944044104) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832853197) (lf 891803990382592038) (lf 14832853197) (lf 14832853197)) (lf 3490145)) (node (node (lf 85232590957989897410068490) (lf 8486322028001467220020) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581216) (lf 972888578441543754) (lf 1581216) (lf 1581216)) (lf 15504007335) (lf 963864887586111532)) (node (node (lf 15235063971) (lf 7527136373262611120182) (lf 15235063971) (lf 15235063971)) (node (lf 129206375243971) (lf 5903624713299868942348) (lf 129206375243971) (lf 129206375243971)) (lf 958547) (lf 105557948629003))) (node (node (node (lf 1155085) (lf 9150359765465805717532) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 9150503900445091135552) (lf 3288719403) (lf 3288719403)) (node (lf 12618104419557713788998) (lf 936831191234363414) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3309881)) (node (node (lf 46732801187861) (lf 7896026213243641315372) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617260679318) (lf 8043744303011894837332) (lf 100617260679318) (lf 100617260679318)) (node (lf 1843297) (lf 7674737344151785357360) (lf 1843297) (lf 1843297)) (lf 3359091)) (node (node (lf 15944730714125) (lf 8855301945472603127860) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 6124994647185017716744) (lf 1613893) (lf 1613893)) (lf 16712081641) (lf 954862086377865268)) (node (node (lf 810742502000967812) (lf 1080963973643829302) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 121510062301381) (lf 5903651734897633214476) (lf 121510062301381) (lf 121510062301381)) (lf 8121147479) (lf 116557292929096))))) (node (node (node (node (node (lf 155653) (lf 123154362794056) (lf 155653) (lf 155653)) (node (lf 127005875298467) (lf 8265060179407863906358) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854109071898132676) (lf 7305604284502109274124) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2039929)) (node (node (lf 86321394720901) (lf 7527082315773431414812) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879702699) (lf 8634031095177303195712) (lf 11879702699) (lf 11879702699)) (node (lf 119311441748119) (lf 6272613645666841002010) (lf 119311441748119) (lf 119311441748119)) (lf 3506491)) (node (node (lf 99516339626131) (lf 9150404810258172526636) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120623157) (lf 9150566961834990714964) (lf 8120623157) (lf 8120623157)) (node (lf 1585320401054597152) (lf 936856480001851454) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3252619)) (node (node (lf 10478020867438799912972) (lf 981883680853655604) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 14295802051) (lf 5903651732698609958920) (lf 14295802051) (lf 14295802051)) (lf 13355992207901063725098) (lf 1008905281906409524))) (node (node (node (lf 1335431) (lf 963886877550231636) (lf 1335431) (lf 1335431)) (node (lf 7046750217) (lf 9150593966940080570422) (lf 7046750217) (lf 7046750217)) (node (lf 132506252353741) (lf 6494019602851450667020) (lf 132506252353741) (lf 132506252353741)) (lf 3195139)) (node (node (lf 1187975) (lf 8855274910680699322396) (lf 1187975) (lf 1187975)) (node (lf 132503030833297) (lf 9150593972437638709312) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426865737) (lf 7674755346455666966554) (lf 66526426865737) (lf 66526426865737)) (lf 3440973)) (node (node (lf 10256777044238822162438) (lf 981879282807144492) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12550815914) (lf 9150666044325327929434) (lf 12550815914) (lf 12550815914)) (lf 1859779) (lf 3383707)) (node (node (lf 10805829783) (lf 8634031088580233429044) (lf 10805829783) (lf 10805829783)) (node (lf 44535120453701) (lf 7231871349203642138632) (lf 44535120453701) (lf 44535120453701)) (lf 1974509) (lf 954863185621057590))) (node (node (node (lf 10000375941) (lf 1117010364661170262) (lf 10000375941) (lf 10000375941)) (node (lf 129204227498147) (lf 1053944574500208698) (lf 129204227498147) (lf 129204227498147)) (node (lf 14295916691) (lf 7453178241490100633620) (lf 14295916691) (lf 14295916691)) (lf 3326223)) (node (node (lf 9731940489) (lf 9150503880653881835548) (lf 9731940489) (lf 9731940489)) (node (lf 12148170915) (lf 981902372551442504) (lf 12148170915) (lf 12148170915)) (node (lf 14832853195) (lf 7305676355290286866468) (lf 14832853195) (lf 14832853195)) (lf 3490135)) (node (node (lf 14563942549) (lf 8855491092258906521644) (lf 14563942549) (lf 14563942549)) (node (lf 96111964126363120197550110) (lf 792721503602212896) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 127558517031076) (lf 1116978478555529244)) (node (node (lf 123705863938193) (lf 8855473082258443518004) (lf 123705863938193) (lf 123705863938193)) (node (lf 57730333810761) (lf 7674728314962298044424) (lf 57730333810761) (lf 57730333810761)) (lf 1657386792527724592) (lf 864793392365174842))) (node (node (node (lf 9740205138888510980100) (lf 1117019160754192486) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390292645) (lf 981890277923422272) (lf 97318390292645) (lf 97318390292645)) (node (lf 117112149942421) (lf 7969885233938512265236) (lf 117112149942421) (lf 117112149942421)) (lf 3309867)) (node (node (lf 12013707411) (lf 8043591158634331406380) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 8634031101774372962380) (lf 1499191) (lf 1499191)) (node (lf 14832804045) (lf 7453376409769309945894) (lf 14832804045) (lf 14832804045)) (lf 3457383)) (node (node (lf 120409073885339) (lf 8633913994989921583156) (lf 120409073885339) (lf 120409073885339)) (node (lf 5033746499) (lf 5682227753418909384712) (lf 5033746499) (lf 5033746499)) (lf 62129454243913) (lf 1116987274648551468)) (node (node (lf 15235113123) (lf 8486367065097252634678) (lf 15235113123) (lf 15235113123)) (node (lf 1053962173263995018) (lf 666609714825691148) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 1007699) (lf 1008911878707740736)))) (node (node (node (node (lf 286731) (lf 131950455947336) (lf 286731) (lf 286731)) (node (lf 1035927981061849222) (lf 9150503894947532996662) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854107422429315212) (lf 6125039685380314759180) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16712007896)) (node (node (lf 112711552868493) (lf 8486313007608072929308) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433771) (lf 8265105220901695832128) (lf 1433771) (lf 1433771)) (node (lf 14430134423) (lf 7453205266386399789082) (lf 14430134423) (lf 14430134423)) (lf 3309887)) (node (node (lf 12147990677) (lf 864785691287486508) (lf 12147990677) (lf 12147990677)) (node (lf 532533) (lf 9150666041026793046100) (lf 532533) (lf 532533)) (node (lf 15101272273) (lf 7969885260326791331908) (lf 15101272273) (lf 15101272273)) (lf 3449251)) (node (node (lf 121506572181645) (lf 1080962874132201524) (lf 121506572181645) (lf 121506572181645)) (node (lf 14295801989) (lf 6051252706886319079432) (lf 14295801989) (lf 14295801989)) (lf 15772246187) (lf 1080962875676033076))) (node (node (node (lf 1597579) (lf 1008922874092453972) (lf 1597579) (lf 1597579)) (node (lf 303113) (lf 9150639002936354357302) (lf 303113) (lf 303113)) (node (lf 131956429430988) (lf 7969759128750899150860) (lf 131956429430988) (lf 131956429430988)) (lf 3514795)) (node (node (lf 1433739) (lf 7896071240443822080028) (lf 1433739) (lf 1433739)) (node (lf 1080961229026328720) (lf 8855491103254022799424) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564384981) (lf 6125057710773940551712) (lf 14564384981) (lf 14564384981)) (lf 3244369)) (node (node (lf 14429642899) (lf 8265060173910305767468) (lf 14429642899) (lf 14429642899)) (node (lf 102816283967642) (lf 9150666053121420951658) (lf 102816283967642) (lf 102816283967642)) (lf 15504007331) (lf 819740903148535836)) (node (node (lf 1302679) (lf 8486466143189543338036) (lf 1302679) (lf 1302679)) (node (lf 48933703852103) (lf 8560036922513145774088) (lf 48933703852103) (lf 48933703852103)) (lf 1941677) (lf 981884783385329718))) (node (node (node (lf 13221666949) (lf 1080983766665396314) (lf 13221666949) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 9150539925943575281722) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698569923) (lf 6272613642368306118676) (lf 14698569923) (lf 14698569923)) (lf 3293463)) (node (node (lf 10805715081) (lf 9150566931048665137180) (lf 10805715081) (lf 10805715081)) (node (lf 12282388627) (lf 1117010363385823304) (lf 12282388627) (lf 12282388627)) (node (lf 14698569931) (lf 7969885242734605287460) (lf 14698569931) (lf 14698569931)) (lf 3473755)) (node (node (lf 972865490509791368) (lf 7084369478396991160372) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 4362592305) (lf 909820591069544490) (lf 4362592305) (lf 4362592305)) (lf 57731273252903) (lf 837764098019508268)) (node (node (lf 15101075617) (lf 9150666023434607001652) (lf 15101075617) (lf 15101075617)) (node (lf 99135754527527676485877828) (lf 7969885227341442498568) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16175145137) (lf 981886982677020730))) (node (node (node (lf 221195) (lf 1117024658043895920) (lf 221195) (lf 221195)) (node (lf 130303739076749) (lf 1080969471201968192) (lf 130303739076749) (lf 130303739076749)) (node (lf 990910679573217476) (lf 6272613643467817746454) (lf 990910679573217476) (lf 990910679573217476)) (lf 3457325)) (node (node (lf 14161207443) (lf 8855247897879028072492) (lf 14161207443) (lf 14161207443)) (node (lf 7986470967) (lf 9150566957436944203852) (lf 7986470967) (lf 7986470967)) (node (lf 1843419) (lf 8560226090190170095654) (lf 1843419) (lf 1843419)) (lf 3457387)) (node (node (lf 8043618172539944263818) (lf 7527136372163099492404) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15235326147) (lf 5682263782215928414216) (lf 15235326147) (lf 15235326147)) (lf 7047274569) (lf 837768496066019380)) (node (node (lf 99517413499043) (lf 918834384642572342) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535388921869) (lf 7674512144379207122956) (lf 44535388921869) (lf 44535388921869)) (lf 1859763) (lf 1080969472745799744)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954875280517398604) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319525) (lf 8486466144289054965814) (lf 319525) (lf 319525)) (node (lf 5302214727) (lf 7305631306099873546252) (lf 5302214727) (lf 5302214727)) (lf 1007675)) (node (node (lf 112711552966797) (lf 6863008536317934354460) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583703085) (lf 9150548936441364922432) (lf 7583703085) (lf 7583703085)) (node (lf 53332287348821) (lf 7969741122048971030554) (lf 53332287348821) (lf 53332287348821)) (lf 3547567)) (node (node (lf 14295670933) (lf 8043645201829859950636) (lf 14295670933) (lf 14295670933)) (node (lf 1405189058732671028) (lf 8855473100950141190230) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 123709890896033) (lf 8560262135479863541828) (lf 123709890896033) (lf 123709890896033)) (lf 3219847)) (node (node (lf 990878240020267148) (lf 8265060178308352278580) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98530627489893313900199942) (lf 7674566185375712411656) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7315742797) (lf 837769595309211702))) (node (node (node (lf 7158066364012550996100) (lf 1080980468130512980) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046832137) (lf 8043645209526441345082) (lf 7046832137) (lf 7046832137)) (node (lf 131956429430928) (lf 7969903243938975268876) (lf 131956429430928) (lf 131956429430928)) (lf 3260681)) (node (node (lf 783713206245867654) (lf 8855301932278463594524) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 1466419) (lf 963882476215304264) (lf 1466419) (lf 1466419)) (node (lf 16711885013) (lf 7674728328156437577760) (lf 16711885013) (lf 16711885013)) (lf 3424597)) (node (node (lf 118209782145171) (lf 8634031084182186917932) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124061) (lf 792710508083281932) (lf 4094124061) (lf 4094124061)) (lf 15638225061) (lf 85770967253020)) (node (node (lf 10625756967207516225552) (lf 8265123228703135580212) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933166964745) (lf 7305703361494888349704) (lf 48933166964745) (lf 48933166964745)) (lf 1974447) (lf 1035927978913873974))) (node (node (node (lf 188423) (lf 1035951068926492768) (lf 188423) (lf 188423)) (node (lf 8633913991695749628042) (lf 9150566947541339553850) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12544308436063486623812) (lf 7453205263087864905748) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3440925)) (node (node (lf 14027071633) (lf 9150666010240467468316) (lf 14027071633) (lf 14027071633)) (node (lf 3557187605) (lf 1117012562409111624) (lf 3557187605) (lf 3557187605)) (node (lf 990912328639266970) (lf 7453277330577507614758) (lf 990912328639266970) (lf 990912328639266970)) (lf 3408225)) (node (node (lf 118757994430600) (lf 7896026217641687826484) (lf 118757994430600) (lf 118757994430600)) (node (lf 11806208975238779502624) (lf 1044931878425788464) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 15638257863) (lf 94567328710700)) (node (node (lf 11208532131) (lf 8633913996089433210934) (lf 11208532131) (lf 11208532131)) (node (lf 58829979607107) (lf 8560262102494514708488) (lf 58829979607107) (lf 58829979607107)) (lf 132506789224625) (lf 1116994971498381370))) (node (node (node (lf 1269899) (lf 6862963500321660567580) (lf 1269899) (lf 1269899)) (node (lf 1062944631225090188) (lf 8486421113790339317824) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 990910679573102740) (lf 7674611229068567592982) (lf 990910679573102740) (lf 990910679573102740)) (lf 3506485)) (node (node (lf 1220629) (lf 819749695013699628) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 8855491109851092566092) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794207) (lf 7969903260431649685546) (lf 1794207) (lf 1794207)) (lf 3457393)) (node (node (lf 18143888236565) (lf 8265006135112823734324) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 7305577260705321746440) (lf 14161633475) (lf 14161633475)) (lf 8121032777) (lf 98965375221812)) (node (node (lf 12148121765) (lf 1008906378532159542) (lf 12148121765) (lf 12148121765)) (node (lf 12249124496039062568972) (lf 6272568601973985820684) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 958549) (lf 112155286896647)))) (node (node (node (node (lf 1335429) (lf 1053954472319729740) (lf 1335429) (lf 1335429)) (node (lf 3288653833) (lf 8265123229802647207990) (lf 3288653833) (lf 3288653833)) (node (lf 62128917192781) (lf 7305649320498383061004) (lf 62128917192781) (lf 62128917192781)) (lf 1711434936395595836)) (node (node (lf 7527046286980976582794) (lf 8855256896282189807644) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 132503030849709) (lf 9150566950839874437184) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769431) (lf 8560054946807259938842) (lf 66526963769431) (lf 66526963769431)) (lf 3260743)) (node (node (lf 7822230220957683957892) (lf 8855301941074556616748) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 94905178124558541550665754) (lf 8634085152666482901082) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6913024067) (lf 8560262142076933308496) (lf 6913024067) (lf 6913024067)) (lf 3441021)) (node (node (lf 4228128799) (lf 9150503893848021368884) (lf 4228128799) (lf 4228128799)) (node (lf 117661100425350) (lf 7674584199774221926408) (lf 117661100425350) (lf 117661100425350)) (lf 7315497005) (lf 100064618414134))) (node (node (node (lf 9463472261) (lf 1008923973335646294) (lf 9463472261) (lf 9463472261)) (node (lf 58827831877675) (lf 963872580610621498) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107619411) (lf 6272586620770541846548) (lf 6107619411) (lf 6107619411)) (lf 3211535)) (node (node (lf 3288473609) (lf 1008892084880998428) (lf 3288473609) (lf 3288473609)) (node (lf 3959840803) (lf 1008922871206674504) (lf 3959840803) (lf 3959840803)) (node (lf 1558312547387064394) (lf 7305658340891777351716) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3359063)) (node (node (lf 14563860629) (lf 9150566939844758159404) (lf 14563860629) (lf 14563860629)) (node (lf 4094074925) (lf 972858891627593748) (lf 4094074925) (lf 4094074925)) (lf 15637979301) (lf 981870490002604060)) (node (node (lf 10805813393) (lf 8486511179185817124916) (lf 10805813393) (lf 10805813393)) (node (lf 44535120437257) (lf 882780298319216648) (lf 44535120437257) (lf 44535120437257)) (lf 131957100691630) (lf 1080963975187660854))) (node (node (node (lf 1237127) (lf 1117015861950873696) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 9150666026733141884986) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12544308436063486509076) (lf 7674638249566820237332) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3244321)) (node (node (lf 1543675923) (lf 810742495758942252) (lf 1543675923) (lf 1543675923)) (node (lf 12148162724) (lf 1080990361923141704) (lf 12148162724) (lf 12148162724)) (node (lf 14832853149) (lf 936839987327385638) (lf 14832853149) (lf 14832853149)) (lf 3514795)) (node (node (lf 102815008792731) (lf 8633895980591412068404) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953452704) (lf 972891876573773904) (lf 12953452704) (lf 12953452704)) (lf 15503777959) (lf 981879286095626284)) (node (node (lf 11476983971) (lf 7822284278442500816950) (lf 11476983971) (lf 11476983971)) (node (lf 129207314784459) (lf 6051198665889813790732) (lf 129207314784459) (lf 129207314784459)) (lf 1007735) (lf 105562444988480))) (node (node (node (lf 24740957921293) (lf 6715425576528734748700) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719399) (lf 7896161332227578953792) (lf 3288719399) (lf 3288719399)) (node (lf 12618104419557713788950) (lf 7305793441184017317910) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3359035)) (node (node (lf 46732801122309) (lf 8043600165833586163756) (lf 46732801122309) (lf 46732801122309)) (node (lf 12282282134) (lf 8265105231896812109908) (lf 12282282134) (lf 12282282134)) (node (lf 53332287299617) (lf 7969885249331675054128) (lf 53332287299617) (lf 53332287299617)) (lf 3391859)) (node (node (lf 18143888187405) (lf 9150449850652492824628) (lf 18143888187405) (lf 18143888187405)) (node (lf 46734412161093) (lf 7231799291609604079624) (lf 46734412161093) (lf 46734412161093)) (lf 136355549880550) (lf 963869285364187188)) (node (node (lf 1368103) (lf 1116992771199664182) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 6125012663782550487052) (lf 114912724033677) (lf 114912724033677)) (lf 8121147447) (lf 116557561364552))))) (node (node (node (node (node (lf 286725) (lf 123154631229512) (lf 286725) (lf 286725)) (node (lf 127005875364007) (lf 8486421108292781178934) (lf 127005875364007) (lf 127005875364007)) (node (lf 8117504253868195217548) (lf 7453178237092054122508) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 13872496543863466164312)) (node (node (lf 95117487743109) (lf 7822230220953321111580) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702695) (lf 8855392024062220468288) (lf 11879702695) (lf 11879702695)) (node (lf 14564384967) (lf 720660606935629850) (lf 14564384967) (lf 14564384967)) (lf 3522875)) (node (node (lf 117108525670547) (lf 7084387488397454164012) (lf 117108525670547) (lf 117108525670547)) (node (lf 532535) (lf 9150593983432754987092) (lf 532535) (lf 532535)) (node (lf 15101305049) (lf 936857579513495614) (lf 15101305049) (lf 15101305049)) (lf 3375481)) (node (node (lf 121506572230797) (lf 1008905279020531764) (lf 121506572230797) (lf 121506572230797)) (node (lf 14295867589) (lf 6125012661583527231496) (lf 14295867589) (lf 14295867589)) (lf 109412288167125515646877738) (lf 1035926879670681652))) (node (node (node (lf 1597575) (lf 963886877818667092) (lf 1597575) (lf 1597575)) (node (lf 401445) (lf 8855473083357955145782) (lf 401445) (lf 401445)) (node (lf 123709085556881) (lf 7231889365801174908940) (lf 123709085556881) (lf 123709085556881)) (lf 3293443)) (node (node (lf 1302673) (lf 9150422815860589019164) (lf 1302673) (lf 1302673)) (node (lf 132504104607889) (lf 8634112159970596012096) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769417) (lf 7969903251635556663322) (lf 66526963769417) (lf 66526963769417)) (lf 3457357)) (node (node (lf 10256777044239291965446) (lf 1116987273641525292) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12550815898) (lf 9150639026026098540640) (lf 12550815898) (lf 12550815898)) (lf 1859747) (lf 100064886702087)) (node (node (lf 1319071) (lf 8855392017465150701620) (lf 1319071) (lf 1319071)) (node (lf 48933166964805) (lf 7305658325498614562824) (lf 48933166964805) (lf 48933166964805)) (lf 16175177933) (lf 954863185889493046))) (node (node (node (lf 11074117765) (lf 1008926172627337306) (lf 11074117765) (lf 11074117765)) (node (lf 129205167038635) (lf 1080966172667084858) (lf 129205167038635) (lf 129205167038635)) (node (lf 14698602707) (lf 7674539170375017906196) (lf 14698602707) (lf 14698602707)) (lf 3162391)) (node (node (lf 10805715085) (lf 9150539909450900865052) (lf 10805715085) (lf 10805715085)) (node (lf 12148170899) (lf 1008923970718318664) (lf 12148170899) (lf 12148170899)) (node (lf 14832853147) (lf 7305703376888051138596) (lf 14832853147) (lf 14832853147)) (lf 3359067)) (node (node (lf 14563844233) (lf 9150638997438796218412) (lf 14563844233) (lf 14563844233)) (node (lf 11732417495893667069982) (lf 792724801734443046) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 129757540286628) (lf 1116978478823964700)) (node (node (lf 123708011454621) (lf 9150620987438333214772) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933703852041) (lf 7969876220142187741192) (lf 48933703852041) (lf 48933703852041)) (lf 1657386792259289136) (lf 102263641669690))) (node (node (node (lf 79174032212100) (lf 1080992562758418538) (lf 79174032212100) (lf 79174032212100)) (node (lf 95119232770189) (lf 1008911876090298432) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510599237829) (lf 7674755343157132083220) (lf 121510599237829) (lf 121510599237829)) (lf 3375405)) (node (node (lf 14161191059) (lf 8264952087519248678956) (lf 14161191059) (lf 14161191059)) (node (lf 4228309043) (lf 9150539935839179931724) (lf 4228309043) (lf 4228309043)) (node (lf 14832803997) (lf 7674737338654227218470) (lf 14832803997) (lf 14832803997)) (lf 3359083)) (node (node (lf 120409073868947) (lf 8855274923874838855732) (lf 120409073868947) (lf 120409073868947)) (node (lf 13356277955) (lf 5903588682303826657288) (lf 13356277955) (lf 13356277955)) (lf 7584161895) (lf 1116987274916986924)) (node (node (lf 8338730055520019054755) (lf 8633941017687197483062) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8634058123378647646346) (lf 7231790286609372577804) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 811091) (lf 1008911878976176192)))) (node (node (node (node (lf 548875) (lf 131950724382792) (lf 548875) (lf 548875)) (node (lf 1035927981531652230) (lf 7896161326730020814902) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8707854109071898083468) (lf 6272613637970259607564) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16712007896)) (node (node (lf 95118293049477) (lf 8633886960198017777692) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433767) (lf 8486466149786613104704) (lf 1433767) (lf 1433767)) (node (lf 14430036119) (lf 7674566195271317061658) (lf 14430036119) (lf 14430036119)) (lf 3350935)) (node (node (lf 14295474325) (lf 7527136367765052981292) (lf 14295474325) (lf 14295474325)) (node (lf 8120705077) (lf 8855419057754612645974) (lf 8120705077) (lf 8120705077)) (node (lf 15101272225) (lf 8560181070686570725444) (lf 15101272225) (lf 15101272225)) (lf 3473785)) (node (node (lf 720662262378037388) (lf 1116991671688036404) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 954875284410613892) (lf 6125039683181291503624) (lf 954875284410613892) (lf 954875284410613892)) (lf 1062978719843958954) (lf 1080962875944468532))) (node (node (node (lf 1335443) (lf 1035944471856726100) (lf 1335443) (lf 1335443)) (node (lf 860197) (lf 9150666024534118629430) (lf 860197) (lf 860197)) (node (lf 123159329734800) (lf 7305703363693911605260) (lf 123159329734800) (lf 123159329734800)) (lf 3383707)) (node (node (lf 1302663) (lf 8265006121918684200988) (lf 1302663) (lf 1302663)) (node (lf 8855301943827497320592) (lf 9150639008433912496192) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101272279) (lf 7453250305681208459296) (lf 15101272279) (lf 15101272279)) (lf 3342673)) (node (node (lf 12282224791) (lf 8633995055385167888428) (lf 12282224791) (lf 12282224791)) (node (lf 4362575931) (lf 738667312957390860) (lf 4362575931) (lf 4362575931)) (lf 15772442819) (lf 819740903416971292)) (node (node (lf 1318945) (lf 8634040095779488186420) (lf 1318945) (lf 1318945)) (node (lf 57729796874311) (lf 6494019600652427411464) (lf 57729796874311) (lf 57729796874311)) (lf 15906480301) (lf 981884783653765174))) (node (node (node (lf 13221798021) (lf 1117012563415990362) (lf 13221798021) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 8855401027962940342330) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698569875) (lf 720657308400746516) (lf 14698569875) (lf 14698569875)) (lf 3326231)) (node (node (lf 11879456905) (lf 9150593952646429409308) (lf 11879456905) (lf 11879456905)) (node (lf 12550824099) (lf 1008926169741606984) (lf 12550824099) (lf 12550824099)) (node (lf 14698569883) (lf 7969930278730879074340) (lf 14698569883) (lf 14698569883)) (lf 3490139)) (node (node (lf 118757994446996) (lf 819754093060210740) (lf 118757994446996) (lf 118757994446996)) (node (lf 4362592289) (lf 891809491497566256) (lf 4362592289) (lf 4362592289)) (lf 13208400238713586335814) (lf 864785695515344940)) (node (node (lf 123708011454609) (lf 7084387493895012302902) (lf 123708011454609) (lf 123708011454609)) (node (lf 1663051) (lf 8560181037701221892104) (lf 1663051) (lf 1663051)) (lf 16174948529) (lf 1008908580441292858))) (node (node (node (lf 352267) (lf 1117024658312331376) (lf 352267) (lf 352267)) (node (lf 792728653582860428) (lf 1116998268757803072) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990910679573217428) (lf 7305658333195195957270) (lf 990910679573217428) (lf 990910679573217428)) (lf 3522861)) (node (node (lf 12013756563) (lf 9150395803058917769260) (lf 12013756563) (lf 12013756563)) (node (lf 3691307031) (lf 8634085144969901506636) (lf 3691307031) (lf 3691307031)) (node (lf 1843415) (lf 7305703380186586021930) (lf 1843415) (lf 1843415)) (lf 3285391)) (node (node (lf 8043618171440365453450) (lf 7822284277342989189172) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13624729795) (lf 5903624711100845686792) (lf 13624729795) (lf 13624729795)) (lf 66528037642313) (lf 864790093561856052)) (node (node (lf 11611185315) (lf 954863182198407222) (lf 11611185315) (lf 11611185315)) (node (lf 42336231399437) (lf 7969660049559096819724) (lf 42336231399437) (lf 42336231399437)) (lf 1728691) (lf 1080969473014235200)))) (node (node (node (node (lf 1106053) (lf 963882479772155980) (lf 1106053) (lf 1106053)) (node (lf 2617548809) (lf 8634040096878999814198) (lf 2617548809) (lf 2617548809)) (node (lf 1712209) (lf 7453205258689818394636) (lf 1712209) (lf 1712209)) (lf 1007725)) (node (node (lf 6346382602072256233604) (lf 7084369465202851627036) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62126769446957) (lf 8265123235300205346880) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106603593) (lf 6494019610548032061466) (lf 48934106603593) (lf 48934106603593)) (lf 3178821)) (node (node (lf 99516339626117) (lf 8265006130714777223212) (lf 99516339626117) (lf 99516339626117)) (node (lf 1531963) (lf 9150621006130030886998) (lf 1531963) (lf 1531963)) (node (lf 1013430876934635680) (lf 7969930297422576746566) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3375485)) (node (node (lf 990879889489035404) (lf 8486421107193269551156) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 98531217785703672605851654) (lf 6125057697579801018376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7315742765) (lf 837769595577647158))) (node (node (node (lf 2483101701) (lf 1117009264881107028) (lf 2483101701) (lf 2483101701)) (node (lf 860169) (lf 8633941019886220738618) (lf 860169) (lf 860169)) (node (lf 1728595) (lf 5682272796012252938260) (lf 1728595) (lf 1728595)) (lf 3326217)) (node (node (lf 1187857) (lf 9150449837458353291292) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 1117004865827602504) (lf 3691421747) (lf 3691421747)) (node (lf 16711950553) (lf 7674737335355692335136) (lf 16711950553) (lf 16711950553)) (lf 3473749)) (node (node (lf 7896026205551422750854) (lf 9150539918246993887276) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575925) (lf 936825696562053132) (lf 4362575925) (lf 4362575925)) (lf 15235326117) (lf 85771235688476)) (node (node (lf 10805829789) (lf 8634058110177997701172) (lf 10805829789) (lf 10805829789)) (node (lf 57729259986953) (lf 7674638242969750470664) (lf 57729259986953) (lf 57729259986953)) (lf 1925351) (lf 1035927979182309430))) (node (node (node (lf 319495) (lf 1053965467436007520) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 9150593969139103825978) (lf 1417261) (lf 1417261)) (node (lf 12544308436063486623764) (lf 7674566191972782178324) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3490077)) (node (node (lf 14027202705) (lf 6715425585324827770924) (lf 14027202705) (lf 14027202705)) (node (lf 3557072917) (lf 1053965465221333064) (lf 3557072917) (lf 3557072917)) (node (lf 15101305051) (lf 7969786164642314584102) (lf 15101305051) (lf 15101305051)) (lf 3440993)) (node (node (lf 1269787) (lf 8043600170231632674868) (lf 1269787) (lf 1269787)) (node (lf 12953452704) (lf 1044931878828441648) (lf 12953452704) (lf 12953452704)) (lf 15638257831) (lf 918828891312324652)) (node (node (lf 11476967587) (lf 9150422830154240180278) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 5534689831825006821388) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1085497268139327664) (lf 105557948628999))) (node (node (node (lf 1400971) (lf 7084324429206577840156) (lf 1400971) (lf 1400971)) (node (lf 1062946280693858444) (lf 8633995066380284166208) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 7969759134248457289750) (lf 1761367) (lf 1761367)) (lf 3522869)) (node (node (lf 46731190509587) (lf 7527091331768779194412) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282380454) (lf 9150639015030982262860) (lf 12282380454) (lf 12282380454)) (node (lf 1761439) (lf 7305793455477668479024) (lf 1761439) (lf 1761439)) (lf 3482023)) (node (node (lf 18143888236557) (lf 8486367063997741006900) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 7674512142180183867400) (lf 15235375299) (lf 15235375299)) (lf 16175145191) (lf 918833289358835764)) (node (node (lf 11611185285) (lf 1035927976699035702) (lf 11611185285) (lf 11611185285)) (node (lf 12249124497688531337228) (lf 7231799293808627335180) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 958517) (lf 112159246352456)))) (node (node (node (node (lf 1597573) (lf 1080976070084001868) (lf 1597573) (lf 1597573)) (node (lf 7046832167) (lf 8634058111277509328950) (lf 7046832167) (lf 7046832167)) (node (lf 62128917192777) (lf 6494001588452941152268) (lf 62128917192777) (lf 62128917192777)) (lf 1941725)) (node (node (lf 7527046286980775231620) (lf 9150404801462079504412) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132504104607919) (lf 8486511185782886891584) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526426882121) (lf 7969786158045244817434) (lf 66526426882121) (lf 66526426882121)) (lf 3342663)) (node (node (lf 1237015) (lf 9150449846254446313516) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 9150593986731289870426) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 6913024035) (lf 3473789)) (node (node (lf 2080595991) (lf 7896161325630509187124) (lf 2080595991) (lf 2080595991)) (node (lf 126457193447558) (lf 7969732104954111623176) (lf 126457193447558) (lf 126457193447558)) (lf 1941739) (lf 100064886849590))) (node (node (node (lf 10000343173) (lf 1008923973604081750) (lf 10000343173) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 981886979388538938) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430150867) (lf 693635710636474388) (lf 14430150867) (lf 14430150867)) (lf 3244303)) (node (node (lf 5435957257) (lf 1053928081825792028) (lf 5435957257) (lf 5435957257)) (node (lf 3959840787) (lf 1053958868151468104) (lf 3959840787) (lf 3959840787)) (node (lf 1558312547387064346) (lf 7674593222366639472676) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3408215)) (node (node (lf 10805764233) (lf 8634085127377715462188) (lf 10805764233) (lf 10805764233)) (node (lf 4094074909) (lf 936831193717538838) (lf 4094074909) (lf 4094074909)) (lf 15906414757) (lf 1008892087766876188)) (node (node (lf 12953329821) (lf 8634085131775761973300) (lf 12953329821) (lf 12953329821)) (node (lf 57730333745221) (lf 891787497708175368) (lf 57730333745221) (lf 57730333745221)) (lf 1974385) (lf 1080963975456096310))) (node (node (node (lf 1368199) (lf 1117015862219309152) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651596) (lf 918839882200711232) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119311307530437) (lf 7305793440084505690132) (lf 119311307530437) (lf 119311307530437)) (lf 3227943)) (node (node (lf 1812127763) (lf 7527082324569524437036) (lf 1812127763) (lf 1812127763)) (node (lf 12148162708) (lf 1117019159478976584) (lf 12148162708) (lf 12148162708)) (node (lf 15101305045) (lf 7305793449980110340134) (lf 15101305045) (lf 15101305045)) (lf 3359079)) (node (node (lf 120407194837147) (lf 8855256909476329340980) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953452704) (lf 972891876976427088) (lf 12953452704) (lf 12953452704)) (lf 1044962122311188646) (lf 1008900883859898412)) (node (node (lf 12013854883) (lf 7896071254737473241142) (lf 12013854883) (lf 12013854883)) (node (lf 129207314768067) (lf 6124985642184786214924) (lf 129207314768067) (lf 129207314768067)) (lf 974947) (lf 918839886428602432))) (node (node (node (lf 24740957888517) (lf 6862999529118679597084) (lf 24740957888517) (lf 24740957888517)) (node (lf 4228259887) (lf 8043735284817523802176) (lf 4228259887) (lf 4228259887)) (node (lf 103367511405016791359471638) (lf 7674728322658879438870) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3391803)) (node (node (lf 10537312403) (lf 8264961094718503436332) (lf 10537312403) (lf 10537312403)) (node (lf 100617260679318) (lf 8855401042256591503444) (lf 100617260679318) (lf 100617260679318)) (node (lf 193520556769360) (lf 7969930285327948841008) (lf 193520556769360) (lf 193520556769360)) (lf 3424627)) (node (node (lf 10478020867438799962132) (lf 918833285130944564) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11953832472922519257092) (lf 7305586267904576503816) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 59930564976683) (lf 963869285632622644)) (node (node (lf 6912663591) (lf 7822338321638029361206) (lf 6912663591) (lf 6912663591)) (node (lf 121510062301325) (lf 6272586616372495335436) (lf 121510062301325) (lf 121510062301325)) (lf 7986798679) (lf 117656804573256))))))
set_option maxRecDepth 524288 in
private def p23237 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9b613686208e371c6436d84fe8a7714ec31047138d521c62041c43b06fa1152035c06b01050006209800083db04440f6423f80de08fa386c5611ad51c0e0698d568def348c690406780c2019a376c4131ba91b9e1e38d6880cb014c03245878c22161a2c1c6110b05160630885808983184c26044bd8c2612f20adc06d02b50e5e02c8396872b01641ca439980b20e62100c057040104a602a812882470154091412580aa0492093c055024d048602a812087af01c41eb46e3883a349216cc5f705b111662fa845888bb17d422e445b8bea116a22bc5f508ad0c6e30a831a8987184c26144bf8c2612fa190c61506410c7e30a831e863b185418e44558bea1152363c70d0d8d1b7638686e28d831c3436046798e1a19e2351c71b0e0519a638d86688c771c4c31d46238e26188a34ac7130d451a1e34a86868cef1a5433b466f8d2a19ba32cc6950cb11b6e36e86da8d9f1b7436746c58dba1b1235cc6dd0d711aa636e86a88caf1b7432b46e58dee1bb236fc6f70dc91a9e37b86a68da31c9437346af8e4a1b7a347c68f0d5d19ee368867a8c3b1c8c30e47198e421872381c7190c391c0638f861c8bd31c0c2f446278e0217a200ac6270029188e31180149bd30c640d0828106891c5606f80550e29363e2738d8e9b9b017c6e64dd18c2637426bdc0771af535e603b8d789bcf034421a4d5981aa356204fc073013d026e039809a8413017c10443e380f20f8a1f3c07907cd084602f8210841b017c106420b80be082a107c05f041d095603b8254849b01dc126424f80ee093a128c07704a134ee03b8d3a84a701dc129439f80c20e7a09bc05d026d02660398098812f01cc04b409d80e60272696c0751a5905ae03a816a82d301d40b4416f80ea05ba1d0c061074137961b7839c9bc716ac3104de18a5e00d262ac5a10c4119b637b866c982f148c2c747058e0a05dc0ba8bea8e0b305c0bd8c548d1b00f40628d50874701841d146898da21a3232fc65f0e0a1a226efc0411aa506960d280b49bbb04ac0794d3d86b60ac2320c0771a79028632080a09bb7009400e80668c73035c05a40838c72020a6ecc6990c61197632e81b487cb01e41f24dd7854a02d26dcc0a11b72048a34bc05f050e02d21bfc69706fd1bf6208805306ca1bf26eac0530dfb0ec41cb46458c8a028231dc63b01411bbe38d86fd0bd11a2e2ea82b08c7b1bbc3454625802a028431e86248ccb1b44332469f8d1e1a7a31cc6390141374e0eb81fa847f0c6411f4dd1887a12fa6dac05f1b6919fe38d867e8cbb192432e4dcf8af218226e1c0fb150909a603980c904d2370a6e6c2870411372e30e87090e361c62316c62d0d7136d61438db49b9335c428046c98e361b22385c70d0e15190e32180a08d671c6c359467d821a0b7a317c62f0cf91c5e38b861c9b8f1c1432f46338e0a18ca6e2c055014236e40944d3f8e4a19f237dc5e90c3a34fc37d471d8e3a18726e1c047012d18e631d87130c7118fe31f80a08d371c1434d4dc18082352a6dfc0411aa136f616f81fa9b7736e40504db79b6e0282324c7050c9136e632487050c7d36de3208d670241191e38986468e2b067c09046998e261a6231ec7150c7919860d980a11b6e196a0b6c07502d9192e32586ef0cc1198e32387130c610fa603c83e88c5318a433146e98e361ba26dbc7130c7536d60ea82088deb170c315c62b0de936ce00f803303f536c60218d4a82e301d40b84daf82660b2c17c4d73894e107c2b78d729b5b13942364dab8956182a6d4c1df03c217c20e1c4e9038518b631687109b4f107c27f4da582660bea6d1c5f90ad2181a0bfc15902fd36860868d909b3f17fc1c9847a9b230b0416f45038c3a140c6c887188d23076c01a462f8c5e1a426cec5010bea10e436b86b508ad366e258860a9b3304346cbc2c305bd365627f8d938d66364638d86d49b1f06f408781909ac710fc25684e7021e11ba339c61d1ac619ca6c6c2c31b17045416f46ff89b61882363c6ff0bd1195632a86b58e1a1ad2329c6c70e4a194a6c4c6cf0dba1a126c3c6b11b0b1c943634d8388f6360635886bd8e4a1af26bfc32706520b3c1274d7d854e0a7c05a41c589d2022c0e281929af70794146824e8387070c04581929af30a2c1274d7789ca16ac1c384049aeb136c1ee84049ae7181c27f8d718e161c3436b4d6f8bea125c21c84549adb006c018838e9ad735ac5e883af179935ae6b48bd307662f2a6b4c3c5075a2f3a6b3c6ef0c95359616182dc9ac71c3438e41db83b2076c2f8439d80c20e726b0c0e708a1357e270840a9a9f069c27c4001801200041d783951a9e108a6aec4e1081d356e2d786209ab3144421a4d578562355605981d09aa7016c06780669aa3016c0334d4f8d321c4c35541ed820207b401a43e180f20f826a6c06106ce0e7a6a5c05b01a2019a6a4c1f903e200d26a3c5af1a8b13a43104d438c260f442ca84bd1a8318743638d3f8e4a1c5a69ec28d04a134ee0ee824c8b0b184c2ca83d10b0934e6309859d1a6f097469ac61d0cda1bdc38f4d338b5e34c627086209a5f184c1e884c29a5b03c40b544458886111401a4d2b8b360a5c2e44d298c2a0aec1a1832f0635349e309843d097934962cc83f29a47348c24e849f14cd348e53184a71519348654a8aa5093629ba303c5f30c0d347e20d841f15e1) (q (ReplayFast.packedGroup 6 0x312430f807704e63b4c1048c110b7e095c0558029026e3a6467a8b8b1d9611dc05184f309de16c475e81d1091e12242e785cd02b200043dd83430fd500067568ca700e601d41e983d11daa13947578c951922328c6058ca91956015c141819d017200040354ed58fbe0d0c3d14ca780f201d46538c8d09fa3292769c0ab005204dc624848d1d9b187c03b807304ea02b403c80290056305c0fa85bd05a63b1e29085f09cdb146c2cb823d1c6b38d42c14b8b99ea2e2c7654c4f982e1d02608c61f00e601dc151827286371854199831a9717304462485f31d32185401480ab026e0cd42798c4f027204ec09e835f171616c41518ec702b20c2c3dd874b1d8a39b2763c6150f5e212c3ae82bb06352e2e27984ef1d8e0cd42f9861502b23b345c5811509ca3a9c30e8687063a0aec15c876a9717056403a8b8a9d9b056419a87bf10b60aec182831d0f1e1a0408a86b51d9a20d2768cea71d9f1c042e2c62b0b893a9e03c80770b261664643cc171039313e0558029026e3a646438c4f09e60cd42f986150c3a1a1c18e81591d8d39b611e8e6c9d2f08f464d4c87989230441858c869bd737ac433859b0ec137ae2c985970ec5321e30f807900e601dc762874b04e609d415187bf1bd6164c3dd4c5b82720d6a608c30b06261e6a600c07300ea30446004c49805202ac6248489026d313e15a82bb05720b7c3b54c49815600a409b8d0918923b1a616c07300ee0c64616817b18b5304674b8c4f02f63042624c0ab005204dc7538e4919ea3a64643830b09de02ac05181d11891321e0558029026e13bc7674c019802321a767c0ab005204dc7538e4919ea3a6403a835b027e3b2c0ac8b8b86163adc5c580ad005601d4110820919293b2e185872e98931cbc75b815900e601d47658c489d9b01cc03a843b0946115c765cc9102fa302a764c4a70f3d3b1e18587ae9d8b01e403b85971d753ac621a840a9d4f04e4310835b0b223a9c08a8eb09d4f02ac01481371a123af407a85f319ea3a6430a8ea70e5e1e9c761c3351d83056475fc43b1d6b1c6436784be9d4f3a9c2f98615066a0c243f0843b09de3ad471c4ebd8f5e0c243f14ea786121cca684c07900ea111c26a4cf59d3200a405581371d463a9c6848cf49d77305c3dd4eb99052128c4234cf599ea3ace0df835a9a1301cc03a861f032604e40ca4cf580f2358c03b80751d62043416f86211d6617b427484dd0b1e34241848eb50fbe1f8c67a87ea9a1301e403b80750f4e1ecc3d187af0f76128c67ac3d119ea342418c8ca69d6f1e9c25187b29d6b1f8425187e69d6701cc03a84e30382064a758ceb10f360c3c3b54eb186120c143b84eaf9d5a128c3f083430f4d3ab63f383430f653a9e7518ea7037e182c755c7c31d530c1c3f94ea79d4601cc03a818f021a182c3e183030f253a9631684569d4701cc03a813d0282063a750c17d02ea302274fc62b0e013a76251843b1c7338e438e4e9b9cba115274cc797015600a409b8d9b187f0c2c3ea4c01987e05f46004e9782ea05dc5f24e958516077410546638cc60482749c2871d193a46024809a9d1f04cc21f846d1a9a124218dc597047a0c6a0f1c1e303ca17c2746c1d504153a2e06981a701693a260eb824c97773a245dd822119b13a26119821b04622eb2743c3ed07d62f9a742c62b0e1d3a0e06a80c717d93a0636d871881bf13740ca40dd81ba037c5ec4db980aa36e273fc04f0069197e29585f0868f0a040e982f10402197c1a34ddb9bb6082a73ec1a901d204da6ddc48707410ace0cd8dbb024d0aae15980a9055539ee16483249cf313a404a81969cef07341ad4e7589c6399a739c439092a115a738c4df0c41195632a84569cdf07d416e4e6d8c3a1a1c18f4e6b888211b2734c36f073d399e2d686209ccb16942eb4e638e0218ac2e44e6186d20e3a307c57b0c1d397e2f685469cbb1ae438c4e5b89b211042374e5985860caa72bc44108e539560fa82e09ca70b0c1704e5183ea0b8a727c38708e5393621f84709c971c0437285869c9310fc2374e4785820b82722c3870a8d390e09982f89c83091c1954e3f838e0d6a71ec6d509fd38ee29380349c731ad422b4e3783ea3592702c5271c0938d636887169c67135c3104dd7853a375a718c5b5016938be2d286209c5b15ec3044e2b85460d726e5cdcb0c0d38a635386cc9c4f0b0c1924e258e161baa711c5a30c41388621d84c29c3f01cc06380b49c3b006c0fd41c389d2070c05a80730325386e26d84d48c4f154436f86269c33012404c4e1786320d2270ac3e507d20da46ae4e1384fe0d4432186890689384627181969bb300e41d583971bb2019201ec03d0131383e2d7840c899f133c6964e0d85d60482705c0ef058605a2704c0cf1c0f010c6a84e058a4a00d2701c1370912055260bc59f182d37862988de09c03139c310437389d2026a1b8c37306e217c26ffc36d071d37f616082dc9bf713a46f1468b81ae1a2a0c5c18b0c4137e62d0858e9bef00646a84df58a4615026f9c689068d37c614485cd0559069602e81a49bdf13943104ded8b5209d26f5c26b182d37562d38d449ad7038409b4d69809e0e3a18dc7250635355e1b3839c9a4b14d42f84d2189ca11ba392cd3f0e2d1c8e1b3838e8e43138c31046c58d8a17a21fec0cb07fa026a38fc5a304e50db61b6836b0be1) (ReplayFast.packedGroup 6 0x20461b8c27047a215a07bc57b0ec501a626d860b0926084400a861500d21ca43ac8757066a17d421c87610e321ae422a837d0ea901a626d861f0c16124c108860305761854000807900e601dc1998c4900d203dc2f585ef0b1e00ec39d8831010208f45998724807717d472e803a80d3136c62483330c3e084430a807900ee20542fa84390e321bec35c85191ce6163c03440f780f2136c62483330c16084430a807300ee03dc39d808104762ccc15ec23d189908ee24987190db613fc20c87fc81ef136c624860b092600a401585f508721bec38c85190d7217c4739845505a603d426d8c490e321b6c380866d05c607a41ea84ff035e0fc41af829104c501a630a83330bea136c62487190db61ce440e823d18022d0201dc439092a39cc22a80f505be00ec07d873906fa1cda01dc77706fa1dd200ac07d06961f0c3a582bd0f660c7c3d782110f4e13cc3d586151d8a0ccc2fa87190d721c9c03c807300d201d424a843907aa06bc22a8457007603d40c7872f01f603dc0be81750172301c18a823b06c619ec00a43d59d0214021e9ce5d1ce50c7e6cd84bb057f02ac27c42bd80fa1f0c0e1c4b70c1501f60008bf30b9e070c185872f0f6601f415e84ed0f5d0af63d38ec5066617cc30a8ec08307361425f407f89c21efa03ec2110f5e05647628727066617cc30a807900e601a403b80750c3a19643378687190a1dac0c18c370f7608f45ff8321193231ac18f825d00fa01fc15f82bd07a60f5413f81a30c49060e0ac833303d20b7417182b501ea2d0412d8182990b3b14199807900ee0ae45a0823d1d7531de03c807718db305c42b4c6985760ccc2cb87e897eb0bac18d41c38f361ecc61c81c28bd31ae42f445cf97e62fd42e74c4f80f201dc2cb8c4e989b305c418468589d2102a2e7c30b0b9d070e05680ab004201cc03a81bf0326063c0e184dd01ea043418286849893167435d45cf89f60ccc2f9861500e601d4762872f18723adc3d387190d7206fc0c9818f09ba03d42e74c3980e601d42738c0b837e064a5facbf3066617cc30a807700ea2fd41858ec50f4e1c5c1088d850f5e05646e887ab1d9212b46058c9b047a1eea605c07300ea12b460580810f46139462a4c3780f201dc60b4bf5986e2fca392c3330c2a165c3928bf4986f128c61b830b015a00ac104807900ee305c19985f30c2a3b143dd861d047a19bc61c85750f3d30e6668821b042a097261bc07900ee305c19985f30c2a15841858ec50f761c5c351823d0da21c2430385df0b052fd615d8333047a0c6c19082eb17ea31dc0bb817b18da051461c4c098bda0b72600c1750a012fce185874a8f7f169c3df476180f201dc2ca8c170ec101ae05c8c01063201aa5c4c07300ee0a8c604479b80e601d43cd44a989be12a4724406b80e601d40358c008fd308f45a047bf80f201cc212840a817301dc05c87bf02ee05ec62647bf817201cc03b8be102ea303a3cdc4e3038e064a35dc07900ee165c6434685866618542f987850eee1dec3c0859d1d3919e61e884bc8cef10ec22b45cf88ae10ec3d7421180f201d426c82108913185472e42f38cee1aea108c44109a901ae24482f1186e31a40be8bf280033a64000821100d633d401480ab026e366c3a387c3066a0aec2e7831d0d021a1433c86cf18b601d43e18029015604dc08f8c01027e2e2411082f30bc213cc25f88508b9f00a405585cf026d08460008029015604dc1088d9b1d51173e0ac84f310a1084601480ab026e366c3e1406b80023a6401480ab026e01ac6cd8210891301cc03a8c83187605f45fe42118f860d0c3f9406b805202ac09b84891d3202ac014813700021e6c0358cf50f7e056419a807900ee182c3e182bb09de173c108886f0fd21d9c2cd8b41187b08f4616cc1710d51ede380862b0b8110ce437885f014601cc03a882308661eda5a0c61500ee01d41908b410e491fa6437885f014601e403a8e2310d618842d7882308660f4420e8ca484231f0c15d80ad00e601dc01585b30b620844432886b0a361fa43418767181316a413946838b2e08f419085830dca1a0a3f4c07700ea0a8c3f445cf815600a409b80010c163a643e1848d0f3601ac67a87bf02b202b403b802b00ea0d6460485cf0b66084443287e98fd207fc64945cf815600a409b848d1812173a608c0ad01460ab2604cc111d992e2e37a87008fd302b40518767055a08f42d8886a8f7f366c3a3479b805202ac279813680d7366c428400199ea3a6430a8029015604dc2f98c4917163b2c19a800100d61e6c18c81590f7e13cc2778ebd109a122462d83590b3630b414887011d7219b4272825f010220623dfc4f30eb91e6e0558029026e3b2c2f980ad014601cc03b807509de12242e782af03a21e6c2728eaf193e326c6058c9104b20d443a8479b9d5a0cd430a80a300e601d42198ed50f360d0c3f787510f6f10740408c088f371efc3a5879b052e107476845cf815a028c156835880d7000474c8cf51d9601ac1ac80ab005204dc03b807509e616cc2d885cd06161d2c3db87bb0f5e15ac11e8159193902e6039807700ea2ffc642817d187901ae0008e99015600a409b8cf517163b2c19a85f30c2a028c27984ef0b6616c475e81d11d5a056403583430fd61fa4736875080d701dc03a874b0f361eec0d8823d19090006056802b00e6))) (q (ReplayFast.packedGroup 6 0x18402f8027002e0ec41de8cdf09f20e3c29c86fe8f431fec07d87348c97182c057805d00b61e843fd84b1029606fc39a80fb0ee624e416f82e31c16192c05780a500be016c00b8b8709f205ec5b48099012e136c136464b8c9609923d0c60b0962099402f805d00b6205c3d0864b16f51e865b98b4904ca02bc40b84f900be016c01380170f420bbc5d286ff071d1e863d884190dfe1e825a4c26500be016c29c8b7316922e925b9c26500c2017c02d83a5174e2d2640b864a96830ec41de8c5e967f2dd41d28b72901310e422a464b8af215ec404864b083e1ef40ff886086c30d846ec48098af22022109c213042e2ee2599c06100ba10fc248464b8f6207fc429426584ca182a094c2010c9604a258cc0a5085e1bfc05284350b4e10ba58ac4dd02ca0642587c4dd0c412ba66ca845490131e740ff8808949f16b40fa8e5f05b924e602f805d05820bea132c4b104c92326030805f0ba314842af42658c1202bc27c80a504ca10d421785d10dfd219602f8865046208b465d486580be016c5d18227172d215e1108bb48d8b17fc3628d9e907710e4418cd9f09fe1af436943478fb20c343b942658c12017c02e82fd10621e743d4883b01620294030805d00b6086c10a822117962e045e08bb7173a0e4c0d18df10b9a09941588bb106960d1a41dc79d00c2017c67383930af21ed2418c05f10620bac1778cdc9063017c02e8c7105d231ea40bc05f00ba0bf240ac2550fd30b2419343f987f20da41f04661833a0d3c33045e39b5208222efc3770be1071627781c4839f16241bb83e2838b17ec0e284ed161d07162fd85df0bc2178c2fe85f9039e2a4c58a8843108228642f984f10b7616dc05a81c5149e0b2458c84bb1086210419283270472055c3f48ae91a5e1614366c6e50d991fa605a84270d06093c04685af0fd11a0e10282f6838b2c641978d4315d220542d78939038a1a0a40ac427163212ec0e286831272200604687e99c2a357a0e2c15702b2071446441cf962a13c42dd8843108202d40e7835a8ca7017c105802b0169060625f865303011efe2fc86068f6716741f947ab887e17c23abc3410ead1d8e1ee840c8eb7150c2a0804f1cc11d5e2ce808107ef1c0435383f68e970b1c08482e08e731c4c37147278a36160235dc4b31cb519ee024809e80fb00540568b8900f919be2b388648a330054219c07300ee16b40fa8274857b12d43054015802a1e5c15e8c3e863f1a8c2f28456857f18442d887d0857b18242bd857901ef02b403ec07900ee305c2de403b8d7a11f200ac03b038600ec3cd801500fa1d9c3a382bd01ee1d9c03f886f0b360ccc3cd87470576056461b87e910d50af603c80771046020461e807300ee01d45ff815901ef13b4428403b802a0aec03e800100f201dc01d876701ee084442882bd10460afc435823d07a231cc5a68bf4857f01f401d80f7057a0844428876700e601d415f874709ce043c0ca42bf82b216c421942bd89ca378a07bc07d00761d9c19980150576185400088390bea03dc18f82bf10de166c28c886b10de217c051843500ee0af420f88128c4b180428d86fa8a3301e403b85a10b1e146429486fb0c02219215fc07d007603dc42f8767002a01e403980770b4e0afc20584db09d221443a3815918d230b215fc5a710720c7c3b3807900ee204c25085cb182e21ac15f80190056115422b837b01ea15042a485ed1b790afe35b86e5047a165c15f8582863f01e403a84370876386c42840f780fa00ec00a800101ed0afe28d85b310c90af615d823d06360bac63a40f7904620e442f80ad014600b400c802b10260e3c21782090e7100ee00a8001014601cc016801901ee0afc61c803b0c1613cc3048493063e10bc1c7866f105a201c423881b08760df422a86250d62361425e83ed057a0bbc671466f8002005407b82bf187200b400c8609063e0e3c051842f0cde0ccc3ac87550e721d5a337c03b0002005407b82bf187200b400c860b0c120c7c1c780a3085e124c27986150e4e19ec39c87570d7619bc40c467b8eaa200c33d866f887619ba39cc41906fa338c1778c7e8e4f1d643fe88150cf6106427f86d50d462cfc1778b48807700ec15f8c390c2a1d6c41f8827066619ec37785f500e601d433783d5087606bc41d872589ba064a377c4930c1519ee2c88d45189119be2fa807300ea0f5438c81af0d72063c07a8456857f19bc1088dab057d19be30a866f0e521cfc199860b0c12124c39d85f50e52313c38d8737083e15ec3a1466f807600543378d9b057d19be07b800100e600b400c84f30eb6209c3048801062a205c040837d071e189218ac4db062918965fb82ef1841173e20d85c0857b0af45fc83eb17ed0af61f683ef18fd00ee01d847701560af427c431f89d20c5215ec07300ea1374605403b88ee02ac01d84f88477028c2e5843481ef02b4034c02b041100ee00a861500f201d410886090c16124c03484d5086e17bc18a803b0ebe1ca43ac875701ee0cd42fa8761083a1c6a01dc6090c160c54051807900e601dc217803b0e7620b440a87fd0102106415e8c2a80770c5462483330c2a00ec11d4315814601e403985ab0af63ac211dc5f50926180c15d861500f201dc403857910aa367c35f86ef0a3631b2034c21100e600b400c807709b60e3c03488070ebe1cfc416881b06fa) (q (ReplayFast.packedGroup 6 0x15e4306493b927616745754f0788be1832782ceb9060a0c3c4f14f03840a3c061ce855e9dff02cc6bf4efd83b607ea770c6131dc13bee1648bf495eb15842a24945965a166c4a3492f925e2bd42ce8944925f16642cd892e9df317e46e54ef78d82367a564c49d094e2b2277ac33d122d2fd65fa83249de70cdc19e891e8a5b14b42f84eb99d722a92778c4e71c5d3bbe20c84fe9ddb0b243d54dcb8be6372a1d9c3c5077e0ecc6854eeb8b4a14842bb85409dd313647174ee789b21104027804b08e50a7e14f8358865b0b241964ee588763b2621c8b109103158430448719d9221c419c88809dc70cdc19f833d10ed280e1828a029dc310ec74d4edf860a23fa47ec30511f90b5616a86fa9dbb0c3454e4e3b8a92150c1c58e3a9db70c145084ed9894e260276bc4d30be13a6e2fa8e9a9dab0a341924bf597ea30b2769c30912d93b46023809e93ff0c144ff48f9860a23e22efc3750bbd3b3618288f69d97165c2ca88de87eb02041fa4ec986820cec46d4ec581020982760c38f0a8d3aee02380989d730c045124eb78a4215dc2a14dd98b2a376272ece5d08b93abe07d8e38994b0b2432f4961860e25823f2cca50fc939860548e609b13040c6ee4d71861a2aba67ac501193335c43034c9599323252639cc7319ea1fc41828798864336241904ead850a095271ec6c91c793aa619b833114713a761868ab09d33107c2b985c09d1f112401a4e81861225da706c9a912de0c244a94c4d9c1a25d22c3cc4d0bb2176c2c38e6d8d9a130a626c717193e361462641e583ca075c2a14e6184aa00cc1f44e4f911a0cec4bb4e4b8ac61efa711c56f0c0d06a617c80e9835203a40b54e21861e2a0a70bc0d50869383618489589c17107c5ca4e038dd2378e37885c09bb3146c64f4dbd883e262a6cec33f066e22d26c0c30d060627a20dcc1b906b52ae624e84a715711a7622585f0818b031434e4d79887635e47104d7b861625626bccd8708a91b4e6c286d29a77128c22e4c05980a054a67ac30f06021f0266ec3930a9d1bae36386eb0b0d11f608f847c99a3128424a8ac89967224419d897a99570e2c654c1f70a8d329e2f985f513513296187885c99472c9c1878aa0856701541594c9f8c22392a64ec1b11729259e448833512cd326e25084a315c1326619f8337116521fe43f8963066a220264ac88f067625e2649c2a306b132460ee828b04a9322e0d88ab0990f12842518495159932164bd895f0612273263dc331067e0cdc4504c758c2a18444b24c738ede1e44184876890ff0cec197887e98e31284251898e98db253c184898e98d706b47014c69895a3a3a5b2c2811c2d05fe19a817e876f0edc5b2476389b61d8a62fc1a31c1908fe140823e86c710441b14b9383562e4a3a9c4e90ea51c9e2c9872680cf033c0334bf38aa62fca3b0c59d0ec10afe30a82be899f06ac2674c598b1635ea627c28b1a7531362f384c2987f0a3405a4c3d883a13fa352c6070e161a9261ccd3504bd30b616482f698570a1c1074c2783aa0832610c5230b3e150a60ac5ef05f5302e1618326980b35ac0aa4c01819602725fcc28d0b1a16f25a4c04b02391c3626f846e8dcf15c42b38ade818b0314386469d818a2f4c3738bd4818b2d2434e403d818a00f21ebc52d00690d8e1b183eb07ad2fde2aa839e97eb07746bc437780f2017417a8da90be20ddc01a4bf38bd636a441ec287041520ae41e882b093a209241ec4a3093220f21b9c0a5002e0dcc04b4bcf89ca11ca5d8c43b08a92e567408504972713440b54b91833603046dc4b8588a217c2464c4db0815009e013801709be23225c1c54116f717ac2394b7597222e541d28b9296e70e945c04b6f8046005c259811c96db08f4694462d8c5a181a5b3c3b3077e2f0a5b2cb651a1a0f2c6874b6587820f0c68d43b787560edc1da8d1496930ed41d883b71a392326270838e90c32f3c1d38bc890b30e9c5da48538b521882420ccb3076232d234ec69d078e0f2468d469d9a2e0f2c68c41238d3a1a6c6b3863f0016048a419c5210a8520362f58490900b15f429085468fef02c405285d30b5a0ab23e3c4e51c911e863d08c8b02f630523d0c17d02ea30123c6c43f09ca393a3c1c57711911dce178828305651d4e2d78095081d116605780231a8a05aa1a3c34716de2d8c0bb8b6c868f0d1c5b3817b17090d1e0be817516c909961a3845904ca1d4c3f2841f1c5a1fb23a9c753068e1824132830d0ee61ec420f857b0f791dce1a3826512721e0c20f8e2d0f191d4e1a3860908b2099418387e5083e15ec3f6434788b20d1c3ce83070fb10d1e49c8459068d1cd6030805d00b62e0c1d78b7e88b3182c25a84590c11192e2d2854088b31164132860b0af62034402841d0fee16ac25880af0dfe13e222cc57b0af2192c07a860b04ca12c439a84591056107c41944598c16124c1328753083e116239ac265077a2dca22cc83d10a610e46cf8d8108b1192e325860b0926099439a85790af612c43b9841f0ea620ca3b9c06100be016c41e8853072631641108b748ea7216443088410872367c6c08e728e6b192c305849300ba016c40287fb0962052c3ff81af1b39192e305849300ba016c32584b1029606bc0df8221169220143fd87350f4217d43b98d9705c61f1c30a83350af607d440687530b360f525a4c265015e) (ReplayFast.packedGroup 6 0x23e40414af1860e284a041cd990106366c77f4aed88923522575c1d71ac92b9618588f295731be427f4ab5852e0ce47674a739c7a12f2503c2950b85280e22485f093ff0a5c5c549f9822e07e4170494786fa10642508d9517611be636d86f8927f107420c8a6c927b107420c8ac0926b0a64731492d86fa3a6a393c3d10e4d24ae14b85c292530dec74d48fd94e60c1c5024083810623e60b28d7e863f13fc36a86b3063d1a9e2fd862d1add188e1be8d6e8c37111c780437f8c460dfa15bc5210a8905862d28eb6810737ec041853902c226e477d82b70c3626744c789a91376272c21d89288c37020c6fd81611df60adc4dc861b0d4e255c1848eb312e51a9e29c88f90d4e253c1848eb312d51a9e21d837d0d4e3b841e88eb3156923e64a88eb31da5186e04181611df63acc70642b792b20c2c4e140839df637ec0b088f901060adc30d833d11fa24f44a38933124e240621d83d109421a9e1be84190d4d23f619e88fd09460cf430d8ecd060a10ec47a890112530df420c83d10d4f11541f986258d4e1ada15bc16111f2020c2fb89291e162c8c35186d5056e2b5457684a11ddd0ade78585f708760adc3128d431935189621d85f71dc20df46a18ae0856f10ec78585f70d461b5457b8ab7141a128415b8ee10c4a0dec5798eeb15f2347c27f49298bee128c494892d12562bac36a830509463bbc4f9492d92522ae421d84a30bee3b84182837d1a8627e2494ca031572184c25185f70e321a8c1828ee10db61c244f6837b1b46281c7758da71415020e49a85f701062bc45088b1f1a862c9a041c93f125a020a47cc16111f20584765892914260c047598a88925324a458189ff15fa17dc38c86db060a3bbc4f74ab9860a2ae42ce859512012ae6504859711ed24d619e8edf1281020e55c85f70e321ae41828a0513ea020c50e48f9867a23e449b4929925216742ca893492532b942cb89289d973b6c58345399d9614e44754eb1887612fa6bcc191032a031c04d4b1d87a235e2577c01d00660e3a575c6b30d46184c2f2861115d6115249fc6130c222c7249dc5e11d3524ae49d85950b2e24aa496c93f0b2a165c496493f95de167449f4aeb95d60df45684c878706151a638cef312fa0ce44774bf586160c4c4a64b038c2618445814afd894e0c144f74ac9852a398a563ca25094227f255cc30509461f924c9c99315012a5e2b5898894232c7c21d8b06937326e44c789c3094226a24dcc9b918e23b624dcc987094a26824c9c4a714c11f9650884a513e91aa61818f1688d301cc03c80a31d610d762348c8715720d72234c7e50d5211a2472c1911cfa053a3f2cafd160e127c55e46a98932129456346a580ba016c0a8446995b6125c589435d9602126c561416189ce05843f28f1282c32fd46b18f13070e139c2348e2f02c20dec49786a51e3a3c1c273810f152e0d740ab89931372363c35489cb13763c6c4d946a989ce043c1ae89b9125e3bec77a8ac911c91a964da89ab132a26fc4e189c1130e1aa41e885fb093e106c35283f288d3139c2344ac98e7215bc5644d8f883a107c4bf4a9789ce043c6c78e910329264e4c98991087a2a5a78ecf1d094e126c4d94f1d931e350624e8982952f26644ce8f1f152e3b2c2f98d409dff13e40558efe937326c44cd89b9139226341e884191261239678386071b961c2455a86c91e3a239469383d11e3f237c19c896c91cb239419c89729e3b238c19c89709e1f146c2c14f078c2618444db4ef58bfa17ec4aa4ca38ade15944e34bf58586046416f4ac992fe260c78f898492c325844be4ab591d60ce44bc4a979332264c6e88d2f13211ece2b8857513191ce64e4856f13151aa64c3856f138114e62ce899882c3139c789816108d311040b28f0f09a90586789838d070a0e1c27386a90c4214e43068f0708d212ac7868d4f02c11c4e03a807706511aa638984e71c5e3c4c1c3892f06f617dc0878d6306ba2a6c37b86a90f663bcc54e8aaf15621ce453d47b386ba38bc77d8f2086bb06fc0cb835d01923a42354c92f0bee3bd454d8aa1152e29cc551891714ce1c641e8841b0d521eca389cf1309ce1c4c3f2c6210a721822389c4e7066e3c4c1c385f7021e358c3898efb0fca124c23784371e3a2ad4564849d094e350c56247e589ce3c4c1c3810f1ac61f940d787131c5e0cdc49785f7061e2c8c1ea47e58322057427c471389ce043c7938e2f06963c4c1c3892f071a0e141bd87e519460b443088bf50e260c2479247138e262c7a39cc3d10e710586793819703223a440b080a500690b4616782d100693c9e03a807303293c961878a2483cf149c0f34f238bfa17ec4ef4d7f865201dc6bf4f21860a3c8278ec3011e393c864f089db13be27a44f38f1f883a3c6a591c6130c222c8a78eca21141a350c5164a9b8c26184454d4f1b87a224c278cc6130c22287a78bc30d13d53c561f4840c9e27139c78b84e71e2a3c4a77fc1ab1dfd3c5621f8f149e2f11047894d7f9afe0a341944f158bde0c9c0d584f89e27043c2394c59864a31642f84ef5866e3bd2788c5ef05f13c3e1c3836907c53c3616785270be11c4e2fb8b2915e2250456d83d1067a106c38987b2926338f4693492f925e16542cb859312612ad624e84a71ac62ad24a2c9450b2e164c4a44f0b9e1616542cb89329e17251c2ce8af69e13)))) (q (q (ReplayFast.packedGroup 6 0x314e6298215044e3362629cccb0436330a2c3c6110b0d304e2fa86a29807300c0bd81751825300e601817d1911310e6218be8987730ec5ef4c51873a312e00f8d50988331040bb8c509887314c0bb8c42987730ec0bb8c4a9f57010477e406980d202d27d4c03700c93e9e1da8cd69f4b078c1264fa383ba3e862ab820a93e317f42fd89f09f3f03b409b431d85760c727cec1ab02d13e6e019803105a60db232ec19b0cba048266dc2ef19b53e660208f9783f616b42a04f95860e0c0c4ba4f918a4215e42a1428b83ba0a2c1044f1986de0e8a771c28f041d25b64b689db061e25424b6c309060a25b2765c13302a5108e20884229243158430489330aea2482752c2c11c85316e1608d9118b60be2487cecb121d383e0f48dfc9c07112c2484cab9c061602639c04f1ea11b8e24a86e30c4a2022124cd9308a90906124824101051df66d4820c8ef315646a646fb83aa0822316c0d10a1a10ba229c45304ca18b440b8e0e8c5b0c44229c4530ef20af440b876906161e42229c453102e017402d8023002e18b43048c73097232aa316c77d102e1da4301856104ca1ec43be849508a61e4431686fa8d431acc35046fb8efa1ec402e805b09721de437d81509cd705646e84e4590a6020a709c59f0c41336e1758cda9c1f0c0c3e04dc989b218826dbc4a71b92368a684c0fb08b932ae0a98151037e04725b2c43910bb3a9430347b18f62099442e47b18616205c3d84afb8b5a2dec2a3482b88ee20ac41b849510b928ae2ae8f2a834306845b24a1f812a383a438cee310e1285e2d78caa93cf16ac72247638b421d8a4eac5ad1a111dce26c8e6a80af015c3b9495d80aa36da204c19d1c25048e02a8122880f102430f840680730ef401c806491370104348451185420a6c05a450b83ea09da0c0c18106b6070c7c78a2c897f01341c741818f761ee40c08f8d13cd06067c88a2b1f2a28b42f984ef142e13b450f843d0a22142c0d7830f12ba070444d833b0302055c0ac8c0b13a9060650f8f19097e0604367807b0e3216442cc8afb14113e56287860a9f270a3476a832901de05aa7c8c7bb0f7213c40e58e308e1b12cc3864f8f8626279a76fc5631dbd3e361ad83591d170a247454f8b836214027c4cf89165a166457b4f898b26165457c4f8784ee09d414d82549f0b0a241564f8380e601e42064f8180ea01e426a4f49876e2f1c7a48bd4826b04d41cf84909eff3cb434e4f7d8972053a7bdc12b05f53c1629283850a8131367828c4c9ef315242a18525071d3dde2f682f882c713740b14f758876116a78dc51b15551f963f28f1a9ee711147a24d098a4e07bc2a141639a12058c01a4dd987a237627a6c5271e993dc6052842e9edf11241bc49b593422ec44da429d84ea09dc14e8254820b07e40824f6d86260c444b54f6b861a26727b4c31112d93d9e76e89ba9ecb07ec0ea8da492e70c444b9465f8582197a12ec23d04b93d8e2b58a6891b30cbc46c4ac5958a12642528a629ec316943904f5f870a110c2394f5d860e24127adc07500ee0caa7acc59714593d362d28f4c9ea301e47a84f57814602b41544f55888e17c26e9c5230a86374c027854084a7075c1294f53847a34da70ec02f1c393d461b480349e9f0f9c29283690a8d3d3600e80331d813d1e2f782de9a7317d469c47e58fca129c7a34cfb99f62bb634e8aec9e970c344e34ca78bee329a67dc2c10be133e611e8260976f2edc67c83ab19f53d261d48bcc82c71374227816307c61352764c6cd1d922c127a3c9ef13ea128c4fe41059a923ccc0824f459e5a17c2368c6d10b053d0e1b38f329e8331ac0a54f3f93663cf61868a949e770c4c18889709e730c44189896e9e6f25a411e89ca820b041416f4c099812150a79ac5430bda149429382e1020a00d26e9c5230b1e374c2a14f33858a0b1c01a4f2d85963cb21fec04907f93cc60d68152890b12142f84f2f82560532796c2cd00693cae147820a9e2710642824eff8e960b84162803492033c4c77f41b78b2a24020afc15f036e0642794c44b059a17c2083c4e7088a00d4083846e9e4b26e41878992832b065c0ca81b702e13c5e78b8a889e4304cc17e4f1f821a0b8a78ec5ef05ed3c6e5638a129327264c5378a8909422a924c9c993094a128c5334f17861a26a25ddcbbb046e08cc1118ba281cb039407385f0863f17d418f4e0f89d2383a789c30d06222a9277fc9c3062625d24b0c41912c13bce5a88e629dbf16646e54edb97ea1aa20b2c16506513b6655c85c692c30df42508d108d531aa44b04e1592fa0a644e64c7f848e39ea5fac31117e931f64d8849f13192bee70a840a958b298424f8a7c95772aec252849915892aee57d849f15752df663f8b7d076231f2769c721010535c66b889ca9d9b0d9c1d14ecb861223da545c43b08722a2a0aec15d064d1b3621d843d1601109e21380b48a571b3469744c18b021b3426043d78be214ac1eb4eb98a5a00d275bc165064d38f64d5849f130d38a61c08472807700ec3834e0d879e12f26d3c5a7081d3656224865e8df703d473942ed9d72270a173c6a30d260d5417382ed0df519c635e87068307060c33843f39c520fca5cac41d172935fe28d85518c0207fc2a84c9b8bbe0fa2593c6cd0b012c8e1468e2696070c044f94afd86e20e8a2f1c28f0bc523e62e286d88107) (q (ReplayFast.packedGroup 6 0x6241e9857110690f4e2f98439093238e20c4ce59180e1cc4199872882c701a42b88842817302e43b684db09da32e205cc40b109100860398029003201d405c802102c6047439280b902c603d403487810afe07a42b781890cea1ae43b686551dd60f4a32ac82901ea00b41bd8d3b108e01fc25f456f80d20cdc19e87e30eba2e242b7457f82c601d40108073003200a405c811d1f6e01a42b0883307a5058e10880b901ea1e04087873d02c6312440c833f00d217cc61b884b0c2216542bf81e90ce60cfc0c4c30503121eba2bfc21100d205841e9418980ee0b6415c8e7b0f99058e108876c804302e403480290032058c010811d042215ba010c163017201a40e08189037e15fc5938cb900d230dc2b8802082c702e40b181891c5d15fe382878082c702e407a80690052006408e821118921e043bb873d067e20640d780690eba146404081850cb20c143d785f300ee39ec15f861c817302e442481630e861e3c06f865509e615fa32ac655067e314a32ac72b06821d222bfc069035e0844403874302c61e3c06f882f0afe14642f988548aff1e14416883f10361cfc3af843901f619542bf478f8156028c5c48c8c8e87058c26b8e2e82c7201c0348c3717f61e3c01081cd061e1fba010c81f10ce16543088211106a06bc2f9885b094600844218439061e1fbc0df8743067e3aba010c81f10ce16543088021005a006401581630e860cfc1ea4c8d81be074242acc37035e1c4c1ea87d18c2a18443e840df80e601d406f482f905e1264251883e905f209c24e882c900f102c2b4c07900e635642d588c8881701d403c84db1c36111c21b821100d2181403f85a706ba16cc41785690ffa102c403482f905e102c42a484980d215d4401477797121c123b6c56f00d115fe19e808101f6061205cc069017215fc2b74705861e1f8a2bfc0b900d216cc1e9c8490ad2200a05cc07300ea063c03485f304220f4c61b85a5191a1cac3bd878b01721c14279857f09321dfa2bfc57f0c2208443bd807900e613b427987850efe10e43b687710676327474d841707d623243bb476d97121d2411e87130ed932361888068909b07ec0b043d3842201cc03a818f00d217cc61b8bfb0f1e219c3a18835067e184405c870501f615fc27684f310b60f4c421456f909a15bc4014c498b563122622c0690aea1cda3f5cd9108c51f1672c87c5186e10cc3f5823d0ea12ffe11e8bfe98531f2c11e881c97ff01e4039807700ea02046148bff07a205643e84c079cb20d0419a84330e991c1603c807300ea1c146228c8d02fa301a622c07900e601d43828c4498a70cf43944c4989ca0e1c7c14bfb8ae201a2593c0690ae21e3a3b0c07300ee37b228ccc490ec22482231ce590a3101a6231806895d30f442ca8b270979118e4408462881701e4039840b1f06105c1bd8ae888c716cc23146d189be38ba034c069005a0e7a337c07900ee01d46578319191919ae039807700ea2fec18c8c0e8ccf097411e86d10ccd116e2c98c3710d50cae69f8d2880d308dc056802b0ac230dc034845b0cde082c3358fd51c5a21ac3ea8eab18a60cac21982c10cfa1d9c3a3823d05f604ec09f80b886570064015879303f62e241954eab88b619bc2b0802b015a082c5dd466b88b619aa65cc5ab08d130363e6823d109519be2b0860908b619ac33787f3014602b415484331fad2ebe0bd8c0c8cdf116c61b886b005602b4105806900ea1fa45c487d50ece08f462d8767003201dc01581fb0f2607ac1118cb88cd71584304866e88b7158422d860908c721bc2b9881288b701a42b08baf052230dc00c802b00ea1694775816106f607a475581fb0c121fa4160886b0ece1f5416f859704ba03d433586211d8e1ad4231843708b620e2755c433171222043544baf9bee01cc03b8eab0b4a05841398c37003201dc01581fb1c5a396443587d50ece08f41198bae9d5737dc61b80771faa3f64440886b10de1f543b38295047a2eba354c79306570c343f940698ac20cac05680ab0042028c03485d086573aac2b086a9015a028c00c8077005601d415682a90b4a01f472c832b188707ec2f685428d531aa4389807c8d5310cc44086a88cdf19bc43747a18f42310a7ecc07300ee3f62755c5610c123aac03980770e2600547ecc5ad04e53f5e18687929bef028c6fb4fd585923d6a7e9c7131cd9396603b80751cb138ee2d58e3a9fa300cc01882d29f9f16ac2a04b7b89ca0e1c5bd89e69f9b00c42268f9d1c3532a62d6838d19513f2e13a8fc9819202627e3c52703de279a5c5c5f30ac62e2a79ec68d029539b65c480149af70c4479e4c59862235ea45ecabd01f622f22c2c08d04ed10ae21585848bcf1a340a645858396145a260c4c107a216142f38e6c898316541e884c0899f0c8c2678c589f8b022413b4fc38836398a7e0c4871bc93efe072803484bb0ccc12e44818902182a04fc045013d3ef616282dc9f7716b40fa88329f7316b42a14f7f89ca0e1c2364e919efe00d2201c3cd0d422ec20c5c18b080616b47484fb78c3e064a6c4c4410592059c6c44fb5887e3ece09984909f63135c271816a9f5f187c1394d83901210e46c14679887a19e27d6c13302a10ca62d1824706520c942f680ef1726163a66cc5ab0a91332e273847297fb05f40ba8bfc99130a3412a4c5398a608cc11782231975) (ReplayFast.packedGroup 6 0x155c102851997e21464398c23317c51c9605380b31bb50ffe0598b630e4a3a341ff47258d1e1bf62ab8bf08d2b01b44ae468f846e2d8a337c1af023e052a32ac22917c514660678287041635440208043056d132e74983ff845a2f72076c05f05ea17c41b680ed088a11421a5ce9517c10afe06782871aa200747d0413f85d62f5a094c12917e203341178dbf17b904a6066812917d22f943378be3051217346f8814905622fbc1a582bf17be0a0c174813f17ae068c1ff8df30c990afe2ab85ad057d04a6066812917be312c2654129819a1462006c1a300aa0bc4006863f1b8a371c0088200801b002c00681288c7b034428ccdbf0a3118de10a8bde899715641cf439580b6033c05a4363862e05ce0b9816880c7018c069814b039e04cc06b8bed016e0d146ab8be90dfa0ec411b869f17e218dc7d48394868b035c5f680b7014e2f9c7438039077a18c431b86950d1e0d8c21084bb09f613e2140c19d04fe18ea050cbe5051e0bd40e7812b025e01741728079016a02dc32a8bef02822f6c0508be103ba16342658c9b102a156c76b40a1869e067403782810142198431e81731bd20d145ec831702d1132e14781dd0b1a2fe464d84cb10291c1603782810c7d1956031849302aa034c266c23117c5073e097805d0e0a2d8c0e78655099a2fa420a872517d62f7c03c828f0169133609983a10e0a13345b141cf8e0a2d8c09981cf17da104c2088be917d63c64266c55d0e51073e3828b63026604bc02e872b17d210545f5850d044201e427c8bdf099a0bd414785f1016a073c2c4855b085216f2395c39d06e20bd4394c22117bd1c160a1813f0e521c145f6472982661ca232ac1330caa05540688bed0e53104c2088be91bca2faa32ace8301a6104c2088be317d22fac32a8f188e0b1c1406881548e0b1c140aa4725882a2fac03c80b5051208745f14705826604bc02e8c5117d210545f58079016a1ab6147828917be086c5f1469b86da39fa02cc059074a2f9c7048be3044e0e5629e8bdc80b3030c02c841100e20e545f1827d0e0a1a6c31f4395872a1a6e0ce8be4872b38245f380cf018606bc1b28059082201c439283970d361ab431f839504f216fc69e4725819e152c6df8d5117ba007410a883d17bd1c1620883650d360e5c349c54b044e2f746df80a91d1a19ca13ec27904f609f45f08fa317bd06d61a981b48cdf19bc339c21b17bd19be14785571d1a19ae1138bdc8adf15bc5ef44cb8996214c1274659825e0be232ac55d0aaa2f7c10f8bf08aff08c45b1456f9bbe146610a8bdc891716b440244838112065a23cc479178e0ec46884479874a0eac5e843f18c220fc2217c33d06660ce44b14423890617c20d9c48b1b5102ee05d81b2880b2a2445b80fb12f90cf619b833d0662241a1f8c6130c2a294a1f7c4e908090fae1f58c6707de2fb21f5c3f107d62faa205ca2b0aba00cc1d143ff88f2049a1e9c13309710136026811c872b0fac21142bf9d2a3a4c13a42618676327212fcdb90246004c1ca422b8456330c11b8b96845708b41178bac8313032c1ff842e82c70cec19788a280d30eec68b4021804201a40b185750fb9058e18980688043058c0348b89004215d43aa402182c62e242b085a504be01a42ba840b0f9201a40b18b890ac2169412f8015045636840c48dfd03d2008430985f30b2e08cc7a9422b82c62e241158069003200ac0fd816106221e1a12fc019005639646218f5a845715ac034418587a2020461a40b9823202e20b1c06902c615c440741638aea01a205cc4e71e4d00860108211109100860108433004239640b182bf017201a42f980ab014614641e9822b03120614148825f0eb224843a8874d0e5215bc35181d10ebe1a4c25181b1193a0d5433583ed0cdd097e1e98069004202e472c8163057e14641158189030a0a442f9825f0fbe1ccc04087c51871097e72c82bf00d217cc38b87011a7e19b461b82610afe020412f457f9cb21cc43a0830904ba383c39742619cb220743e58c2904ba34a40f48dfd0f45097e72c8069057e30dc2f987010cda098c0f4825f1cb237f418487bb047a1e5a115c10d1b42037c75e418587a608ac130856f030a13b439e456f89da1d72130c4ed0fc5061611580b90a3230dc27680690be6058c0108e59057e1c6432b87010cda1c5c69f80b90f9a2064040856f030a03d46068d2904c21ebc0f48e468adf008472c807300ee30dc6068353184908ae6228163017214640108e59057e01a42f983d30d461b5405580a303a201cc03b857f0456206c3f38c770f9e020411e8c2506a6303a115c0210172058c1e98e59057e146403485f30d461b542b7857f00e601dc2b0865503621f7c3e280810456309232ac2bf0cb115fe034875912421d443af84a303623c4c3aa456f804202e40b183d31cb20afc28c80690be61a8c36a85610ade1d643a887290ebe128c0d886730a0915be01080b902c60f4c72c82bf0a3201a42f987010cda15842bf86550ade196632c8673882e399232cc5f30a0519560108e590172058c28c82bf00d217cc1e987010cda30dc39987310e820a4c12e457f903631dc3e7873f010233e22b7c1b10fbe1f1476243d38042316c2314163817200840b183d2881730dc40543d380d22fec18987ee82c710cc61b892f1cb21f4403484630fd6368407a8ea502c6))) (q (ReplayFast.packedGroup 6 0x3c5b184cd17ca01540698bdb01ae2fb40608be9000e003409b81cf016e003c5b18053033a018c5ef821717ba02842a5854d17e2173429e8be7068a00e45f5863317f20662050c055016e003c5b1821717ba0d84112819f17cd018e02a800f16c6001c006813700a6132c2a5806301422faa060c007001a04dc007872b16c502fe24e84a314f901b6007857e80cf10c405e8d5a80ab01545f8800d0506036c5ef4059850a0ac202bc5cd05120ac202ac00f0d1d004e6d4820a801f003c5f881310e61003e060800f17d2019c5fb400f81822fb40948bdb00b22fac003800d001e11dc009806d17b22e4c2688e1109f1004e0988be304fa015c5eb805502522f6c0cd80c117da02fc209863f0c9218ec32d800f08ee01645f5800d036a13ec27c84d101ba317c5f2400f82522f6c02b8bd701822fb405f813117c609f4209819b0246003c12f8b9105660e9400982e517ce0e64703854b0152083c092400f82622f8c13e805717ae03045f6841302522f6c0cd80bf024601645f5806f001e2f841cc828d0b1a152c06185bc80af03045f6805717c60afc2b7405782b6015c5f4415b828619cc0948bdb00b22fac094807900b6001c1138bdd03aa36fc020803501520dd437d8377029d049e2658be302b60e8c23b848f03662f5c20886310c8e0834172812703462f920adc0331e5504fe11b822d17e22f742ab8e9281df148c2a340db851e155c32940bd8862138421a40078062001c5f4813f17b203bc07880bd082a2fac26883eb07d102f606d80bd06de0a245f140db85022f5c0e98bdf01b6066c20540db97ca0a045eb81d317be09e406d82f10432056c4ae4219843201bc1468be084330a0410c8bd683a70a3c0e98b63027e2f6407880310036008c014802f0412082c7a285530a31074e09f8bd901e203bc01785f10416154c1a5419f8a7a2fc20adc13f17b200c4017806f00e22f845f5858d04aa059c1f4413f82b604fc5ef8029001a0a241ca415b85022f5c09f8bdf05de2f8c0ad80bd027e2f7c11a800717d2008c014800d082602d45f680d107fd056e05e813f17be0a045eb819f000e2fa406d8031051a2f945f082f10632074c11a815b082a12ec5f585b907d104fe017813f047e02f441e8be2847f08fc1408bd717ca0bac11a427b8a1a13e211fc00717d2008c014800d08262fb41478639016a03442668b62827f04fc37e423585022f5c036819f0433036c13c895c827f2f940038be905022f5c0118029001a0a3c09f8413016a2fb474180d1034319bc5ed413f8502001c147836f0a962f5c0cf806d17d2015413c80230052003432186450d121a7c09f80b504f60ebc1cb836517d606841a48be1062e16346484007800e0a045eb8125047e2d8c10c800705ca00bc2ac8dcd17e208d45f1423f800e0b941408bd7003600bc6a880a90412049210cc031073d04961778bde800f006c0038bed024a352c5b14125824a2f8c018839f043a2f7c2ac823517e104960038bed004600a400680d70431001e018839f0a960e7413c80bf090e2fbc02b8b63084204941e38be30c9a359c11f86290c6a2f7c032800704011086018839d024a359c31a874d082302f401c823517ce1de45f8423f805e0a1c11f412585022f5c06d8477024908fe2ae820a827f0a0409f41d38ca21a2433281d305e208fc1498de885031ab41404395872a1a52205cbdb02521a521ffc21d16c50fae2c485f086df008c014800d016e02d2140c28117be0a0e10a821b04422f745f18ddf16c50a06095802f041109ee5f680d701a22f8c11a8b6284f309ec2db828104f200bc105427b850209e4014802f001a0a0c12a8be104f62f8c1ca8b630416155c1a5c23717e10a0e014827900460a04018801b005e0b44141820b0ab617c2141c0310052008c00d82d101e20c9a140cbdf05062f92004c1a300aa02fc004821f0c6218cc34c8647024e048423b801308162fa420986ed0e0a152c1a5421f817e00e45f3836d00ca0ec41e483c717d22fc45f78bf30ab2108c1d1400983460024002803702422f743278e930d3e152c376855d17d1086614480b483331c145f04131801a37dc144839481871a4c2e68be28183034400680c117c637dc34b863d17bd03066e0866a80af04a4006805706ce0dbc0cc8bf100ce03440618131029d019e00f806717c604a45ed80c106de2fac038836717ce2fb420383eb082208645f784fd077210843fa86ab05022f9210ccdbb0ab219ca0ccc057003e354c3984131891e3142061c4870a1a18b427c8de70b4e136c2064057873e015c2ae8bde80af2fdc5f88219043e2f746ef8be2801b18dc5f6800d08222fac0cc8be900ae3f045f7405787fe2f7c31b8bed17ca06b45eb82f1034e2f6c0d580dd017e13f41a7865c801b2f9431b8bed017e015c3a48b630e4a0ffc5ef863717da02fc141819917d2003423b8732817f02fc061873c80af152c3a48b6302522f6c0cc8be907fe2f7c1d08e6908ee2fac038813117ae015c5f2469584422d8a0ccc7250c6e2fb420983ff17be06640d38bdb018606ac5f28bd901ba0a0c17886948c6f1d245b18dc117ba0ffc31b474d843a2f7a3a4c3ff0e511d0e0f182548e83029c21a40bd818202f439ecbdb02522d8a399c0a718a11c960d68bd687ff1ccc39283fe8e6702cc104801d014e35441ff47258e4a) (q (ReplayFast.packedGroup 6 0x181c338847a891f040c089803488fb166c49543d987b23f3212ec59704b911e62588fac87df17ac1f741898a120622217c257085d11ae2728e28886312b47da442b8b3e37d2211c2c115d910562fc8ede8827016c44d429d8b520a72205c59b15690fce2d28ec087df113430d415f89ba057a1f5c2cb0a590ed602586908143028423c83b5075a0e9c5e240a181420fac1e083b917950fae68583c7178502860508d0c873317b457e436f822a01921b2c93b027d0d8627f84bd082e0f3c1f74345868a0d92036c3f3068a272c1b789bf00da269425185dd0bca3c1c63a885d0c0e03d438886db07d60d844bc836f137e06bc0d88b15111d01b62df834513961ce41a289cb0be60dbc4df836112f20e644d784ad1ac6223c64a81b100da26642cc841d09e63c1c28143998732102c4cc439986de26fc1a289cb093a17ec30387110db6104c44783451396181c38886db0e1e18ac1b789bf06c225e41cc8d2b0a0a23ac0d7810f1cf1104e1b789bf068a272c24e836112f206c41f5440b868a272c2fd836f137e127430387110db630f21a2c361069632541b78345081610844d2440b86de26fc1b0834b192a25e41978965081626644c58413128e26da209c36f06c20d2c64a834507ff1374733434b86de26fc1ff8999069610644c5440989ba39121a5c98b0696183437783ff1332104c4d284150bea0d844bc85610af627242cc89348697262c1ff899906961664204434b8dde0ffc4cc8413134a10541be84b106963a6a20ac37d06de26fc2f284550d661b54777441387fe2664377836f137e104c4e4841d085a105425a8b5e884316b4700441588260dbc1ff842d131610544d789bf1332272420e85990dde12d45ae8268882b0ffc20986ef09560dbc4df8999139210742cc836112f210b45ae8b5f193a358c4474413896a183a208c5a91c01102e6a38082881338b44e443ff9bf638b44e4836112f20dbc4df888f03621bbc30485611316107c14c85050db218ac2e343f9883e1eda1bfc51f06fd0fce2b9898a87d736f4282439986de36f44df4397886e11f478843959d2a0c92094c59902510dbe1b781c313950dde2fa8e3886eb3e7c6b5846e86df18141b2c361062d00ee01d860686c703a419341a98fd20b240d443618f121e2c7c6435582b23ad21a8c52113cd0d2e21c89ae8693127c6e540a18142345a1a2c8eb06660d044b28083111d0c6628b8db102990c5e6b88311062625e2178cc8505e227a41878a2e85e30c041828ab085db136c2d583d907061032175c341010234d413140eb81d60b4a172ce1d16910afe2b38d7e85670ae419882d8851f16942a1428387a214ac2c0428182b20c7213fc2c119f503be2cf80ee824304cc6d981211e5a3d9213ec6f30dba154213ccd9b1511067668e822319d506660ce819884d3126c38d425f89ee38c211fc5571dc508d611a8877065e21d211ac33906662282115c341066a242a112c0611e85087e2fa8e5c8433103c26d83e9080d074605180ab03a1085e11e805481cf039c747420f8582197c75c42019c0a07f60fa803883bf07d477f41dd81c605aa0e9c0450131073e0fa80638c3e018c72f82e0836b113c2268d4883673ccc2f841a3989a0bb20d0c58f07f209d20cfc3431a5218bc1aa419d844608aa0cdca6f13fa0c044c741998456088410a8ba082e700cc0adc28d049904fe2518dca826338142a24129883a1702093cf3305c104962a285ed05c1048e1c48bce8243012c020815081bb0b046d240db8b5e09da061c4df0a2d03062cc892c817729cc27f85e1193102de0d58170814311e41de8bcc80e316541e883f30cf101be21580b480db10fc7bf4065895a3922031c385071a11ac77f40558b263c3a029c5650b8100e62d68546806f168c123858e80230f746fc400f83e6046c170400d8c2617d475f400b8bda0bda003c59b0a36199a002c0c9008e026c6a282688007003c5b187290006003c5b18be504fe04fc5f1400380aa003c5b18003000e0014741400780c62f5c00781a0800b1ca40028be9001e2d8c2ae8126800b018c5eb8055001e104c74181a08007018c5eb8055016e003c5b1805317ca068c0038be301ae2fb40018bdf05e2089410b8bf1000a2f72001c00717c6000c5f2800f16c636d45ee803700aa018c5eb80d717da068c05b80531b9a0a2c0ef8be10e0a18cc10f40078006003c5b18229043a001c5ee81d517bd00260548208800f0154054800f16c608741048bde80072f940508bdf0012000c5f3800700de2f840ee807117d601540528c7317ba003c5b1865500c6015400780d30295000e004800b00060b940318bd70346015405b800f16c601b45f180d717da0ef4331806480130b940318bd70346015405b800f16c6014c31d863f0cb61924004806317ae068c02a80b7001e2d8c0298007001a2fb474180d717b62f8c38a835108122f641b180ba8013003c5b184cd00aa02dc0078b6300a6018c5eb81a30c7e19241728007001a034c5ed871500122f6416481730cc10016060863b0c7e25743188dc7000a004401c806504022f9c1d8854b1a9a2fa2060c05501ae2fb40318bd7016e003c5b1800b024214f46b38be70c6a00e2050c06303fa0bf2031c0630266015405080d3001e001c63540a197c619cc031813317c60154054800f16c608a437d8bdc80c7) (ReplayFast.packedGroup 6 0x343e9401782d62044030805f0162005c1168221046e0ef41d88cdf197a14f4674401780461ec40b58811004e02c420c882109ca20dc25084e90e8a187c26d84590a3a0294151837300be016c00b8bab170e2da40bd817716e205145c7401782d6017402d8215002e02bc5bc4017804e05ac01187b1102202c420c882109ca147405282a300c2017c02d8017004a07ec0cc80c50e6a12e417781788333008c0b5881100c2017c02d853d0aee028443184b903fe05e606e87c0816302940b5881100be016c0588ba9044617345e940b180c2017c1168221046e05e2052c0230f6205ac40880a500c2017c21a886d083e15cc058822d044205e665f8ced19ce0eac29e8ce2816305ac408886d00461ec420f80a5086a017c02e805b17022ea4057c2ef102e1f02013c05f00b6009c5dd853b0cb9009e05880a500be016c31087f704d60662011c51d06be008c0e682ac804705ac408835f10da15cc0e38745015e0294030805b0046135c7d884df004e138405e884f106e208405086130bea106c1be85990a26195c7318cb502f232821afc16b038e1d14408851d014a018402d80171c5e135c26f802709c2213c41b882101320d7c3b28e2b0a261454050435f86fa17d4309805b0682167404087571dc20f1c5b541c78a3a138c0e38e2f055b14741af80b1014a399c156416b82d6114c257866a88a714740b581cd00ba016c185866b029611dc22989390f51114e229816b0a3a0734185805b00ba052c07a86630bf6205c3ce87a50aea2d9223bc51d16de138c310835f0b5a174a0b5c45302d611dc41584b90bf61ec402f805b06161a9407a865f1ce61ae43888607046e088c5d5465f902e1e920b5c16b061619da0b5c4530f6217cc057805d00b6008c1858311102e1e743b487a50fca198439684f30f5a05ac33c865f0f6919e627987ad0876184c2db87b90f061ef460585930ce61e52337c57d0a81114e33c866f0d12114c18581151b221ea2344c4ad166519e633787b1093a17ec23b805d00b6114c1858115029636440d7879d0aea33d2135c26b1c5e0ab233bc8170f5119ce19a83548ba702c4052805f00b6005c01282ad03f6174c0cc465d8cba0884432465780be016c11886568ce30eac65b46618a3a017402d81bf0cc119be259866b8a3a017402d81cd02a5199e26c8e568ccb025406d4661821a052a08cc1191e8e332a28ec66112721472331c663094a127c41246638ffe12643fd451d8a3a0c4c132851d060e1f02330c51d04ca198418987908cbf368c6db8709035e1acc32f814a8cc30c3428e426584ca182a32fc0f50ced147628e876f06221fc40e18d9b08a5147628e89390f320c2c3f88265896e099232bc21b17511476058851d014a0ac43ec806100be195c11082311f4e334a32bc6570162147405282b10fb21fb4030805b0cba14f40fa874f052a2ecc42c8bb88cbb016c43282150cb7086c5cc46578a3a02c4052805f00b60ac45dd451d8cae147449c83110edd195e28e830b0f310ba666d8c7905d231ba28ece2d0fe10dfe28e837e845308a45d546558e263e32328c333066a21ea327c1151ca1178e0e4835e8abf17b42f785e30abd19362c7828d1f49191618688e68c6f3a5461645cf8b560e1c2728b8281e303c46bc455b867e156a2c4c4e708e90ea62cc85ce82eb149c0ea854281db03b40bd817718ad03b60018175183100260ea8041001203b42c4863c80d30ea403445c79a2a346c1d28d1c8b1301040ea80090c9a03b60208d5101523a342ab860901d9156e68480fb05b114fe29f896b062229ba29fc30d0626263a076c05b008207540048d51014602a4746855b1bbe03442ab86370ca203b429f81fb0a961a3432782c90b8e113c1b686451bfe326c2c48d5f1ef919461c28f728c9f07540208d5101523a342ab868d1bbe01040fd86370a7e16dc644827281db0bd4099844f01d9193609d8d908923124440685ef0c89192614982991291191e22284728c8b280c74846438c860c1c1858a948c87286c18989de8c7f123c23840f382da03ca31ec2c105f118ee21e8a7e801b0cd4006444f8be21136227844d00690d0e5178ab10686297231cc639112e0c2c45b4639860e0c4c44f46378a423e6231ac581112518ce7b58a7a8c632ac4317c307145d18b618589e8809b2d2402685468c531bbc3148dcf116118a63148e2d116918a60e188af1b3622b415e88ab115210e420f8830882b126420a44018802386230dc9c30566295a307c3350662224a2e3c2470e3d170603b8c3e8b1b14bc298848e80ab392c7128054801300246a8458980b600fc7df40d781ae10d2141c43d02b20a0a1e6c4971ade1a841e64581861a22da2bfc5990e2d15be24d843d0d8915761e78a728aa715f4610417f8cae1ae40bf8677035e124c0a7431d82b20c722a8c1ab02d900360ac800c80cb10fc03284ad0862123c1b3846c8a9b3ac43698f8a8a9703346df452d883e0982284c509114d14ae252894e8a3f164c2ca899a8a3300c400f811c8a1b0e7c406450981f62932282cd6d00990c761a1831c82fb304c36a85f506fa1064250821f0a0a05f41fb45038bea17dc4b744fd83620f5227dce9d139913461898f6885e72ca464588d485b30bcc16c44cd8bde1d0a265c96706620cfc45244bb92b2129c4a744ab9f3a135223dc5fb087a))))) (q (q (q (ReplayFast.packedGroup 6 0x11ca347ca790b3a2472344c36708f9197e156865e81c7038c193450b8b5a142a342c5250a4e0422143c20b050e09c233cc5750c0a1b9c2b58adc8cef158c157466b8a4200842b082b7071a0e1478185a68cc715c453646618a420e342d341df8212077a32fc4530e1919562d28655053d1976293820b0015195e0108f770256109232ac17505ed03fe07f8f2e817f02fc54684991501191e07281508c7f16943258d690a85186622f85f08c2f3aec139446788ce18822f4c0210ac21094222864a853f0bdc14f820a85ff16942a085ed0a4e3cac17f45d5855e149413f454b82a2152c0a745898a4a143228bc42901690ff626f810f038212cc2c4851710a60ff40cb45d3867e03ec1bb457f861e26b21cac2c9072908d6010856104690e561ca8da487ab0cbc30a83d4846b16a418f85d682a708d42bf83350682241a01fc14f02a600fc6a540c38966073406145c58882136425580e309a9170622085f08b4f0ab4213458d82820bea2c5c12f05f9110e00e81f305c2011414e4109823604221c4c4e5071211bc236838108a50e262728443055a114c1c484748aff0cec11a44fd867613f2175c59d05d5042608480348ac70b347bd454d8b322e5222bc12b00690b6621c80fb05b2115a29dc1590a9907b61608d9103da0b72224c313061627621ebc44907ad05ee0bd8ab28a3b169c37f4515822a1aea190c2bb047a0c820d5c2c903560c9a289c0e905fd130e11e86ea86430f4421e81590642130a288c1591a5d09f608a8d9082c7058c13e8a30854f02a46aa419b854e066a270c4f102e1133e164815d1d6e13e2137c2b104dd131608784e7038212cc0cb851707fa1622153c2a713b20c144b544bd865a0bea248c0950329123e138827501920ac20b5c16b14620ce4484409d8192027200bc0170c8d120600b85c088fb005c248444f802e113a226c017089911de00b863e80cb005c03243b5802e0ed222cc0171d15114e00b848e8243005c09041df802e077a0e7c017039d04c600b8130824f005c09341b5802e06d2100c0170401039e00b80e687af005c1eb4063802e018a0d9c0170365083e00b820e80df005c037425f802e097a222c0170d3510ae00b8c72884f005c7a24425802e3812211c0170a21102600b8e3087f7005c79a43ed802e3d421b9c0170845041600b810484ff005c13f4107802e041a1afc0171e650d2e00b8426865b005c7964323802e38ea18fc0171bad0c0600b8e1e85a3005c6be41ed802e07b2157c0171a9102d600b80b4806b005c01a42ad802e1112153c30f18d90a5e2978a02851b0b24721427d865e0cd4454426b861a220a132c01700fe10942d384f10b62200471842478a3617a20e3c5af012a09d20cccbb11b0e12f20bdc93d157905de00b8f8c82d70ccc197890c82cb34fc2bf40af815e184430c817702f6071c0b5824714d62afc0b284ed09e62b5c2048cd1117e06641a58e271816131c42984ce82cb071c3088247157e05ec27684f315ae3344123816b02ca373c2de41658c22091c0bd84ed15ae071c55f817714d602bc1468b23068a06640b288be848f05ac37785b102d6071c0bd8177015e13b4123859f161e0ca4132806104fa29b41358ac084fb071c0bb86170c3209f414b8a5f115224fc53080fb063d0a5e30b82a703323e2c55989230db2107414b85c4854f185c43c88b9052e107447c8c3c84fb05ac0e381770bca299c3228abd117a115c35b862b110211f2132c88104c909ae56c8199118109964b589871106263446e8f8b0df211f20ccc5e501f60662123c17b015e0b0c75b8327064a0ca4267416b8c2205ac5708177062629aa0b5c5b10b6e091c0bd84f30afa05aa125c57d0855091e276817a846f15f43ad41c7802e02bc0bd81c7088208dc291821109b211cc1c68f5f05a217c211bc1c702f6396c25a8177015e18445358ae1061e365c1a241c7857a071a111c0171bc1071e08a817b09b211040bb81c70446135400b817b042205dc08a81c70b1a02bc22082230be20c8c60b4223802e05ec1088113015e0f7c24782d104960c920e3c61114d60d141878ae08333115c6c98f8a82f7184c0bd8ad50c26184456885b115a616e40cc8acf02ee299405782370446029c0d381ab04ca091c0e38925055e057414b8b45036222ea132c613015e302c4c2832d160508de309861115a202bc2f6858b0649088e0cc84f90c2605dc53281c7090217c20e3c613015e0b2416189f3060226120ccc61302f6070c56a417b8c2605dc53280af061e0c244c289f3058619f40d44179802e19520bbc0170caa02ba0b5c0af0b3e308421586211b92013c26e84db098e13141ae84b9065210b433d838f18162d6c5af8b390a320fb459e897f156603ec45c40b1854e178a057c6150c2628fc05784ed148102be30a8611148a16c430a8611148a02bc2d086130dfe28fa057c615148e18445228613147e28ec0588a49015e12742798a3c81631bbc61e86d90c56220409440af8b6e290c2b18e4b1d0a04a2052c27d0251022e26e8e1280c3136c62a405f81161a1202cc0d300b101761d58ce2802f099400b405b8bba179442e402788720dda012c1f50b5a3022011c5ab1a61005e28e8359004e187c011816b0a3a02941518765002e3dc458c85d509ca13a41fd8459109e3f3c21588370e8a17b443483270b2e) (q (ReplayFast.packedGroup 6 0x17141f6818901320bc438c8dcb0d722aec7ba8a0f093e27ba04cc4cd01320a7212ecbf5001e070427186ec830b003c308830b0ad618142f984b309be097419b8bf50212193c28a84a9022a1a847af847507ce19ec0c286a30de20c146e58643093e1122182c5fb0baa27c450085b30d2d06164ef89db112e23cc4ec818513c10bc62c986a484bb358c373412998922dec4f3810302261092007c00f061618145fa81090fca0c4c178800f17ea045c18581290b5618442b585f313c623cc2cb870106ca372c336837b0bc217e41bb89e501ea14842d98d970a8e18b44e781e9052a0972178c00f17ea0c2c084831313b9066e2d78afa801f0c2c007831313c5003e007819b06260c2c2b589db13ba0bc41be89d885e318444ed89dd0b2a0d920cdc30b17ea04a609486931c6e1712094c6db0db1003e185856b001e04a408a864f01723634350819b0926396c1788899140a23fc50e89d307a2056411e858685e3129c224419b8626066a0d1c5fb0c0a190a0cdc00f061615ac094864f0d4218446e580b9022a17cc4f189db11e61aec7918897010216cc2568e4d127e0dec1fb41298c2218140d1896d0b2a066c2f9871d0e161c0431586050f7e0c142d9812905e1003e1858605066e043c36c800f1db50cde349864f066e253419f88968b8b1a7c2e246938d361a4a36cc083085d04266248115021116be0fb8016822f10cc0fa81270222040408b83830db1049e0fa85af05c2049c2f68c8688bb03d408881010dde1172093c1f508660b8409385ed142d1cb6272836e890706f4241472b895a10fc6d6419b894e066a394c42514051c963088dca8bcf1d8418f8fc501690b3e0e0810d1c22064473e85e683e707d421981f31ca6040408b8383059e00d238fc2c7026e152a38ac521089d1c461c381f103f2005a386c70d094a127c4cf470d930612644c047059322127c4bf46fd95fe127c56042778d1a382413b4185893e061237dcc491f8e0e2237ccf050cbd18ee545863a8ddf0dec08b41cf870e199a007c1cf086607d40078e551ebe0e341af42cf859e090c19246ed821a065c0c88e7d1e790c8e22582af06451bae2d5880519b11b9e27181c1021e12cc47246db821a394226bc4d710a5042608482de8db30d7c16e4119900a152202cc66500b2071a05cc11901720e1408246d384ea3ab413b46c5870a0d7a266c5a901520a942668270866f0cec19b887c8d771844479869313ca165c77c46b793c627744f285f9027d1ab62ca8a788d5713dc05a43fb886616b42a185ed07f51a962ca8a0a8d43165c2ca88f687f727e41fd469f86760cbc44a469b86760ce4439468593ce31243428b7a88f70e4c23d400f8e96045c01c85ed001d077e21985ad1e0a27542a4838d03bd19de33b88708b1314842c4426589da099223dc49d08f50c8e225832280db1844036444b8a4a112a1aac61506a9128e3088e3486cb128c1b242698c2609a2245ceeb09151a662c98caa86e702cc7c9419f8bd60dca0c5c32f033d014e2c98052818f031c0c542018b3e374a0e7c433039d045e2198200820b041408b469791f6286420d8d2a8d2b14843d54693912e0d0447945c5939e0cd444b446b95422a147398a9087c70f8c2e244658be20db423284be824710d420341098bde11ac162810902460d7a31dc63b14f919e627683f08cd70c2c33540f18c3e17c407280f08cef020c19e466b8622257a254c115095118b6189862c8cc7393c19f83371161197663d887e83e707cc0888e528caf30ec5fe8baf190517562fc8656860b17541828e808bab2794187895a8a2310ec288411785ba0b8c08b835e885f10bc19c832f11e110be4e7833311e50cf619e842f11b2236a2bac1591639130e15d84c28ad715ac2ea8575000a0c2c4fb46578bf617f450a46558b5a195230bc61704e119563328277011e3de2139c0c704e518fe2e28e5a8c3316bc6f745e5870a0b1408445d58ae200142d98575061627ea270c4ed09c10ade1bd82b6895718440be44558bca115216cc33f05b1062626b84aa820f0e14083404f8a4200842b08f050a823c041028660800b001401081890baa013c16081f103f20ab47638678809f013c2eac189000a15842d285b31e0a175401086770baf07c4795406f8b6a137c27884b300dd17562d984458622111228fc5370c31062600281890ac211cc1c6866b0cf2195c147444b87063f3a064c0c903a50016002802102ee0c4c33142ff87c2305a143ce95050d0a7e28f834484ff14842e883671e01013e18887b2800b001402780210b6607c479581f9058217a40188676809f37f4002c27f0b66001414f8444800b16d42d885b30ac2001432e863f192636ca002c0210ac200140278383065a1952002c5a50ac2192c17f8525035a001213fc5b304fe11162ba8a9684ff09fc2d9829f861e15d47b1427f8ac216cc14785270bda0a7a10cc6150c2228da0c4c1330432111433c85d705f2008429b827f1e520b2c0c44219888a19e42b08219051d111618880210a4216cc79487b30baa37f211ac5710ad62aa209ac44b026906262da84f70b62008402781fb088a399c11a831f059213340c48fae8baf158432582198bda390a002c0210ac2145c11a85d7000a0862330c3850cc11a461c38fce8cc715d43314473804215842a285490bd61494293861f08a6) (ReplayFast.packedGroup 6 0xc840f4811509c20f24379cf5d123d0f2631c86850e920a4c1838af107922832270c32103d2138436ec31315c913862f986390c5a0c24189830b052a0bac4ed43218b62154a052c22b0dfa0c6c28d8217120a25040528932863708ac1904217852a170c37886f30dd21b7410b82bf13ad094e1ae84b904a618e4007831b153a247c51c8aaf02b23a5a18dcaf1060e275c512853b1441001e0038a5d145e2c3415d85f50635001e003891f155628e42708aae800f0a6418389051452275c0038a2c8eb3125451247498e9222da3aac62d0ea3166c2cc890e8e9f17d4578474d860e28923a5c00f13d62aac55882bf155d1d26544891f147229ec55885f5052a18541754745860e28b2339c6cd184e19ca366c5a51e9a3d3c10686728b8b1a1446688c51196229c468889f11a61b341e885ff0b8919ce7ae829315e219cc183874393fa283450d8a21145a15d61be84970ae919ce52c89d714aa292c52d81ff07a2020466a809d184518ee3428a9d151222dc51c863b0bea19ca39ec29503fe020460f47398bea34da338c35d12521baa2e2c51b0985143e33889330b322522270c295000d0cee19d88b7066a28e21e3c3c706a6093a0c8c50f09c2064219cc59b06710f1e5db83c70b891a760d8818a8687107c76c431b94ba25241a1831b16591a5634286948123168427485ef0bda0b1c32b864d01220f740ca400d801a0cec34e8a38801b1a1438e800d0e311a7634e88b68e6f211441c8651004d1b3e2e38546801b1ad43678737001a231c4658e73119d003639c800d162239cc58f4739960239ac5824737949a29447398a568503235452e8343145e0a0459246ef8bea29345848b01160a2b0c1c986ef16851cd62d886408e67138c16f8d79058e1382398c8b714f62a94544817d14dd0c8652c88d1162e2c845148af30642250a18eca5911a22c8418e8a288e4b0f7c01a458f8b1e16e4744468790d61d1c3ea876710462ffc428432b86760cac38b461d8c3a0ddc34387248007300c62080028e4b284c585893716da2932391c2ef123e22dc4f58a7b152a28e454e8321155d1bf65968af9145e2c6c4a488d5164a0c8452e46c58c2a184452d46af847a062a34eca9d07c30034544433b86760cbc453401f803e00742dc824d07c2163a338c59d0b362be22efc3e90f55171e1b68b848b5f17bc326836909da0f821efc44d07bd126637e8499094a2b2a111c223076617c40198d60877b1abc38b43b3844600d42ef858f0b720932184c6130c2a27441848a3485df1a74177891e83bb0c9c05981dc85df1a74177424f96ea21041de8670816702cc127832486730ce44ff43339826024e5858937149a284c5b68a88810b021405a4051812601420d2c3330765035606a81a489533cc460243e9871a1b121d7c3af1495026e6bc809b03290ee62718e128137026c053817086670ccc19c8a388767242c197891e875f29ec506893316da2bda1d6cb0b07d229321d3c5ef095105ce29781730b5d0bbe19d887a80d301a41d982ef1a260eb468740698b8e01a468883af1a190bbe1dc83a71a310176177805c87bf0f7c1bc470b9f9609c2377c159118d056e0ad8df88263347c09846ed81de167c1f6864c8d3b0d0419c88b68caf0b0c1af81730cad179617185e501dd1a5677283768d0b184c30a8a548caf17b42d7835e8ca320bc41c885f092a21122d7c3db1bf111a620e8e6288c7107c50543cb87b6305a1e2cc5b078902f603980bd08d1048e03980790146048a05ec079014602f4203422b8ca208ac45343c588c605da0e4c35b0392097a1dfc685077e1e321e0c3c1045a088465f4347868e088432b43c1973a08545d443bf85b61a521dbc5971b9508760628723078208741e583bf078a2f121d8cf49076e2d9c28a43ab876216bc1d583bd1a0d0ec66828bbd0762340a1ebc69d07ae00d236ccb4118c20eac63143c7877a0ec467b43c3967e2dda1e0c21d07860f041dc8bd287872f241e38d12877715f42a1421d843a0f0c1dd83bd17a90f0e5e883c31a3904c65718ab7083a2b6a092c39d1e91046e092811b026116be5df83a517810bbe1778b7d0b5e1b62373c46d0c3e151a36ccb7316fd19b602e821b0cda2ed45db83a5176500962be80248d7703bc1f68c16879317d417540d386b2034c7c242298b6e15f210ecd151a220f245e342138452084c5cf821d199108a666b822919811a961ce83a106ce3baa1dac5f10a4a0ed2350c80b0ff21f243aa873717fe200a34bc697043608845dc4697975608c466b44c9899217c202ec05d0d2d1a7e00a81768d3708c4116822119751a5e5d48ba5074a2e9a336c22100bb01741de83b119bd017602e8ce68b8b2ecc1d28bb48b5f0ef41d58c808b0f107c19b4515876e2182254c5ed06f10fde35786b087d308f449b43e788322be219bcab90b91091e73984390bea180c15d8246860b0a242de42f1928a045c7c442dd86fa0f3212ec37d07260f3204bcb7b18920e1c27285ab1ebe3c5402380171f8e025c06583e91aed068e16483d9065906262fc85fb151d06162fd849d1b95026622e8126801f0c2c7c7800f09de0c2c04c818904ba1a4c0d1856b030906262cb831311e5061630286430892127c392409997ea068c12e8185001e1844185856b0be607d408b8a4f05c60b746b2837b15de35b407a81110bde))) (q (ReplayFast.packedGroup 6 0x42408d86c5012e148419d80071f1200340c08fbb03ea00e421985610262177c3a78e6283030a640b7c2ab1f121b1419d842d02622d44767411b8b6e025a084c181012f042431880970502042404b81e513d6046c0ef816e83cb042419d8097000e0a6408d84ef0d8a3e240ef816f142628a45068a250bea159c23441df83ea15f40ef411b82b6025a084c09702b6003a04bc007012e13bc0078109129228bc52e8ab105e62cb414986ae8213025c007894502122aac117891e8213025c0078945017f003c3798223060e07945144097812e18c404b8007023602fc2798109147222dc54e83e10e5a001a084c097000e02fc2798685023618e4183872d15e2275c51085f51d8502fe04b800d02360aac0a9810914722aac552891f13d629ec30a856703fe0a5420e8e63017e2d1a084c097001a046c0a9829902120c1c5098a2913ae289450685f50ace1854234411b8b361bca04bc62d000e13cc0068153000e0c2408d8571012e0c4c18586b68237166c36e4109800e025e2918c370bbe092a006c4ef000f001c2d9809702360f1410680970212003400385b70c620d7436284b903ea088c2c98233045618e2119ca890e622a5421c86708457004408b842d02622d74130420d8212001c0068d330b6e3eec2d681f51cce122c5778c8904ea1c2c043840082370f1419d41098c9e00361e280070b660424003811b0302003431882ab0c8208342b986f304660d7425c8ae1149208f4678420d928a1b140a986f3052a170c378867f066506062db800e8237001c27685b70c82003c1558551042618e43798295041a0c1c0c089d702362882109c94914ba23545968ab1164a08f40ac8293192d083645b8a39155e046c54e4109821216cc0034109878a001c0848165822a199c108852107d21702084c165001a025c4a282ab0d8a08ac08487230dfa0a640e7c42d02622d4473187170ae636145248ad5118639ac5664165800e13b426f800d012e16ec2598109022a13c423a83750632072c34380b4823708f40ac8c96812f073c006c5b7000f0f140038097057e046c00681170b5207d47a6829d041a00f41ae84b904260a947e48e191cbe110a006cd3309ae003c0068ec9014a18ec2d486c503ea3d347a7820d02ca275c3a1889e82cb05d40b2825311a22c5c590857515bd094e15d85f50a361b1c3658307153a144445b416594b2294452a8a4903fe0f441be839319c23b34672411b812e0afc003811b001e0cec36282811f1205bc5098a25113e28bc4f58a0d02ca17d40d88b9482df003c7c486c50676094c2fa816e850310cc0938247820215f4191411b857e025c0038d3309da003c7c4800d0d8a029476485f50c76046c28d82471436275c44f8a0d05062882123c51b0676091c15d831b0d8e159c140411b86762bcc08d8b2a863707fc28d862685031a041404247848e296215fc64f000d094e35186e1060e1d2a123ca5d077a0afa11ac20d184e3ef20e7c3c5001d05d61838a7a82df0c1c54441658eb2286a0adc1f50aa5046e5558165063902965788a88812f001c0fa832080231d34552400d801a286c2ff8a28801b18043018b16800f0f1400682c7002202940f482db03f2008c08d800f012e001c71784db02de094a04bc1cf012d046e61b8656814b16ac16382c50bda17bc2a1854707160e0c1f6835f0afa01d4055807f1c3613e2008c00d058e029408d81e902b6003c0088e2f02ea13ac11a84f5026d08d616d84b90a9505d62d282c71b921a1c1f282af07d21a941d34011801e0044003415b801a16c42f6859f02360b1c162858f085619ba08dc0a5001a0c8408d82e301ea056c0ba411b801e17b400885a50a8e0fa41088686802317bc00884d91f020fa408a86668023003c008863a814b003416384ed014a0b6c08d800f0d0e0abc27084df1ebd046e052800d0bda16c42cf858f1ce208da052c00d058e13b40b785ed0236003c0528f0b0d0e1c8c2d286f30742151c1f486cd0dde1712052c00d023613b405284e0823717b42cf85af01dd029616380a5001e1a1c1f4857d0235029661b85e4801b0f14006401184561bf4287831b0ace0292006cd8b001a054c1e482df01ea00442d8800f0d8a05d41ae82350c860c1c0138a12846b0c1c7ac890482eb003c3628aa513d62aac54a8a391512091c557415b801e3c2c362815301ea190c1838a13144a17d421c84950c39016e5838a4d14260eb434e401181ea016c0ad8011128a001c0ba8aab123e2ac4117caaf03cb159c10b4175928a0c1c1178a2f1452241410b8a2c802316ac291801082b703d402d81530a1e05d45528a951472056c544417581ea016c28781530c860c1c50989d7144a056e2fa84891ce502fe2cf820d047e05d202dc00f0a46167c02d801187ba00440ad857d03c9016e2ea81530eaa0c4c05f82351b96185402d8a32801b362c006815307920b7c07a85b1001e0d7431d86f30b2e19ca31dc00f044728b41838aae801b362c1e482df01ea0444080863b0446003c178800c844716ac61b82228c77362c1e482df01ea1a54287800d801a1d3c31d469585be04040888d8b001e30dc2cf82228ce71a54578863a87930f1401182df022a0f2427684e1801e1b1478581530e463d7457885f50b8a138437e83e50ce5138614987170e0234fc18e85670de90f2627685b105be) (q (ReplayFast.packedGroup 6 0x39c0fa80e7017200240038025040a022c0b28c5b02a613b41608ec703f21c542db8437004237ac3e881d1012212e40aa40b9800e0b0401280b901160fbc76340b98ac2001c01280e70116059462d815309da0b0476381f9086e06d42db84b9014637ac3e881d11aa20554048c0f502dd022e07381f5000e0b0432c816d01ce009462d81530556057c62782070012062c00880f5022a04040c085b702ea046c21b8d61017e0fc42c885ab06e2027c05a809101720014109808b039d02461f882ab0396036420b8091000a084c2b98ac314de249c2fa840a8317057c2ab8024817312e41ae83f102a624bc2168377014202e4561418185823b1a0afc00705820bda048c92f07e20aac0a9815f012217cc3db849882eb148408d854082bf24bc1f882ab02a6057c048c0910425057e2f9815e82e71134107416f8ca21cdc1bb8dcb0bf6209a05ccdcb062602e20afcdcb0f6e0712012c0250bae039a0adc1e1084a02b410541098b3e0422012c00718b6009415582c105f6004409d857d1775049e212844e823714dc2e34109986e0eca082ca75150629a454c81b7153d02460488de28137173404d40f180ee01cc05180ad04dd039e6fe800681c7023405a40bf805200b422840b98bf629f2059c0a709f100466c88007800e0b0c0088324809712b472640118022001c1618e591aca365c02581d701ce038c1da4011878a004204dc5cb01b21022008c00705863964008809b036a07e41938167084a17c204bc5230be1024e3248ab1011719240c040118022043404540118022001c0f980070586022c19280930b62022c00382c3017202cc04b40b98022001c0458e59048d02966e080688023001c1618011014a022c059c5ad03ea148432780e50d9d02960088097800e359400382c30a4207c42f885b7064e02cc6964011800e38dc045800705860c94008809395d60772008c5b1000e0b0c155808b064a045404f82390516004404b809b03d2024a04dcd65000d025e45b8a7b15562ac44f5873d123d024e17786490de60c1c5068a131a722882008c1150626190c316830b13b6278434989e500222772045cd97000d00463098414801b29ec55783d11539001e00684f30116001c006810d01be057c049801109ba008c3888521036a12e438f85f08127001c006810d01be0044049844b0209024e00380111baa15f2045cf1f000d004600684f3000e3acc36d80930116003c008800d000e137471782ab012e0d74318842d026233fc14c8180812f004425c809389da0032045c00701160032048c6e90d4617d42ec8b0b075a160a035c6d5187900361e2800c80c716a42f3405b8a36025a023c307145100360068007021a16940238e5503ea0b142d88c8907f617341384047800e003471784e70b6637542d8800f07e23c2c0238aab153a28e44f58a7b1512247c557851b08760f4430085f50985011e00680071baa16c41f285b3001e38bc2738735008e069478583f10e2e34fc3a28093075e016c7ae8b6d047a28a46ec8a20808f17d45828ae716160eb41e88b4c802302e4003400d808e1a14003810d017200440118127034a00344a2806315622a945448a6f123e17d42b9841f1591018e0238007021a0044093800d128a069405c86850c5e1bcc18382231e3e0a644eb8a1303d208f439c400d8b6e0032008c007001a02e429080470022018c54e8a7b154a2a2453785b7036e2aba031c0070db6011c003800d0a42004405c8685021a069433e8f1f058e07e403185610042157c11285410c3e026a031c62f0a1e0c1c14c8a0d144a284c2fa846880b717d452a8a5b0876350a008c10d09c61c8427782cf1cce064400d82c701e10036003810d002213a479380470502016c5588aab123e159c2cd8217001a2aba02dc281021a13a4793862f001a0bc405f4011808e1a14003810d00c6143c0d2867d1e3e02e4163801100d62ac45558aa514f6247c544856700b501ae003810d00c619f402380b90bda17bc287862f017e167c11b864c80c716b472a81f50bda0eea023c007021a003c02382df021a13a479382c709220242023c00f0b6e003c0ad862d06120c4c023830b11e6279421782951715011e3a8868e8023138c3998047032900360ad81730209001e003800d00c613cc00840639cda0722008c00d0b66042400380630e5a13bc08b800f014a17d4008833b07e218ec37986390b2e01ac08d89eb158e06c41ea411b8bea08f42cb833b06563c6c251406b8b2e17d451c8a5913ae29540d882930a3610ec1734063801a001c2778109001e00441f88063014a13ac4298f0b0c7618e4379806b0bea046c4f58ac709f9046e11e817502362a740d882930315046e0ac84c080d7292c52a81b71491018e084800f000e13bc21f81150efa018c00081d10faa1f0c035874680c7001c25681151c9a0dbc03185370bbd04262d8800c8133078c644400d878a003204bc3d1083a1a6202dc5f5083a2b22006c00d021218c2006c1090676025c003811b0d8a016c5578593001a0efc5378a890ae617d42778aa513261c7420f86b51cc602640c0400d8212046c02d8aaf0b261b1419d800d0e620034084805b0fe6046c04b8521000e177c0fe816f03030a5448f405b8212046c04b8007030200341df811705321b144a2863900b60c1c2fa8a2513fa2b1c29641818532) (ReplayFast.packedGroup 6 0x14c38241cf839e127c5368a6b14be29a43938a64839f2a4c53883a914c5072633c81c883530c444bb41a181ce049c0d2800e81cf039c02a412780aa007c00780910ad600fc0d481270cba16c477481a1034f181418b8f3b1202069c0c2412780aa003c01f81a9024d04e6691830f027106ae18983110ee106a63688054817f0b2405f41a585923b542de415f9d4e207a093c2c91faa06ac27c80bf888236242e08f0d024e14941c6815e808b011405f415f88a6199a01fc4ad007d02e621f84ad08ed027626f8c6880ab007c00780910ad6049404e80b9023606ec0c480550cba372c0af84ed034101560dd81891cf606a411c84ed02be325433180550349072632e8dca838b0c444bd41958c6e39ea05cc091003e02740c48125032a003c2b586051e9a0c5c08d86110b6a082c05c865d1b96069e2ca84d0813b0274048800f003e065409281c9034e060204ec091003e04940078195039206ec0e2865d0ad613bc279809c839307147a685b5053a390c03984cd0d55071627981a8834f06540078605034d06ee14f830f03761ab455641bb8b32164c53b40dd8be6037438486070bba24ea06ec6b301b902e616487e910a6131c05c41a78b5a04fc1dd41a59b3a32ca0afcdcb0c0e184438483450d660c3c4598dc308d502762f981a10e321ae46e585f9020a0c3c0af888d131214b404e4105820a2a9a0cac125003e0244438856b0c0a06940d3835d031206546e58611062d069e007801f012215ac3028133032a240479c83171eee184404d837b06c90696092801f012215ac27684ef032a046c0c481a110e2372a0c4c5fb0bf215fc0c441a19e0e0c3c54d41958122062e188853883031814792415b8bda0bdc7bb812b02b505be18888da824b1814190406b8c7e396c3b9836907c500fe21f843102660e7c2c483850dcd007e1ac803f003e3bc42108194803f007c1ac860500d616b4151811915de05e47c3807302ed01ae007801f06b206540b08f4d030100fe1ac801f001e062c29081a1054200e470c803f0b5a09d403b8521007232a41c2816f1f0e04940f1403f834216b40c5852100720d641508e1904ea0a6c007801f15de35b412a803f0c4201ac27541a186b2062c0b08194833f03940264195982205da0c8c521086210fc256839b0dce0e34213418b86b2007c007818106b6069c182802b05a1060614485bd0b9a3cac005828e82eb05541e9814a82e72bbc1c7836b194a32220b7c2430b4d05b62be811900923de20b3cd4d1f6505967bb8542827f04cc257858882770b247aa412588c21882083c5c3099501ae16484c90fd1016e188806a807f18843f4835b03763ec2007c03f001e10840488bf506220244302803f001e007c6498125061616b42b5862109ba05e4083805a803f30dc0bb400f824a007c01f800f01061a7a00fc03f027602445fa803f0b3e2c3c0bc801e8277167c7004125824a00fc71f800e824b0ee401f41078b5a20cc2458aef1f363e1c047838e818732a4083409d934226544c3837d136901ae06188ed0b3a266a01fc091007e0c2c035831112a501ae09f809d0616024433581250ad60c44295831110fa04ec035833502f2252a035c06d1b963bd4277806a827f16c4092830b01220c444a8887d027e324c46b413f81220c441a285950c2205844ad85f90ad60d0409f8e7718b104ee2c985991411027661086050451016e4ac895f12a2256c1a2805b12ad00fe092809d1926024401f809d0b5a18142168119071a1c2c145830b0622257c4a8813b04ee0f0204ec03f02ce0a4404e816f02c230ac048816d0ad60c2c188895110fa235c4ad8081068205942fc8dcb165e0854598416f812215ac2f9842d06160c444a8887d11ae257c09d80810682059459b8e6282db0c4418584ba82cf0d6409241658b3a0c2c4a8413b8836363c4c340c38b32166c46f403f89be04940b280c30966073401f8db1027611d20b2c4b3039a13bc254415f868a269c448899b138212ac4c6406b8be6372c35185fd12a201ac4ac41538c4a0fd2029c053130a1c9c4c44053893e106c02989ac827338f42538d40824b02445fa411b958a0c3c3864109848a0bfa066ce07019a053a073c59f1ce1037622a86a2803f167c077852315de35b42dc801f049a1aea06cce950406123a05fc70b03a602a412a40b98a260c9a04dc5450a8e16942be40918c0a001a008c5ab0d9d001e0038da10021009612281a08023001c0088e590fd235946cb81a91cf630b40b381d5022205cc74a4011800e3a9401285b3000e0b04737800718b600942da82c101ce07e474681f10ac60bec048809b017209f40938f570ca2004409d86968173001c16082fb027a12e428f86668137024400382c10cb213e2048c0250b4a039c0088e33000e0b040fc85b51d1a158c0f881091a62027c08a811b05f604ec09c813d0bd22bf432c809b012214d421285150d41026e01285a501ce0044698809f000e0b0408a85b51d1a158c719811b05f604ec09c813d03e207e40848659012214d42128525024a1a82048c5f10c9602fc04d408b86fa360a01dc5fb0075009600382c1004a022c6ca8091086607b2048c0070582009404580dd0b6e316c0a9813309de09f47638dfd086e111c004819f07e237ac0e88ecb0296124c07a837710721cec3f08835105a1ff42f9852c8117)))) (q (q (ReplayFast.packedGroup 6 0x9c090c1771d3900fe2568121007d04d621d85ff1b3e0e4c35f86c11b061b2436b837b06c1024622584530b9d01ee013812900f6129c189857302ee05bc2cd82950b0d01ee013807b026a24044e18941160e07ac0a88eb302f213cc4678a5716260d740484151938607ac5838b1f14223acc0bc88cf14ae03ec0ac81830c3504d603d85bf004e04d40a8850f128a16dc1ee857d0401054620f84f306ba2ae474c4135883e009c03d8ca70ae604d42cd817701f904d62df8177012631c473186131ecd01ee013807b025305dc480407b8ae616fc013841f02ee0aac0498c7101fa166c09a857d027610b4094807b01f3110407c407b8b361724378866900f504ee5a98ef280f7166c2d584e5070e04a40f48db304c601ec2db8f14826b2d5c5aa8e6281fb073c477406580ca31a207ccee71df9005e08782ad1ebe005c237832d0a3d01b6309861500da26ec4b485230275018620f868500c22a541348a9c80c3107c0b98e62804f05dc15e8d9b00c206ec716818d0c1215e405781e5026a15843058493034a069c013896b06722372013c439015e0c3448687db0fae29a42cd82950bfe05440138e9b1cc603e407e841d06fd0186030860b1b3618240bb81d51c5a15e415581a912f62714476819107420e4c0c481e1998e08b410a8bb519a61a3474a8c2f04b633ba0eac60b1b3618241868e2d0af20aac0d48aa9123a0e841c981eb03da366c30583a1043608c40d08db303aa07845d341a1843608c465e8b9b1d2a1a346628259183901860bb8d9b0c12158415e85bf055601840d08579074207f4322830d053226ac4de8393169e080e2fa833883fb05dc15e8d9b0c1601843048579074216fc1558975153e245c5468393052a07ac0f6ccc7031336cc0ea8cd303c2215a030c6090af2107c2b0860b0926018418682990b0e166c0f688e1107623a2030c579026a140c030841f0b36244c488883b123101862bc83a1083e16fc2b083f900c20a5419b40618c22184c0c4891512362d64030842c83e7166c74f8a0683db0c3447141e58bea17dc4c041e387323b342a041d583aa3caa0f0c041028612f20c5c18b042a08b45c741df8a2e369a0eec38307160cb20ebc38d08be0e1421341d38b6606520e7c30d123d072658480fb11a10706305813d0c7906ee4c3830d14cd06a6549830d1361069e4c1830d14c506964c0830d14c106864d0830d1501064614c829311d906364c6830d14d9019621f83eb00c9062648c83931225061e0c38188831732b41108b8c83131a6c32d8b96830f089c10a822d17450616197833112f9060636c83c282e70d4c70541718c1e25a419f88a682db10e42e9415d947231fc557415188720b54013414f8a5e143209ac871099e0cf2098c13116520f9c571412783c61c2a092c4ad0209042e188877e820b04cc6d78f211e2228ac7d940f3840a3692078c32d05ee0be4102845681a31a346df80d1081d0336066815081cf0c4c0d440c7806a0ab406340dd8ac600d206cc5a31c01031e166812b0206196407940bf89ce043c24140b389ca0f2c1c083db04ce103201dc43b0075011602286d28137061479d409185720b62044c031026901ae15e800680af070c00340538c2615ba01dc33506a900e62688632803f146c21e8ae8801f15ac048800f003e014c290816100b600e47dc80f11eda015c65483850cc20cb4213820500d610dc17d8f3b023e127c01d40578122007c029805b0b5a3db4290803906f63ee4007856b1e72022479d813300ae023e1648f111d8d022625286a680af16dc02b406b886215646d2405795de1b4c02481730e1609c4044805680b7003c0298161003e02442b5860500d63db402d81ab0b6e0c5c3088efb067a064479d85fb0691021610884410ee60fac330406b80a6058400f800f012215ac02d8f3909a201ac77d833d1eda020e252837d01b901ae2db805380a601ac210808300d6014c6b1801f012215ac302857d18420c5c30884c50cee069a041c06b1de2014a035c08300d6007c00780910c0a046c0c0813f0135020e03580ef00a6003c30280830b5a00e42f585ed0a4e149408c8f611c5e1374047408380d603bc029801f012215ac0c580850cee020c0738dcb0bc217e40c484f3020a0c3c4c48997125a268a042c0850122007c03580ef001e15ac0d280d8810b01ac0778053003e003c048856b0b4a3b4c7a685470b6a06ac10585ed1b4a158c32c8127084a13b40b881c1021602140c7406b95de014c063800f0c0a04940a7806b016602fa0a7c0531cea031e048801f024a062c1bd8053001e15ac0638677010606040738dcb0bf2037471089a2818f031c08d81c1029d036627780d8818f3bec19e80e703160704063814f95de12bc0998ecb029e010c25f802d0d11049e0c080d9867a039c0c580c78312372a05fc5ad0afa05b432a8ead04e902ce73d82410b79023e3b080b3053a023c0c3818d1bba00d2035c4111e9a399c1ff80b3053a031c346806a81670b2473d815d072a02cc240406b831a05d202ac0d9050d014e02a801f001e02442b5812700a601ac0dd803f031202fc32e80e70272372a073cc75061e086205fc2c91faa0be405f836280d71814093855280a7049c02a801f001e02442b5809d0966039c0d0806b0cf219740dd81890be6072438086e50c56073c187834518fa) (q (ReplayFast.packedGroup 6 0x162c2b18c2d006a04741ec815902ea0a9c1808e17080e3794050408b840e156400480a1011604742a580d502e902461c1803502560394066408b8256191a030c04f0006373c25c404f800614840bb800d0b5a022c65482bd120214fc024841f0122021437d8039085a16640528b5f16ba013c2d38ca50cba026c03040a58a7e240409c849b1e7d02460bb800d01160af4024853f1202000c2908ca90b5a124c04881190a8215842d38ca50cba02cc01c842d0b320314024841f0b0e029410d8b4a818b1584024855900120eac2c380a5069a18542ee86111ae60572059c177001a022c001852119520af429f85a7194a19742d680910a82158408c84931202012405983d9062e0fc42c980a5883e161c38d85f30bee3852048c52100d30e142d340518b5a150429280dc8017039c7a58aaa800705dc00685ad02a2000c0998e431eee0b34164804d0cba002c480853f0afa329c02485410236107c0a98493007210b42cc871b0bba2d8459d8d730aca0724651400b9c860b242f7813308f212c434681670a9603ba001c00d02ee05442d68003120214fc2be835d0972078c005820b0092107c03480511b620672034c0c50762054c2164051814a0462024c09109f5002e054843500d2381c0624003801a05dc0a885ad00a210b40ca860b0742124c795858b0ac605a4024800b0d1a050c0a481471eee0bec60a8547056a104c1bc81e9079e000c0dd81a5034e06340b782d91b1e03b2001c0030c520c34443888b11222224442837d0dc5000e00187a1074a03b60768141191d002e006817702a201440248f2b0ac606542c581690c120e84216800b03ee14d45a4815702ca05bc1a38ebb04da02a427587250b7905be135862882cb07dc336824f1f920d1c314834f0755055e0f4860b092605dc32e842d035e1c0c2c682b50cda07940dd80af034a069c0c6854d11720b644bf400b801a05dc0a8805100923cac2d6800b0a8d012679586090b5a14f413b8048828303b47508c468093158c0ca858b02d2055c17e85050c1605041a380491f92061a0abc42d0c520f04186888b1b1e224207ec54b0a8d03be2d680ef0da501162d6804d1692148c0224051801a05442d681530c1618240288195142e151c07e851907b2055c6a7814b02b31a346df8ddf01a237042038faf07b639820abc19507b2055609784f8827b18a41e3826a81fb0cb407e405182a614947bb85350256050c09e80510069054e1c181dd071603f20a8c5ad057a15f407c8f05006a114c0958f770236119c2a0413b8a42285c19683d682630d9c06681290a7a174417a836c825310b42d6800f04ee04a2093c00d0b5a067c216800d0b5a049c0fb8119001e010c094c131199e08b45e84127806a0e3c095854b023103762d6854903ee037208dc54b02c903f601a812b05f103e62d681f7071a0462067c5ad0a4e07bc2a3408b8bd632a4156406d84e6185a032c1db024d016e30a806d0a122cea013c1851d5225a2011c53303ad003601384ef02ee003430280271e7617ec032802309a2016c1fe85b31e72046c29f80e70726022a02dc00d0046016c70e8db3004e019427885b500de02d417281cb09da38bc2288fab0a0e0552032c00d02ee0194048859b1e7617ec00286050a7e127c711870f0c56008c268841b052a172204fc31312e5024e26f84b30cbe0ab41c2846c801b009c2768177004e070c7b38613001a131478b8023007203f42ce84ef1e7e31c401c8439019e14fa011c023004d003601384ef004e05dc0498e2d01fa18d479f806f1e2e13b401180390b62003429f859d0c460df40a9400d862e00e400683d1061a26ea049c02702ee21c415581c301fa18d404984fb013e13b40478023007214fc34280f8811f0b241b1808e813f05dc01381c3004618d407e8039010213ec04982ab0a7e15f420d809f180215cc619409f9862340433d809f1da2328c239856503923172090c161026616ac3758833071607746d282050ab211f207cc0810b36148420d80f918022cd41758fc30eae07a42b082b681f330c409d867b1da22bd2067c37d092e3a6a03dc41b079900fe35e847e804f009c01f81770a7d00fe0138129007e01ec0138177012216cc07384a7000a17e403285b1062e19dc30883b681230c4c0e2401789ce005a032c31302dd017e04885270d2100fe01f8027025100fe01f84f300ca009c03d89cd0b66271c2b6803f0b6a23bc4d983a109360e4c0bb897d0526017c25c8d1b0b9a33f202fc44101f2017c00981e1045a085415480cf174d019601f84f3061a01ec01f8027024216d42d983a102ee03f437b8d7b155607ac1c9805f097233347468c2d14723a242d88cf3047a0c5a02fc44101f2004c0d08cbd0b16331c11080b5019e2e6a029c4d900c900fe03d802700a623bc4e689bb0b6a16942d989c702ee31c44be8135136613dc146803f016a25a465389a9137214ec44985b1062e3cdc2cb851b036e327c4ce83cf0852017a09ac97d093610f46cf86bf0d821b2436b8d271f1613fc77783cf1126105c4ce81351aee3c5a029c07b004e0c340a885a50b6605dc07e8edd155607ac029828d026628e47bb8f29007e09e40ab85b1062e06dc6fd803882af1604202804d056605fc33a40538bee1bdc6bd843d1b3e1afc3648dd102ae1fa451c82b900a6146c2d8831682a3) (ReplayFast.packedGroup 6 0x64008800b071e028c21a8d51015a0ac4039802900ea074408e83470279004600182bd001706ac35440098006028c0168029003200ac03a87e9186e1f4400885211b9e004c00484ef024a329c75981051c863c8408e8493056a155c6a88175035e005c011800b071e3e5c007400b804216ac05e854306f607a40058cf50a021784124402386221dea00bc17110de217c0068e0b102500260018011002639dc0044013803200ac5c4884c801300446e7800300ea1fa461b87d1004202ac03c80130ca23acc27c8017021617ec303870f0e0e18ac35e83971c3600241ac8dcb0522041a00bc6510f2621143a3800d02da20e2008c003015a02ac05186531e42000c61b80750fd201cc00c8077005600445c48e2d03f6005c3cd807f001e208c3ea879310d61d1c3b38081047a07ac60d4017800600640158b8903f602ac05180ad0ca601e40168075002613e40ad8f1d1c360fca009c0030156084427c401181ee000a006c45b10dd002e3c2882d0ab61cfa004cea702be165443340038006001c00181c11b22000e001800d1cea000c27780090b66000c0e18177008a002429f800d0b5a012400580a1092e10e427885bb09da023c04d80b50cba184c00880c1007100461a5808d1abe35741e7837b0331002e00181c302ee148400684b3010a32a437d809b012600e401980cf0212106c1bd8071062d002600680030b5a00242578133027e0274044804d019a03f2004c003038605dc005853f0ada00440bb800303860024050800b008a17fc29f8393001a16c418b851b04ca00e42a783f70c4500460bb800303860024050800b0a7e01141c9800d009215f42b2802313aa0dec0a9807b0071002600181c3001a01bc2d6857d01f2275437c4003801a004c2d6800902663ddc2a089d5000600440a981770a7e00e46b180a11202251c01740138012000c6b18011001a16b400985210aee005c067880503ee05dc48080a10a7e0124250841f1e5200d4279839b01363dbc21d855c802f004c2bb80090006358c008837b0a7a05dc48080a10a7e01242508017001e00e42cc828d004e3b84017c4f30135005e1c1838b01e1004e2b080090266000c6b18011001a15f47bb8dd502ee13dc27985b51e522404050853f0072018c04d84a108320df40f781f70a7a10ec5d88403006a1ac41c88d851c1a3dba008cd9b00130044290800d0b5a00bc2a0883303ee27540bb8013000614fc13f8009007e005c061821d0b6610b200bc833002e12e201fc05f09720242017c177002624040088003001a15dc29f802f007e00e4216804f014212e44b0404f819e139c087819a807f003400880130b5a15dc017880503ee033c0bb89010a7e012420f80a5008a000c04a84e901a21d4c50f8435079e02fc0de8931097203fc04d82ed006900be0bb8013002215dc052800d000614f40178129084212e2017c5ad0a7a09dc2bb8521012a13a41a883830716199402c81c70972109c0c9828501fe1144269868b1191004e6e7801182ee0034001801100460dec0098d47001601142ff85ad03c614fc0528393005e10446c180a0805f240429f80390832012421685651a31008e2d685490a8207dc0ad40138c1200460bb8003001a00444808045001614fc052857d0726375401c84110832172c1d084b91a2d0046006800300220ffc009815505f9004e0678f2a802305dc00680030a7a38b42d6805505fa04bc1ff84f8800b106412e4003800616cc001800502663ddc00685ad09ee16d41468e2f063e02d400880230a8e390c0fb80130b6a038c0d185170b623ebc7308406804716b401181ef0b0a2bba011c153002713cc2754011887e004c7904005800616cc0018005001a008c017852703de0b2c0678aef0a3a0042011c00302ee38b4022853f014a001400585b50bfe0e4c05084b912020034105802300a2158401f803908320b7201fc5b50416162c0e985b101c632240ef831f1f5d008e21c837b02a6202402d86b1023e00fa002c003001a00140b08eeb0a4207bc0fb8068800b05dc0018e2d014a14fc0228901001a16b40058393000a00cc29381ef13aa0b2c0678fc70746003c01184650b823194666809b05ae04d2002c177000600340e9865d0b6a38b400580a50a7e0114480820b0b16001401c84190b620c5c30885951dde1c6c36b85db1ded00161c38004808b3cec79f400589ca038c0ef400380060b2c00689d502ee001402280f30af9011616589d503de149c2d6857900aa0bec242860a800b000c16586830009008e01184b8800b000c00689d50afa182c006800313aa033c002802315dd00160068003019e0b2c293802f0b5a3f1c37f85c68007000c2908177001a013c09980051e122404022842d00c2014c2188ca91dda0e6c0634061807214fc059805b8a0a0332022cf09026604841c4854b0a3204ea002c00d009e000c2908177096212b4480853f0092107c0308039085a16641468f290cba01140028f170c6a016c0be4005800a020c79c406182ee013c2588901009214fc20f84ad0926000c290800d142e3ca41eb8035090e13cc0ee83a70896026c1e78561017629cc21d8f16809f000c2908177001a013c0308f09120214fc052808b007210b4093809f01672584050cf391e2d027e28c8f090261026e04f8f6681173c2429085ad142e024408c85410116))) (q (q (ReplayFast.packedGroup 6 0x8440bb8038800f0014003835b007213cc005ce2d0046124c00280390c1213b40348003002e002c008c01100ea257a008c561083e0d0c14c89dd13be15e441d89e48017001401c86090046124c276806900130c0c183896f12f625c420f883b0af225da003c005057a0d6c01c4001800203640054001887e002c0008021003a13cc012801b0006009c2568011000e0022012c1db0a620092004c027000a0b4c00480770be10046256801b0006002c01085a3087e34840328c37002100762db800a8003002c2db80030016008401380010f56006c2d18005087e12b4395804b00ca001c16940018a5214c425680b90002143200dc00b00060084002801d00360b4c21f8096804f001403140219ac60ca4005401180620042005cdab0842002c01384f309ee1c4c1b984230bc61aaa005c027000a000c21f80990b5a188400582751f5e076c010811302060b4c0088ec700f900866ef843f03b612b4002804b0a6e1eac169802f005211640a6400b895a18642d6802105420324005804a8043186401e8073095a000c21f806d0c2e09c404381db002204b4081814c802312b421f803500c21ca2004c12d01d200d41f680210001001e070850d01c9001602b80070c1600140a382e3000e182c0028609096236fc020853d006500160018009035e001c3048011000a04447a04011858e04040a582e100a23492002c0070c1612c46e783a1078a020400880050c12158424982bd00f200dc1bd853d1aca061c14880d70556045c02a82e3078208e40218343083623f2021c0f5078a02bc0b1817b08ba087c35885991a7e297c4f68d29147500de1e28a4f0556061c03f842d0e8210d4065812309f20bb41574011801206bc6d0810d00f60212004c011000e002430583c51b42020403d8f1f0962182403c8dcf1bf614f40fa83a1085a020a008c079002d002603c8017000e182c30484b100f2000c0408043006e01146b282e3022205140808011049e10d421680d70476002405480cb00d6036c1ec8251006a0d7c0f34045806e010c003860b00060204258860900f2373c1d08053000e182c2588dcf0742182429a81f903e200dc02183c50006020403c8045000e365c30584b100f2052c1278c6b00020024163844e80a70f14527853505b6020c2f88741047606d413d40458e06385c33640378086001c30584b1028e0b8c6df80410067028c05480a709f2001c30584b10c12004403c8dcf0a6a00dc01985bc8087001c305860900f2011434681471c12381c0218d970152373c29e850b0b7a0b84162805a808b011400380030102182429e818a808b001c3058145000e182429e82e2800b000c03c83c5000a014c03c80070c1612c41e280050556373c1d08081008a022451189e900b20a4c6698221176a052403d8cb103622272044cdcf078a0aac02284b10112022c1c983071525022e6e783c5011502261e2808903fe022e1838aa88113334c1188ba702860ba202cca2707262862002c0070c1601e402283c50c12158425882bd00b22a8c5438a93022e373c53c8005155101660408079008a045c0fa85ad149e10b413b83c1060e0164511408585be052c1638c6a80f7001c33e82c7021a366430581490d1a01ea040c081000d020e155866c810308fc304407f8cda005a03dc197031e137405b40799c5a001a026c003009a286a027c007009d01de294814e80eb000c6c04051835a0142012c5a3004900ce01983de80e317fc2b68cdc80df000c62c406b8b4235d4065876280d3000c7ca89e3061a2562031cfd1052d00c6018812d073e380a030c2d3022a0fa4238400f8b4a38cc007405f8006017c1a2401f860626ea007ce2d004e003c030801f06ad003e27780ab1c5a001c01580a30032007c00781fb1c5600e2030c4f105a1017e1818a2c803f073400f40238006008a00fc0270af612dc306400f82c216c4204807f001e011c435882310a2007c422405b8a4617bc16386ec80b310642314055822e16b40fa870a80a7240c183891c8047182c0114051891a3e7a027c1790071004e00989c2808f013c0238aaa809f0f144e38003060628a2023c003008d0136188895480930c0c18589b2802f005c02483c50eea05da024c0170606000c3cf8176802f005c0248003061a0c0c4ec404992d6000c183894e802f000c02280af0892005c4fe89d9009201ac304804d13de158410188f4809b000c4fa80450b5a293c08b81f504ee10b44f68f91046a0132024c003002e11240e189fc802f0c1c001844914de01140248a67002e24342d68a4f022e07d452f842d1f2208d413b804d883a0f0200bc003089229bc02684b514c217d400b8dcf14d1005e2b38257015e005c0f988a91b3205aa026c0030892182c5374049800611240e18a6e808b011400189fa808b0114181898c808b0f145368003060e27ea01fc00313fa0c0c4c7403980063b6a01bc1b5036500be0ec80ea804f000c011c0071db5008672085ed006d005e1a081f280270c0c51240118aaa0e82005cd630f8e3862004c74104f5000e0048003015a001c3048c371c5a15e42de4009801200440018d9b0015004600480030022070c00540118012000c0088e2d0015004600480030016373c001802d0012002c1ce80ad0156028c03c80750ca6182c30484f9062a004475184dd182a1352008c003005a) (ReplayFast.packedGroup 3 0xc7e98e77002616cc058825f00160014007849b007d003e0078003000a005c037830b088a0c444a7895b08f6255a00bc005008e00fc008843d1b3e1b0c2d886df00be146c03840118006007c51040099c5a006400286090c16124c15e84b1038601a400b80030012004200cc60b000e070c25881b909f1005600189d7060625a2005c0490099001e00584f3000e05da005c4f3003600140058038800f001c2768003005200b40558137073a005401181d1028a037a00ac0a300323544056800300560824389802d0052006c0038005037e00547e9811d00ce005c2b4838f00ba0604397876b01f61e9a00dc005057a)) (q (ReplayFast.packedGroup 2 0xe4007835b1a9e001400480390026001c001801100163acc0278015000205dc65387471072003401d401380160014004803901a60d6a007c005001239dc01c4003800a002401c800306160c443b58176801700140048039000e000c2d98fd30162097c0058e77002601bc24e800e802700140048039000e) (ReplayFast.packedGroup 0 0x280070012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23237 : (runProg 6 (evenMask 217) (s23237,get4 s23237 0) p23237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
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
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h46 h64 h76 h84 h94 h95 h100 h114 h123 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u119 := (R (R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127) u128 128)
  have u111 := (R (R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127) u128 128)
  have u103 := (R u119 (R u111 (R u71 Z2023 71) 111) 119)
  have u47 := (R u111 Z2401 111)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s23237 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4480 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z943,Z5455,Z943,Z943⟩,⟨Z1968,(R Z6923 u95 95),Z1968,Z1968⟩,(R u57 Z3033 57)⟩,⟨⟨Z267,Z4939,Z267,Z267⟩,⟨(R u7 Z1143 7),Z5610,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u111 Z2216 111),Z7273,(R u111 Z2216 111),(R u111 Z2216 111)⟩,Z3593⟩,⟨⟨(R u76 Z469 76),Z5218,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u28 Z1395 28),Z5759,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z7725,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3839⟩,⟨⟨(R Z676 u46 46),(R Z5353 u100 100),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1743,Z6759,Z1743,Z1743⟩,(R Z2740 u55 55),Z4284⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4546,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u28 (R u20 Z978 20) 28),Z5486,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨Z2052,Z6963,Z2052,Z2052⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z317 7),Z4966,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1222,Z5634,Z1222,Z1222⟩,⟨Z2253,Z7372,Z2253,Z2253⟩,Z3653⟩,⟨⟨(R Z514 u12 12),(R Z5247 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1472,Z5830,Z1472,Z1472⟩,(R u121 (R u114 Z2535 114) 121),Z3878⟩,⟨⟨(R u7 Z719 7),Z5375,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1816 u100 100) u103 103),Z6804,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,(R u126 Z2806 126),Z4326⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4610,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1051,(R Z5525 u100 100),Z1051,Z1051⟩,⟨(R u121 Z2115 121),Z7060,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3386⟩,⟨⟨(R u7 Z342 7),(R Z4999 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1265 121),(R Z5669 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2319 u46 46) u47 47),Z7497,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3719⟩,⟨⟨(R u76 Z579 76),Z5296,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u62 Z1520 62),Z6245,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R (R u114 Z2607 114) u122 122),Z4108⟩,⟨⟨(R u76 Z797 76),Z5400,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1833,(R Z6851 u95 95),Z1833,Z1833⟩,(R (R Z2899 u55 55) u64 64),Z4362⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4698,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1101,(R Z5588 u100 100),Z1101,Z1101⟩,⟨Z2167,Z7147,Z2167,Z2167⟩,Z3503⟩,⟨⟨(R u65 Z415 65),Z5198,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5703 u100 100),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u126 Z2388 126),Z7606,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3786⟩,⟨⟨Z631,Z5325,Z631,Z631⟩,⟨(R u1 Z1663 1),Z6683,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2666,Z4240⟩,⟨⟨(R u65 Z853 65),Z5435,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1919 u103 103),Z6889,(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R u57 Z2940 57),Z4432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4494 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z964 u84 84),Z5460,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1973,Z6927,Z1973,Z1973⟩,(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z287,Z4943,Z287,Z287⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5615,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u111 Z2222 111),Z7299,(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3609⟩,⟨⟨Z476,(R Z5223 u100 100),Z476,Z476⟩,⟨(R u28 Z1401 28),Z5781,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u111 Z2482 111),(R Z7783 u95 95),(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3859⟩,⟨⟨Z691,(R Z5358 u100 100),Z691,Z691⟩,⟨Z1756,(R Z6770 u95 95),Z1756,Z1756⟩,(R u119 Z2757 119),Z4298⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4560,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z982 20),Z5501,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2072,Z6976,Z2072,Z2072⟩,Z3326⟩,⟨⟨(R u71 Z321 71),(R Z4979 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1229 u84 84),Z5644,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2269,Z7388,Z2269,Z2269⟩,Z3677⟩,⟨⟨Z519,Z5258,Z519,Z519⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z5850,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,(R u121 Z2544 121),Z4056⟩,⟨⟨(R u71 Z742 71),Z5380,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1821,Z6813,Z1821,Z1821⟩,(R u126 Z2813 126),Z4334⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4632,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1064,(R Z5530 u100 100),Z1064,Z1064⟩,⟨(R u121 Z2123 121),Z7064,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3425⟩,⟨⟨(R u71 Z363 71),Z5026,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1274 121),(R Z5676 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2328,Z7518,Z2328,Z2328⟩,Z3735⟩,⟨⟨(R u76 Z590 76),Z5310,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1579 u63 63),Z6429,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R (R u114 Z2612 114) u122 122),Z4192⟩,⟨⟨(R u76 Z801 76),Z5412,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1837,Z6861,Z1837,Z1837⟩,(R Z2904 u64 64),(R Z4376 u100 100)⟩⟩,⟨⟨⟨Z194,Z4714,Z194,Z194⟩,⟨Z1114,(R Z5593 u100 100),Z1114,Z1114⟩,⟨Z2177,Z7173,Z2177,Z2177⟩,Z3528⟩,⟨⟨(R u65 Z424 65),Z5203,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1346 28),Z5722,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u126 Z2394 126),Z7616,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3803⟩,⟨⟨Z646,Z5338,Z646,Z646⟩,⟨(R u65 Z1692 65),Z6718,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2674,Z4254⟩,⟨⟨Z864,Z5440,Z864,Z864⟩,⟨(R Z1923 u103 103),Z6894,(R Z1923 u103 103),(R Z1923 u103 103)⟩,(R u57 Z2948 57),Z4452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4506 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z969,Z5466,Z969,Z969⟩,⟨(R u7 Z1981 7),(R Z6937 u95 95),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z291,Z4949,Z291,Z291⟩,⟨Z1182,Z5621,Z1182,Z1182⟩,⟨(R Z2239 u123 123),Z7303,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3614⟩,⟨⟨(R u76 Z480 76),Z5237,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 (R u20 Z1409 20) 28),Z5794,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨(R u111 Z2489 111),Z7808,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3863⟩,⟨⟨(R Z701 u94 94),Z5364,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1765,Z6785,Z1765,Z1765⟩,Z2772,Z4306⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4576,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 (R u20 Z987 20) 28),(R Z5509 u100 100),(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨(R (R Z2079 u100 100) u103 103),Z6987,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,Z3351⟩,⟨⟨(R u71 Z328 71),Z4986,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1233 u84 84),Z5650,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u76 Z2278 76),Z7437,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3707⟩,⟨⟨(R u76 Z526 76),Z5265,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u62 Z1507 62),Z6051,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u121 Z2551 121),Z4068⟩,⟨⟨Z774,Z5387,Z774,Z774⟩,⟨Z1825,Z6824,Z1825,Z1825⟩,(R u127 (R u119 Z2853 119) 127),Z4342⟩⟩,⟨⟨⟨Z87,Z4644,Z87,Z87⟩,⟨Z1073,Z5557,Z1073,Z1073⟩,⟨Z2131,Z7074,Z2131,Z2131⟩,Z3447⟩,⟨⟨(R u71 Z367 71),Z5049,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1280 121),(R Z5683 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2336 111),Z7576,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3756⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5316,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1614,Z6513,Z1614,Z1614⟩,(R Z2635 u55 55),Z4204⟩,⟨⟨Z808,Z5423,Z808,Z808⟩,⟨Z1879,Z6874,Z1879,Z1879⟩,Z2916,Z4408⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4921,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u94 94),Z5599,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2186 u122 122),Z7222,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3563⟩,⟨⟨(R u65 Z431 65),Z5208,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,Z5736,Z1358,Z1358⟩,⟨(R u127 (R u111 Z2437 111) 127),Z7639,(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩,Z3827⟩,⟨⟨Z651,Z5343,Z651,Z651⟩,⟨(R u65 Z1700 65),Z6735,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u20 Z2684 20),Z4264⟩,⟨⟨(R u114 Z899 114),(R Z5445 u100 100),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1937,Z6899,Z1937,Z1937⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4524,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z974 20),Z5478,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2041,Z6941,Z2041,Z2041⟩,(R u62 Z3183 62)⟩,⟨⟨Z295,Z4959,Z295,Z295⟩,⟨(R u20 Z1200 20),Z5627,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2245,Z7337,Z2245,Z2245⟩,Z3642⟩,⟨⟨Z485,Z5242,Z485,Z485⟩,⟨Z1461,Z5811,Z1461,Z1461⟩,⟨Z2507,Z7825,Z2507,Z2507⟩,Z3874⟩,⟨⟨Z705,Z5369,Z705,Z705⟩,⟨Z1791,Z6795,Z1791,Z1791⟩,(R u62 Z2786 62),Z4318⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4584,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,Z5519,Z1023,Z1023⟩,⟨(R u57 Z2086 57),Z7041,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3372⟩,⟨⟨(R u7 Z336 7),(R Z4991 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1242 57),(R Z5663 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2289 u100 100),Z7489,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3713⟩,⟨⟨(R u76 Z573 76),Z5282,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u62 Z1515 62),Z6087,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u114 Z2598 114),Z4080⟩,⟨⟨(R u76 Z790 76),Z5394,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1829,Z6835,Z1829,Z1829⟩,(R u127 (R u119 Z2866 119) 127),Z4354⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4662,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,Z5579,Z1079,Z1079⟩,⟨Z2160,Z7100,Z2160,Z2160⟩,Z3458⟩,⟨⟨Z386,Z5194,Z386,Z386⟩,⟨Z1313,(R Z5690 u100 100),Z1313,Z1313⟩,⟨(R u126 Z2380 126),Z7586,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3761⟩,⟨⟨Z609,Z5320,Z609,Z609⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z6635,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,Z2649,Z4216⟩,⟨⟨(R u65 Z845 65),(R Z5431 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1902,Z6885,Z1902,Z1902⟩,(R u57 Z2935 57),(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4925 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,Z5605,Z1129,Z1129⟩,⟨Z2198,(R Z7258 u95 95),Z2198,Z2198⟩,Z3575⟩,⟨⟨Z450,Z5212,Z450,Z450⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),Z5750,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩,⟨(R u111 (R Z2449 u103 103) 111),Z7707,(R u111 (R Z2449 u103 103) 111),(R u111 (R Z2449 u103 103) 111)⟩,Z3831⟩,⟨⟨Z655,Z5348,Z655,Z655⟩,⟨Z1706,Z6750,Z1706,Z1706⟩,(R u114 Z2694 114),Z4274⟩,⟨⟨(R u114 Z910 114),(R Z5450 u100 100),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1957,Z6912,Z1957,Z1957⟩,(R u57 Z3020 57),(R Z4472 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4484 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z954,Z5456,Z954,Z954⟩,⟨Z1969,Z6924,Z1969,Z1969⟩,(R u57 Z3034 57)⟩,⟨⟨Z270,(R Z4940 u100 100),Z270,Z270⟩,⟨(R u7 Z1146 7),Z5612,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2217,Z7294,Z2217,Z2217⟩,Z3594⟩,⟨⟨(R u76 Z470 76),Z5219,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 (R u20 Z1396 20) 28),Z5764,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z7769 u95 95),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3840⟩,⟨⟨(R Z677 u46 46),(R Z5354 u100 100),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u114 Z1744 114),Z6762,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R Z2741 u55 55),Z4286⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4548,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 (R u20 Z979 20) 28),Z5491,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨Z2053,Z6965,Z2053,Z2053⟩,Z3317⟩,⟨⟨(R u71 Z318 71),(R Z4967 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1223,Z5635,Z1223,Z1223⟩,⟨Z2254,Z7379,Z2254,Z2254⟩,Z3661⟩,⟨⟨(R Z515 u12 12),(R Z5248 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1490,Z5833,Z1490,Z1490⟩,(R u121 (R u114 Z2538 114) 121),Z3879⟩,⟨⟨(R u7 Z722 7),Z5377,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1817 u103 103),Z6807,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u126 Z2807 126),Z4328⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4612,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1054,(R Z5527 u100 100),Z1054,Z1054⟩,⟨(R u121 Z2117 121),Z7061,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3388⟩,⟨⟨(R u7 Z343 7),(R Z5000 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1268 121),(R Z5670 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2320 u46 46),Z7499,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3721⟩,⟨⟨(R u76 Z581 76),Z5305,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1554,Z6265,Z1554,Z1554⟩,(R (R u114 Z2608 114) u122 122),Z4112⟩,⟨⟨Z798,Z5401,Z798,Z798⟩,⟨Z1834,Z6856,Z1834,Z1834⟩,(R (R Z2900 u55 55) u64 64),Z4364⟩⟩,⟨⟨⟨Z141,Z4702,Z141,Z141⟩,⟨Z1102,(R Z5589 u100 100),Z1102,Z1102⟩,⟨Z2169,Z7153,Z2169,Z2169⟩,Z3505⟩,⟨⟨(R u65 Z418 65),Z5199,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5705 u100 100),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u126 Z2390 126),Z7607,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3787⟩,⟨⟨Z632,Z5327,Z632,Z632⟩,⟨(R u1 Z1666 1),Z6713,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2671,Z4244⟩,⟨⟨(R u65 Z854 65),Z5436,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1920 u103 103),Z6890,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u57 Z2941 57),Z4440⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4500 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z966 u84 84),Z5461,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1974,Z6928,Z1974,Z1974⟩,(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z288,Z4945,Z288,Z288⟩,⟨(R u71 Z1167 71),Z5617,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u111 Z2226 111),Z7300,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3610⟩,⟨⟨(R u76 Z477 76),Z5233,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 (R u20 Z1403 20) 28),Z5784,(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨(R u111 Z2484 111),Z7798,(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3860⟩,⟨⟨Z693,(R Z5359 u100 100),Z693,Z693⟩,⟨(R u114 Z1757 114),Z6775,(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R u119 Z2758 119),Z4300⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4562,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z983 20),Z5503,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2076,Z6977,Z2076,Z2076⟩,Z3335⟩,⟨⟨(R u71 Z324 71),Z4981,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1230 u84 84),Z5645,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2271,Z7393,Z2271,Z2271⟩,Z3689⟩,⟨⟨(R u76 Z522 76),Z5260,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5866,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u121 Z2547 121),Z4060⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z5383,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1822,Z6814,Z1822,Z1822⟩,(R u126 (R u114 Z2815 114) 126),Z4336⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4636,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1067,Z5540,Z1067,Z1067⟩,⟨(R u121 Z2125 121),Z7069,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3427⟩,⟨⟨(R u71 Z364 71),Z5027,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1276 121),(R Z5677 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2330,Z7520,Z2330,Z2330⟩,Z3737⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5313,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1606,Z6431,Z1606,Z1606⟩,Z2613,Z4196⟩,⟨⟨(R u76 Z802 76),Z5413,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1838,Z6864,Z1838,Z1838⟩,(R u119 Z2910 119),Z4380⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4716,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1115,(R Z5594 u100 100),Z1115,Z1115⟩,⟨Z2180,Z7176,Z2180,Z2180⟩,Z3530⟩,⟨⟨(R u65 Z427 65),Z5204,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1347 28),Z5728,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2396,Z7623,Z2396,Z2396⟩,Z3805⟩,⟨⟨Z647,(R Z5340 u100 100),Z647,Z647⟩,⟨(R u65 Z1694 65),Z6723,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u20 Z2675 20),Z4256⟩,⟨⟨(R u20 Z875 20),Z5441,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1925,Z6895,Z1925,Z1925⟩,(R u121 Z2961 121),Z4456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4508 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z971 20),Z5471,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1984 7),Z6938,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z292,Z4950,Z292,Z292⟩,⟨(R u20 Z1193 20),Z5622,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2242,Z7320,Z2242,Z2242⟩,Z3615⟩,⟨⟨(R u76 Z481 76),Z5238,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 (R u20 Z1412 20) 28),Z5800,(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,⟨Z2493,Z7810,Z2493,Z2493⟩,Z3866⟩,⟨⟨(R Z702 u94 94),Z5365,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1773,Z6786,Z1773,Z1773⟩,(R u62 Z2774 62),Z4308⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4578,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 (R u20 Z988 20) 28),Z5511,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨(R Z2080 u103 103),Z6990,(R Z2080 u103 103),(R Z2080 u103 103)⟩,Z3353⟩,⟨⟨(R u71 Z330 71),Z4987,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1234 u84 84),(R Z5653 u100 100),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u76 Z2281 76),Z7461,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3708⟩,⟨⟨(R u76 Z529 76),Z5266,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 Z1509 62),Z6053,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u114 Z2589 114),Z4072⟩,⟨⟨(R Z779 u12 12),Z5388,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1826,Z6831,Z1826,Z1826⟩,(R u127 (R u119 Z2856 119) 127),Z4344⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4654,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1074,Z5562,Z1074,Z1074⟩,⟨Z2136,Z7075,Z2136,Z2136⟩,Z3451⟩,⟨⟨(R u71 Z368 71),Z5052,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1282,(R Z5684 u100 100),Z1282,Z1282⟩,⟨Z2339,Z7581,Z2339,Z2339⟩,Z3758⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5317,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u28 Z1623 28),Z6515,(R u28 Z1623 28),(R u28 Z1623 28)⟩,Z2643,(R Z4206 u100 100)⟩,⟨⟨(R u1 Z823 1),Z5424,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1885,Z6876,Z1885,Z1885⟩,Z2917,Z4414⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4922,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1126 u94 94),Z5601,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2187 u122 122),Z7232,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3566⟩,⟨⟨Z436,Z5209,Z436,Z436⟩,⟨Z1367,Z5745,Z1367,Z1367⟩,⟨(R u127 (R u111 Z2439 111) 127),Z7669,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,Z3828⟩,⟨⟨Z652,Z5344,Z652,Z652⟩,⟨(R u65 Z1701 65),Z6740,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u20 Z2685 20),(R Z4266 u100 100)⟩,⟨⟨Z907,(R Z5446 u100 100),Z907,Z907⟩,⟨(R Z1945 u46 46),Z6901,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u62 (R u57 Z2966 57) 62),Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4528,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 (R u20 Z975 20) 28),Z5479,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨Z2042,Z6947,Z2042,Z2042⟩,(R u62 Z3192 62)⟩,⟨⟨Z296,Z4962,Z296,Z296⟩,⟨Z1210,Z5628,Z1210,Z1210⟩,⟨Z2247,Z7339,Z2247,Z2247⟩,Z3645⟩,⟨⟨Z486,Z5243,Z486,Z486⟩,⟨Z1469,Z5814,Z1469,Z1469⟩,⟨(R u57 Z2518 57),Z7828,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3875⟩,⟨⟨(R u7 Z710 7),Z5370,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1805,Z6799,Z1805,Z1805⟩,(R u62 Z2787 62),Z4320⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4592,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1028,(R Z5521 u100 100),Z1028,Z1028⟩,⟨(R u57 Z2089 57),Z7055,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3382⟩,⟨⟨(R u7 Z339 7),(R Z4994 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1248 57),(R Z5664 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2295,Z7490,Z2295,Z2295⟩,Z3715⟩,⟨⟨(R u76 Z574 76),Z5288,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u62 Z1516 62),Z6151,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u114 Z2599 114),Z4084⟩,⟨⟨Z794,Z5395,Z794,Z794⟩,⟨Z1830,Z6837,Z1830,Z1830⟩,(R u127 (R u119 Z2869 119) 127),Z4356⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4664,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,Z5582,Z1082,Z1082⟩,⟨(R Z2161 u46 46),Z7114,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3469⟩,⟨⟨Z387,Z5195,Z387,Z387⟩,⟨Z1322,(R Z5691 u100 100),Z1322,Z1322⟩,⟨(R u126 Z2382 126),(R Z7598 u95 95),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3762⟩,⟨⟨Z625,Z5322,Z625,Z625⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z6659,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,(R u119 Z2652 119),Z4220⟩,⟨⟨(R u65 Z847 65),Z5432,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1903,Z6886,Z1903,Z1903⟩,(R u57 Z2936 57),(R Z4423 u100 100)⟩⟩,⟨⟨⟨Z247,Z4935,Z247,Z247⟩,⟨(R u7 Z1132 7),Z5606,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2210 u47 47),(R Z7260 u95 95),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3586⟩,⟨⟨Z459,Z5213,Z459,Z459⟩,⟨(R (R Z1391 u92 92) u123 123),Z5753,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨Z2454,Z7713,Z2454,Z2454⟩,Z3833⟩,⟨⟨Z657,Z5349,Z657,Z657⟩,⟨Z1712,Z6751,Z1712,Z1712⟩,(R u114 Z2703 114),Z4276⟩,⟨⟨(R Z911 u84 84),(R Z5451 u100 100),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1961,Z6917,Z1961,Z1961⟩,(R u57 Z3021 57),(R Z4474 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4486 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z958,Z5457,Z958,Z958⟩,⟨Z1971,Z6925,Z1971,Z1971⟩,Z3071⟩,⟨⟨Z284,Z4941,Z284,Z284⟩,⟨(R u71 Z1158 71),Z5613,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2219,Z7295,Z2219,Z2219⟩,Z3595⟩,⟨⟨Z472,Z5220,Z472,Z472⟩,⟨(R u28 Z1398 28),Z5766,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7771 u95 95),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3854⟩,⟨⟨(R Z678 u46 46),(R Z5355 u100 100),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u114 Z1746 114),Z6764,(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R Z2743 u55 55),Z4288⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4554,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z980 20),Z5492,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2070,Z6971,Z2070,Z2070⟩,Z3319⟩,⟨⟨(R u71 Z319 71),Z4976,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1224,Z5636,Z1224,Z1224⟩,⟨Z2256,Z7383,Z2256,Z2256⟩,Z3674⟩,⟨⟨(R Z517 u12 12),(R Z5250 u100 100),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z5835,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,(R u121 (R u114 Z2541 114) 121),Z3881⟩,⟨⟨(R u71 Z736 71),Z5378,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1819,Z6810,Z1819,Z1819⟩,(R u126 (R u114 Z2809 114) 126),Z4330⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4616,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1056,(R Z5528 u100 100),Z1056,Z1056⟩,⟨(R u121 Z2119 121),Z7062,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3390⟩,⟨⟨(R u71 Z361 71),Z5010,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1270 121),(R Z5672 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u111 Z2323 111),Z7505,(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3722⟩,⟨⟨(R u76 Z585 76),Z5307,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1574,Z6307,Z1574,Z1574⟩,(R (R u114 Z2610 114) u122 122),Z4114⟩,⟨⟨Z799,Z5409,Z799,Z799⟩,⟨Z1835,Z6858,Z1835,Z1835⟩,(R (R Z2902 u55 55) u64 64),Z4372⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4704,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1103,(R Z5590 u100 100),Z1103,Z1103⟩,⟨Z2171,Z7154,Z2171,Z2171⟩,Z3524⟩,⟨⟨(R u65 Z421 65),Z5200,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,Z5713,Z1341,Z1341⟩,⟨(R u126 Z2391 126),Z7612,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3789⟩,⟨⟨Z635,Z5336,Z635,Z635⟩,⟨(R u1 Z1672 1),Z6715,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2672,Z4246⟩,⟨⟨(R u65 Z856 65),Z5438,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1921 u103 103),(R Z6892 u95 95),(R Z1921 u103 103),(R Z1921 u103 103)⟩,(R u57 Z2943 57),Z4442⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4502 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z967 u84 84),Z5462,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1975,Z6933,Z1975,Z1975⟩,(R (R (R Z3121 u92 92) u122 122) u123 123)⟩,⟨⟨Z289,Z4947,Z289,Z289⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5618,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u111 Z2228 111),Z7301,(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3611⟩,⟨⟨(R u76 Z478 76),(R Z5235 u100 100),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 (R u20 Z1405 20) 28),Z5786,(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,⟨(R u111 Z2485 111),Z7799,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3861⟩,⟨⟨Z696,(R Z5360 u100 100),Z696,Z696⟩,⟨(R u114 Z1758 114),Z6779,(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R u119 Z2761 119),Z4302⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4564,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u28 (R u20 Z984 20) 28),Z5504,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨(R (R Z2077 u100 100) u103 103),Z6978,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,Z3337⟩,⟨⟨(R u71 Z325 71),Z4982,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1231 u84 84),Z5647,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u76 Z2272 76),Z7398,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3691⟩,⟨⟨(R u76 Z523 76),Z5261,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1499 u95 95) u125 125),Z5869,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R u121 Z2548 121),Z4062⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z5385,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1823,Z6816,Z1823,Z1823⟩,(R u126 (R u114 Z2816 114) 126),Z4338⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4640,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1070,Z5549,Z1070,Z1070⟩,⟨(R u121 Z2126 121),Z7070,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3428⟩,⟨⟨(R u71 Z365 71),Z5034,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1277 121),(R Z5678 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u111 Z2332 111),Z7548,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3738⟩,⟨⟨(R u76 Z594 76),Z5314,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u28 Z1611 28),Z6469,(R u28 Z1611 28),(R u28 Z1611 28)⟩,Z2623,Z4200⟩,⟨⟨(R u76 Z803 76),Z5415,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1839,Z6865,Z1839,Z1839⟩,(R u119 Z2911 119),Z4392⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4722,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,(R Z5595 u100 100),Z1121,Z1121⟩,⟨(R Z2183 u122 122),Z7190,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3531⟩,⟨⟨(R u65 Z428 65),Z5205,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1348 28),Z5730,(R u28 Z1348 28),(R u28 Z1348 28)⟩,⟨(R u127 (R u111 Z2430 111) 127),Z7625,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,Z3806⟩,⟨⟨Z649,Z5341,Z649,Z649⟩,⟨(R u65 Z1695 65),Z6732,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u20 Z2676 20),Z4260⟩,⟨⟨Z895,(R Z5443 u100 100),Z895,Z895⟩,⟨Z1928,Z6896,Z1928,Z1928⟩,(R u121 Z2962 121),Z4458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4516,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 (R u20 Z972 20) 28),Z5476,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R u7 Z1990 7),Z6939,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z293,Z4952,Z293,Z293⟩,⟨(R u20 Z1195 20),Z5623,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2243,Z7328,Z2243,Z2243⟩,Z3620⟩,⟨⟨(R u76 Z482 76),Z5239,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 (R Z1417 u12 12) 28),Z5808,(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨Z2495,Z7813,Z2495,Z2495⟩,Z3868⟩,⟨⟨(R Z703 u94 94),Z5366,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1787,Z6788,Z1787,Z1787⟩,(R u62 Z2780 62),Z4314⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4580,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z989 20),Z5513,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R Z2081 u100 100) u103 103),Z7023,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,Z3355⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4988,(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1235,(R Z5654 u100 100),Z1235,Z1235⟩,⟨(R u76 Z2284 76),Z7463,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3710⟩,⟨⟨Z535,Z5273,Z535,Z535⟩,⟨(R u62 Z1510 62),Z6057,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u114 Z2590 114),(R Z4074 u100 100)⟩,⟨⟨(R Z783 u12 12),Z5390,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1827,Z6832,Z1827,Z1827⟩,(R u127 (R u119 Z2860 119) 127),Z4350⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4656,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1075,Z5564,Z1075,Z1075⟩,⟨(R Z2157 u46 46),Z7076,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3454⟩,⟨⟨(R u71 Z369 71),Z5054,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u28 Z1291 28),(R Z5685 u100 100),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2346 u125 125),Z7582,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3759⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5318,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R Z1630 u64 64),Z6525,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u119 Z2645 119),(R Z4208 u100 100)⟩,⟨⟨(R u65 Z840 65),Z5427,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1888,Z6879,Z1888,Z1888⟩,Z2923,Z4416⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4923,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1127 u94 94),Z5603,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2188 u122 122),Z7233,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3569⟩,⟨⟨Z440,(R Z5210 u100 100),Z440,Z440⟩,⟨Z1381,Z5747,Z1381,Z1381⟩,⟨(R u127 (R u111 Z2443 111) 127),Z7674,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,Z3829⟩,⟨⟨Z653,Z5345,Z653,Z653⟩,⟨(R u65 Z1703 65),Z6741,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u20 Z2686 20),(R Z4268 u100 100)⟩,⟨⟨(R u114 Z908 114),(R Z5447 u100 100),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R Z1949 u46 46),Z6905,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4469 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4540,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z976 20),Z5481,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2044,Z6952,Z2044,Z2044⟩,(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩,⟨⟨Z297,Z4963,Z297,Z297⟩,⟨Z1212,Z5630,Z1212,Z1212⟩,⟨Z2248,Z7341,Z2248,Z2248⟩,Z3647⟩,⟨⟨Z491,Z5244,Z491,Z491⟩,⟨Z1470,Z5819,Z1470,Z1470⟩,⟨(R u57 Z2521 57),Z7844,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3876⟩,⟨⟨(R u7 Z713 7),Z5371,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6801,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u62 Z2792 62),(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4594,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,(R Z5523 u100 100),Z1032,Z1032⟩,⟨(R u57 Z2095 57),Z7056,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3384⟩,⟨⟨(R u7 Z340 7),(R Z4995 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1253 57),(R Z5665 u100 100),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2316 u46 46) u47 47),Z7494,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3716⟩,⟨⟨(R u76 Z576 76),Z5290,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u62 Z1518 62),Z6155,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R u114 Z2602 114),Z4092⟩,⟨⟨(R u76 Z795 76),Z5398,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1831,(R Z6848 u95 95),Z1831,Z1831⟩,(R u119 (R Z2874 u103 103) 119),Z4358⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4666,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1098,Z5584,Z1098,Z1098⟩,⟨(R Z2162 u46 46),Z7123,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3471⟩,⟨⟨(R u1 Z389 1),(R Z5196 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5699 u100 100),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u126 Z2384 126),(R Z7600 u95 95),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3763⟩,⟨⟨Z628,Z5323,Z628,Z628⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z6673,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,(R u119 Z2658 119),Z4224⟩,⟨⟨(R u65 Z849 65),Z5433,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1905,Z6887,Z1905,Z1905⟩,(R u57 Z2938 57),(R Z4424 u100 100)⟩⟩,⟨⟨⟨Z261,Z4937,Z261,Z261⟩,⟨(R u7 Z1135 7),Z5608,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2212 u47 47),Z7265,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3589⟩,⟨⟨Z460,Z5214,Z460,Z460⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z5754,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩,⟨Z2472,Z7714,Z2472,Z2472⟩,Z3835⟩,⟨⟨Z663,Z5350,Z663,Z663⟩,⟨Z1723,Z6756,Z1723,Z1723⟩,(R (R Z2717 u84 84) u100 100),Z4278⟩,⟨⟨Z917,(R Z5452 u100 100),Z917,Z917⟩,⟨Z1963,Z6919,Z1963,Z1963⟩,(R u57 Z3022 57),(R Z4476 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4488 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z961,Z5459,Z961,Z961⟩,⟨Z1972,Z6926,Z1972,Z1972⟩,(R Z3092 u64 64)⟩,⟨⟨Z285,Z4942,Z285,Z285⟩,⟨(R u71 Z1161 71),Z5614,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u111 Z2220 111),(R Z7298 u95 95),(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3596⟩,⟨⟨Z473,Z5222,Z473,Z473⟩,⟨(R u28 (R u20 Z1399 20) 28),Z5772,(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,⟨(R u111 Z2481 111),(R Z7777 u95 95),(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3858⟩,⟨⟨Z687,(R Z5356 u100 100),Z687,Z687⟩,⟨(R u114 Z1755 114),Z6766,(R u114 Z1755 114),(R u114 Z1755 114)⟩,Z2744,Z4296⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4556,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 (R u20 Z981 20) 28),Z5500,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨Z2071,Z6974,Z2071,Z2071⟩,Z3325⟩,⟨⟨(R u71 Z320 71),Z4977,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1228,Z5643,Z1228,Z1228⟩,⟨Z2259,Z7384,Z2259,Z2259⟩,Z3675⟩,⟨⟨(R Z518 u12 12),(R Z5256 u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z5848,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,(R u121 (R u114 Z2542 114) 121),Z3914⟩,⟨⟨(R u111 (R u71 Z740 71) 111),Z5379,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1820,Z6811,Z1820,Z1820⟩,(R u126 Z2812 126),Z4332⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4624,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1058,(R Z5529 u100 100),Z1058,Z1058⟩,⟨(R u121 Z2121 121),Z7063,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3422⟩,⟨⟨(R u71 Z362 71),Z5019,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1271 121),(R Z5673 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u111 Z2325 111),Z7515,(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3733⟩,⟨⟨(R u76 Z587 76),Z5308,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1578 u63 63),Z6405,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R (R u114 Z2611 114) u122 122),Z4116⟩,⟨⟨Z800,Z5410,Z800,Z800⟩,⟨Z1836,Z6859,Z1836,Z1836⟩,(R (R Z2903 u55 55) u64 64),(R Z4374 u100 100)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4712,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1108,(R Z5591 u100 100),Z1108,Z1108⟩,⟨Z2173,Z7158,Z2173,Z2173⟩,Z3527⟩,⟨⟨(R u65 Z422 65),Z5201,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1342 28),Z5715,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R u126 Z2393 126),Z7613,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3801⟩,⟨⟨Z644,Z5337,Z644,Z644⟩,⟨(R u65 Z1689 65),Z6716,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u20 Z2673 20),Z4248⟩,⟨⟨Z859,Z5439,Z859,Z859⟩,⟨Z1922,Z6893,Z1922,Z1922⟩,(R u57 Z2945 57),Z4444⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4504 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z968 u84 84),Z5464,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1976,Z6934,Z1976,Z1976⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨Z290,Z4948,Z290,Z290⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5620,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u111 Z2233 111),Z7302,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3613⟩,⟨⟨(R u76 Z479 76),Z5236,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1407 28),Z5793,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u111 Z2487 111),Z7801,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3862⟩,⟨⟨(R Z699 u94 94),(R Z5361 u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1760 u100 100),Z6780,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R Z2770 u125 125),Z4304⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4572,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 (R u20 Z985 20) 28),Z5506,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨(R (R Z2078 u100 100) u103 103),Z6985,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,Z3341⟩,⟨⟨(R u71 Z327 71),Z4984,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1232,Z5648,Z1232,Z1232⟩,⟨(R u76 Z2275 76),Z7428,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3696⟩,⟨⟨(R u76 Z525 76),Z5264,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u62 Z1504 62),Z6047,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R u121 Z2550 121),Z4064⟩,⟨⟨Z758,Z5386,Z758,Z758⟩,⟨Z1824,Z6818,Z1824,Z1824⟩,(R u126 Z2818 126),Z4340⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4642,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1072,Z5556,Z1072,Z1072⟩,⟨(R u121 Z2128 121),(R Z7073 u95 95),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3430⟩,⟨⟨(R u71 Z366 71),Z5040,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),(R Z5680 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2334 111),Z7557,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3739⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5315 u100 100),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u28 Z1612 28),Z6507,(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R Z2634 u55 55),Z4202⟩,⟨⟨Z804,Z5418,Z804,Z804⟩,⟨Z1871,Z6867,Z1871,Z1871⟩,(R u119 Z2914 119),Z4396⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4724,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5596 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2185 u122 122),Z7220,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3534⟩,⟨⟨(R u65 Z430 65),Z5206,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1349 28),Z5734,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u127 (R u111 Z2433 111) 127),Z7636,(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,Z3823⟩,⟨⟨Z650,Z5342,Z650,Z650⟩,⟨(R u65 Z1698 65),Z6733,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2683,Z4262⟩,⟨⟨(R u114 Z897 114),(R Z5444 u100 100),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1931,Z6897,Z1931,Z1931⟩,(R u121 Z2963 121),Z4460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4520,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z973 20),Z5477,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2030,Z6940,Z2030,Z2030⟩,(R u62 Z3181 62)⟩,⟨⟨Z294,Z4953,Z294,Z294⟩,⟨Z1197,Z5625,Z1197,Z1197⟩,⟨Z2244,Z7332,Z2244,Z2244⟩,Z3632⟩,⟨⟨Z483,Z5240,Z483,Z483⟩,⟨Z1447,Z5809,Z1447,Z1447⟩,⟨(R Z2506 u128 128),Z7823,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3873⟩,⟨⟨(R Z704 u94 94),Z5368,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1788,Z6793,Z1788,Z1788⟩,(R u62 Z2781 62),Z4316⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4582,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 (R u20 Z990 20) 28),Z5517,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨Z2083,Z7037,Z2083,Z2083⟩,Z3359⟩,⟨⟨Z334,Z4989,Z334,Z334⟩,⟨(R u57 Z1239 57),(R Z5661 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2287 76),Z7469,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3712⟩,⟨⟨Z545,Z5275,Z545,Z545⟩,⟨(R u62 Z1513 62),Z6083,(R u62 Z1513 62),(R u62 Z1513 62)⟩,(R u114 Z2596 114),(R Z4076 u100 100)⟩,⟨⟨(R u76 Z785 76),Z5393,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1828,Z6834,Z1828,Z1828⟩,(R u127 (R u119 Z2862 119) 127),Z4352⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4660,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,Z5570,Z1076,Z1076⟩,⟨(R Z2159 u46 46),Z7077,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3456⟩,⟨⟨(R u71 Z370 71),Z5193,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1302 28),(R Z5689 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u126 Z2377 126),Z7584,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3760⟩,⟨⟨Z599,Z5319,Z599,Z599⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),Z6527,(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,(R u119 Z2646 119),Z4212⟩,⟨⟨(R u65 Z843 65),Z5429,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,Z6884,Z1893,Z1893⟩,(R Z2930 u128 128),(R Z4421 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4924,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1128 u94 94),Z5604,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2189,Z7234,Z2189,Z2189⟩,Z3570⟩,⟨⟨Z447,Z5211,Z447,Z447⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),Z5748,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩,⟨(R u127 (R u111 Z2446 111) 127),Z7705,(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩,Z3830⟩,⟨⟨Z654,Z5347,Z654,Z654⟩,⟨(R u65 Z1704 65),Z6743,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u114 Z2693 114),Z4272⟩,⟨⟨(R u114 Z909 114),(R Z5449 u100 100),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z1950 u46 46),Z6909,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4470 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4544,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z977 20),Z5484,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2047,Z6960,Z2047,Z2047⟩,(R u126 Z3207 126)⟩,⟨⟨Z298,Z4964,Z298,Z298⟩,⟨Z1217,Z5633,Z1217,Z1217⟩,⟨Z2250,Z7349,Z2250,Z2250⟩,Z3651⟩,⟨⟨Z493,Z5245,Z493,Z493⟩,⟨Z1471,Z5821,Z1471,Z1471⟩,(R u57 Z2522 57),Z3877⟩,⟨⟨(R u7 Z716 7),Z5373,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6802,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u126 (R u114 Z2803 114) 126),(R Z4324 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4596,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1044,(R Z5524 u100 100),Z1044,Z1044⟩,⟨(R u121 Z2112 121),(R Z7059 u95 95),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3385⟩,⟨⟨(R u7 Z341 7),(R Z4998 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1254 57),(R Z5668 u100 100),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2318 u46 46) u47 47),Z7496,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3718⟩,⟨⟨(R u76 Z577 76),Z5294,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u62 Z1519 62),Z6213,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u114 Z2605 114),Z4096⟩,⟨⟨(R u76 Z796 76),Z5399,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1832,(R Z6849 u95 95),Z1832,Z1832⟩,Z2878,Z4360⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4668,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1100,(R Z5587 u100 100),Z1100,Z1100⟩,⟨Z2164,Z7145,Z2164,Z2164⟩,Z3501⟩,⟨⟨(R u1 Z398 1),Z5197,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5700 u100 100),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u126 Z2386 126),Z7605,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3784⟩,⟨⟨Z629,Z5324,Z629,Z629⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6675,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R Z2663 u123 123),Z4228⟩,⟨⟨(R u65 Z851 65),Z5434,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1914,Z6888,Z1914,Z1914⟩,(R u57 Z2939 57),Z4428⟩⟩,⟨⟨⟨Z264,Z4938,Z264,Z264⟩,⟨(R u7 Z1137 7),Z5609,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2213,Z7267,Z2213,Z2213⟩,Z3591⟩,⟨⟨(R u76 Z467 76),Z5215,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1393 u95 95) u123 123),Z5758,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z7723,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3837⟩,⟨⟨(R Z675 u46 46),(R Z5352 u100 100),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1735 u50 50),Z6757,(R Z1735 u50 50),(R Z1735 u50 50)⟩,Z2729,Z4280⟩,⟨⟨(R u20 Z926 20),Z5454,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1965,Z6920,Z1965,Z1965⟩,(R u57 Z3032 57),(R Z4478 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23237 ok23237)
