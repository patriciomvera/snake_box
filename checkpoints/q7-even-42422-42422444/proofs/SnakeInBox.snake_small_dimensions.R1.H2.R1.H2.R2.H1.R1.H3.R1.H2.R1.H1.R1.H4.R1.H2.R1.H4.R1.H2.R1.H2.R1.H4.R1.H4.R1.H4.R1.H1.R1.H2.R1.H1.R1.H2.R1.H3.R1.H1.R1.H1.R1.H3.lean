import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s37110 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490121) (lf 1103512765085892696) (lf 155653)) (node (lf 55528894308389) (lf 117656804900950) (lf 1071946878650482724) (lf 55528894308389)) (node (lf 55531042086981) (lf 819749698637578284) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 1035940071326974024) (lf 15504007331) (lf 15504007331))) (node (node (lf 1155211) (lf 819740897712504843) (lf 8781559980984648679432) (lf 1155211)) (node (lf 97318121824421) (lf 7896017197248293535772) (lf 7969903271426765963326) (lf 97318121824421)) (node (lf 44535388921869) (lf 864790092957876276) (lf 44535388921869) (lf 44535388921869)) (node (lf 130857723052202) (lf 9150621000632472748108) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 12013707411) (lf 864790088797028363) (lf 7453376399873705295892) (lf 12013707411)) (node (lf 132503030833321) (lf 1008892084881145884) (lf 132503030833321) (lf 132503030833321)) (node (lf 1728595) (lf 8855301946572114755638) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 8855464099248444571744) (lf 8121147447) (lf 8121147447))) (node (node (lf 102815008792731) (lf 1008911878976176192) (lf 7453376403172240179226) (lf 102815008792731)) (node (lf 1405189058732671028) (lf 963862685005971496) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 16711885015) (lf 8855401027962940342330) (lf 16711885015) (lf 16711885015)) (node (lf 3293463) (lf 134700509429786) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335443) (lf 3375461) (lf 7305586267904576503816) (lf 1335443)) (node (lf 125905424130181) (lf 9060728922) (lf 7674755353052736733222) (lf 125905424130181)) (node (lf 56630151028807) (lf 8412634126500250615852) (lf 56630151028807) (lf 56630151028807)) (node (lf 1099008066820014244) (lf 1117010363385823304) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 112711552835717) (lf 1008892087498440732) (lf 738667307118886924) (lf 112711552835717)) (node (lf 11611234467) (lf 9150404801462079504412) (lf 972885278631592004) (lf 11611234467)) (node (lf 1695823) (lf 8855355988668131672116) (lf 1695823) (lf 1695823)) (node (lf 62129856897071) (lf 116556688998484) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12147925139) (lf 1035926879402246196) (lf 6125057705276382412822) (lf 12147925139)) (node (lf 12282405043) (lf 1116978477951549468) (lf 12282405043) (lf 12282405043)) (node (lf 12544182333624451366932) (lf 8265060179407863906358) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8121032793) (lf 1103458883646619656) (lf 8121032793) (lf 8121032793))) (node (node (lf 10537353364) (lf 9328869448) (lf 891809487940616224) (lf 10537353364)) (node (lf 1564735) (lf 8265096200508301541416) (lf 1564735) (lf 1564735)) (node (lf 696397) (lf 1080969471201968192) (lf 696397) (lf 696397)) (node (lf 3211559) (lf 1103478676735262756) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074084997) (lf 3441009) (lf 7453223270889304653832) (lf 11074084997)) (node (lf 88859811120685952419553286) (lf 125352782102539) (lf 7453376411968333201450) (lf 88859811120685952419553286)) (node (lf 48933166964805) (lf 9150593961442522431532) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143297191) (lf 125352782102600) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302673) (lf 819747500486737960) (lf 7453340366678639755276) (lf 1302673)) (node (lf 95119232770189) (lf 864776898818342940) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 963869284760207412) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792661942320) (lf 1080981565830021206) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1237015) (lf 963870384875814966) (lf 7453340372176197894166) (lf 1237015)) (node (lf 1098977826827436180) (lf 8264952085320225423400) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103367511432038939215151174) (lf 1035927976699183158) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3219847) (lf 1103512759717183496) (lf 3219847) (lf 3219847))) (node (node (lf 14966579355) (lf 963882476215304203) (lf 999910174259494944) (lf 14966579355)) (node (lf 105015844192414) (lf 8486511172588747358248) (lf 105015844192414) (lf 105015844192414)) (node (lf 123710025162959) (lf 9150539929242110165056) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211569) (lf 1103512761730449446) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1368199) (lf 3416479) (lf 855758702970912776) (lf 1368199)) (node (lf 3288670247) (lf 756690505345335324) (lf 7969903263730184568880) (lf 3288670247)) (node (lf 48933703852041) (lf 8855256909476329340980) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500754985) (lf 963882478899740748) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3288604689) (lf 1116985074618007563) (lf 7453160227091591118868) (lf 3288604689)) (node (lf 7449468971) (lf 8855355975473992138780) (lf 7449468971) (lf 7449468971)) (node (lf 101553901350691461298487312) (lf 8855473082258443518004) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007219) (lf 1117010363788755030) (lf 2007219) (lf 2007219))) (node (node (lf 14563844233) (lf 100064887291958) (lf 936831192845123606) (lf 14563844233)) (node (lf 855784546461073558) (lf 819747499614322728) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1777753) (lf 9150666024534118629430) (lf 1777753) (lf 1777753)) (node (lf 3293453) (lf 1103466581033435156) (lf 3293453) (lf 3293453))) (node (node (lf 3422904355) (lf 1026937269984591883) (lf 792723701350400036) (lf 3422904355)) (node (lf 13624713411) (lf 7822230229749414133804) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179345) (lf 8486511185782886891584) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473723) (lf 1103496271069052996) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 5682227753418909384712) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 123154631229530) (lf 8191147093527231856678) (lf 88255274414891845003001860)) (node (lf 125908377182403) (lf 864785692495446060) (lf 125908377182403) (lf 125908377182403)) (node (lf 55531981545509) (lf 116554273030216) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1155085) (lf 864776894657298443) (lf 972852293282758664) (lf 1155085)) (node (lf 792726454291169416) (lf 8486313007608072929308) (lf 8191291221909447508030) (lf 792726454291169416)) (node (lf 114912724082885) (lf 98962086887476) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941733) (lf 963886874530332756) (lf 1941733) (lf 1941733))) (node (node (lf 14161207443) (lf 98965375221812) (lf 909808495569223700) (lf 14161207443)) (node (lf 106114751733905) (lf 1116978477548650524) (lf 106114751733905) (lf 106114751733905)) (node (lf 5839151123) (lf 954863182198407222) (lf 5839151123) (lf 5839151123)) (node (lf 7986798679) (lf 9150621011627589025888) (lf 7986798679) (lf 7986798679))) (node (node (lf 837756402579759242) (lf 1035933476472012864) (lf 7969903251635556663322) (lf 837756402579759242)) (node (lf 34638576050203) (lf 1035920280117641256) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711950553) (lf 8855464078357723643962) (lf 16711950553) (lf 16711950553)) (node (lf 3244315) (lf 134700510019610) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1089541) (lf 3506533) (lf 675614717875765256) (lf 1089541)) (node (lf 125906229436549) (lf 1080987064931844192) (lf 8781559997477323096102) (lf 125906229436549)) (node (lf 98531217785703672605851654) (lf 954857685043019820) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 126450683035720) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7527046280383705464964) (lf 1026906486276390940) (lf 936825693675978764) (lf 7527046280383705464964)) (node (lf 1417261) (lf 837755298638151708) (lf 7969930297422576746566) (lf 1417261)) (node (lf 7449747535) (lf 8265096207105371308084) (lf 7449747535) (lf 7449747535)) (node (lf 16175194343) (lf 9150593983432754987092) (lf 16175194343) (lf 16175194343))) (node (node (lf 117110136283283) (lf 1116991671687872523) (lf 738672809240461334) (lf 117110136283283)) (node (lf 12550856883) (lf 7527046293573482151976) (lf 12550856883) (lf 12550856883)) (node (lf 1098997070630109332) (lf 954863182601158710) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 136905708437720) (lf 134699301470216) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 2214846491) (lf 125353654517832) (lf 104460584468512) (lf 2214846491)) (node (lf 69823216705591) (lf 954855488435683368) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034775) (lf 918839883140268096) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326247) (lf 1103492970386636836) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221601413) (lf 3359091) (lf 7231871349203642138632) (lf 13221601413)) (node (lf 127005875314855) (lf 1117019160754192486) (lf 7969903260431649685546) (lf 127005875314855)) (node (lf 57729796874311) (lf 9150620983040286703660) (lf 57729796874311) (lf 57729796874311)) (node (lf 1071983720075411622) (lf 1117024657037197384) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1302663) (lf 92363808899079) (lf 7674728317161321299980) (lf 1302663)) (node (lf 130303739076749) (lf 85767947354140) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 1080962874132348980) (lf 1712209) (lf 1712209)) (node (lf 132507124990160) (lf 8486511197877514797142) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10671546515) (lf 100064886997046) (lf 7674728322658879438870) (lf 10671546515)) (node (lf 4228309031) (lf 9150395800859894513704) (lf 4228309031) (lf 4228309031)) (node (lf 122610110881991) (lf 8412724203990356328502) (lf 122610110881991) (lf 122610110881991)) (node (lf 3318163) (lf 134699569905676) (lf 3318163) (lf 3318163))) (node (node (lf 53328528793629) (lf 1026932871938015243) (lf 114356189265952) (lf 53328528793629)) (node (lf 35738356162593) (lf 8486529186987256873000) (lf 35738356162593) (lf 35738356162593)) (node (lf 123160269340830) (lf 8412679173491640680512) (lf 123160269340830) (lf 123160269340830)) (node (lf 3375413) (lf 1103500667370799146) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740205138888510980100) (lf 3441023) (lf 7969876220142187741192) (lf 9740205138888510980100)) (node (lf 7046766631) (lf 8855193845887406506012) (lf 7969930285327948841008) (lf 7046766631)) (node (lf 99135754527527676485877768) (lf 8264979113515059462196) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129454227497) (lf 1080976068271882316) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11879456909) (lf 819749699509993516) (lf 738671705165398036) (lf 11879456909)) (node (lf 1450033) (lf 8265096193911231774748) (lf 1450033) (lf 1450033)) (node (lf 132505178595533) (lf 1116991672091082804) (lf 132505178595533) (lf 132505178595533)) (node (lf 1859795) (lf 1117015860944044122) (lf 1859795) (lf 1859795))) (node (node (lf 118757323341960) (lf 1116994971229945914) (lf 909811792090497050) (lf 118757323341960)) (node (lf 1107989974220062870) (lf 7527136365566029725736) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332287348809) (lf 9150449853951027707962) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260687) (lf 1103496267847827476) (lf 3260687) (lf 3260687))) (node (node (lf 12013838499) (lf 1117009263874179079) (lf 7453367401470543560740) (lf 12013838499)) (node (lf 14161600707) (lf 9150395803058917769260) (lf 14161600707) (lf 14161600707)) (node (lf 123709958062288) (lf 8855464081656258527296) (lf 123709958062288) (lf 123709958062288)) (node (lf 3244351) (lf 1103512763743715396) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 7674476113383164837896) (lf 1335429)) (node (lf 99517413499043) (lf 126452897726554) (lf 8191210143922015158310) (lf 99517413499043)) (node (lf 125908377182341) (lf 864785694911365164) (lf 125908377182341) (lf 125908377182341)) (node (lf 13134550210374361710628) (lf 1080980466318344264) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 81000834017446539126980612) (lf 918820095219302428) (lf 7010429357724455305228) (lf 81000834017446539126980612)) (node (lf 96768365985928) (lf 7084369465202851627036) (lf 7969885260326791331908) (lf 96768365985928)) (node (lf 114912724033677) (lf 1080962874132201524) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177933) (lf 8855401042256591503444) (lf 16175177933) (lf 16175177933))) (node (node (lf 1220629) (lf 954862086377865268) (lf 693636808134836246) (lf 1220629)) (node (lf 864788446778294416) (lf 8855446047466539712540) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14430134467) (lf 1026920777310076982) (lf 14430134467) (lf 14430134467)) (node (lf 16712130775) (lf 8855473108646722584676) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143888236565) (lf 1116998268757737483) (lf 7969930273233320935450) (lf 18143888236565)) (node (lf 105015911276715) (lf 7822338313941447966760) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765570287405265141786) (lf 1116994970625966138) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211553) (lf 134703462531104) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630585349) (lf 3424615) (lf 747672307484590088) (lf 4630585349)) (node (lf 8412526037914533249156) (lf 123154363039840) (lf 972868785957175334) (lf 8412526037914533249156)) (node (lf 127008023044291) (lf 8412679162496524402732) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214755541699262988326) (lf 1026943867054456904) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 253969) (lf 1116978478823964700) (lf 7453232280287582666764) (lf 253969)) (node (lf 26941055082509) (lf 7527136358968959959068) (lf 999907975907491910) (lf 26941055082509)) (node (lf 7449731143) (lf 9150539922645040398388) (lf 7449731143) (lf 7449731143)) (node (lf 131957436235982) (lf 9150611997831264501844) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 12147925125) (lf 864791188308672523) (lf 747680008495218710) (lf 12147925125)) (node (lf 12550824083) (lf 774711503340535848) (lf 12550824083) (lf 12550824083)) (node (lf 48934106587207) (lf 9150539923744552026166) (lf 48934106587207) (lf 48934106587207)) (node (lf 69826438225983) (lf 1103486371437723656) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2080595991) (lf 131950724382792) (lf 107759119400992) (lf 2080595991)) (node (lf 106115691405495) (lf 9150548923247225389096) (lf 106115691405495) (lf 106115691405495)) (node (lf 69825498701911) (lf 9150503900445091135552) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260715) (lf 134701181108260) (lf 3260715) (lf 3260715)))) (node (node (node (lf 7231862348606289805445) (lf 3375481) (lf 8191102041038283653128) (lf 7231862348606289805445)) (node (lf 8486322021408760414342) (lf 136348502573176) (lf 7969930282029413957674) (lf 8486322021408760414342)) (node (lf 57729259986953) (lf 819754093060210740) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454243941) (lf 8265096220299510841420) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1187857) (lf 92365016858635) (lf 891789699013197836) (lf 1187857)) (node (lf 1062944631225090188) (lf 1080949679992668188) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192783) (lf 8486511179185817124916) (lf 62128917192783) (lf 62128917192783)) (node (lf 132506990543024) (lf 8486529212276024311894) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 14429708439) (lf 1026920779659116598) (lf 8191246163922941165590) (lf 14429708439)) (node (lf 7986405399) (lf 7527091329569755938856) (lf 7986405399) (lf 7986405399)) (node (lf 135804653068487) (lf 1008906380545622070) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227913) (lf 1103489670241091596) (lf 3227913) (lf 3227913))) (node (node (lf 10625756950164884652048) (lf 112158642372619) (lf 7010510435711887654948) (lf 10625756950164884652048)) (node (lf 12953567408) (lf 8855473075661373751336) (lf 12953567408) (lf 12953567408)) (node (lf 1843297) (lf 963875881829974080) (lf 1843297) (lf 1843297)) (node (lf 3178809) (lf 1103496269726875696) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11342520453) (lf 123154362793995) (lf 7969885227341442498568) (lf 11342520453)) (node (lf 57727649128485) (lf 774704903854850076) (lf 7453367415764194721854) (lf 57727649128485)) (node (lf 12175202411205714526218) (lf 7822284277342989189172) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66528037642313) (lf 8486511192379956658252) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14027202705) (lf 918828891312324652) (lf 7453223277486374420500) (lf 14027202705)) (node (lf 62125695672361) (lf 9150539909450900865052) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178579089) (lf 864791188845625398) (lf 132505178579089) (lf 132505178579089)) (node (lf 2040053) (lf 1117018059967332442) (lf 2040053) (lf 2040053))) (node (node (lf 32437673631771) (lf 954868683179196480) (lf 747682207518474266) (lf 32437673631771)) (node (lf 4362526761) (lf 8265006128515753967656) (lf 4362526761) (lf 4362526761)) (node (lf 66526963769429) (lf 102263037689914) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195157) (lf 134700240994326) (lf 3195157) (lf 3195157))) (node (node (lf 15235080355) (lf 116557293273172) (lf 7674755351953225105444) (lf 15235080355)) (node (lf 8338874188302428700867) (lf 7527091331768779194412) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6778806339) (lf 9150666030031676768320) (lf 6778806339) (lf 6778806339)) (node (lf 3522881) (lf 1103512763877933126) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 675614713043927048) (lf 1597575)) (node (lf 95119098552453) (lf 131950724382810) (lf 7453376409769309945894) (lf 95119098552453)) (node (lf 1026937276495052932) (lf 1116987273641525292) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1099008066820260036) (lf 1008923970718318664) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 112710479126669) (lf 963856091493089308) (lf 6051225687487578062860) (lf 112710479126669)) (node (lf 10994520702001000833034) (lf 7896026204447548293148) (lf 909834883848290372) (lf 10994520702001000833034)) (node (lf 936861435992506508) (lf 918833286070501428) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15906480301) (lf 1026937269984641108) (lf 15906480301) (lf 15906480301))) (node (node (lf 10182836931262867980292) (lf 1008905281637974068) (lf 855766396733489174) (lf 10182836931262867980292)) (node (lf 1080969475564830864) (lf 8855464061865049227292) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 5704933397) (lf 100064014434358) (lf 5704933397) (lf 5704933397)) (node (lf 16577650871) (lf 1117018060370149476) (lf 16577650871) (lf 16577650871))) (node (node (lf 1946378261) (lf 112159514787912) (lf 90166933094432) (lf 1946378261)) (node (lf 104466155454634) (lf 8855355982071061905448) (lf 104466155454634) (lf 104466155454634)) (node (lf 745501) (lf 105559156654144) (lf 745501) (lf 745501)) (node (lf 3195173) (lf 134705073340448) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3309935) (lf 74773770272776) (lf 2483200005)) (node (lf 56628540153895) (lf 1080989262411497483) (lf 7969786166841337839658) (lf 56628540153895)) (node (lf 1035945575395639430) (lf 1035922479141044268) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407143526567) (lf 123153758814280) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647215) (lf 810740300963545128) (lf 765688909446594572) (lf 647215)) (node (lf 1351104630041640972) (lf 8265006121918684200988) (lf 8191327257303536304202) (lf 1351104630041640972)) (node (lf 14966989007) (lf 8412679166894570913844) (lf 14966989007) (lf 14966989007)) (node (lf 62129856716849) (lf 1117009264277127252) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117108525670533) (lf 100060390408203) (lf 7305703369191469744150) (lf 117108525670533)) (node (lf 1387137825643986964) (lf 7527082322370501181480) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106488855) (lf 9150548930943806783542) (lf 48934106488855) (lf 48934106488855)) (node (lf 1720444884026638398) (lf 1103496267042521096) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 6375596055) (lf 9060728904) (lf 108858631045152) (lf 6375596055)) (node (lf 864796144299327646) (lf 1080956277062582312) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 69825364451407) (lf 8265096213702441074752) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440941) (lf 1103490771497566246) (lf 3440941) (lf 3440941)))) (node (node (node (lf 319495) (lf 3473785) (lf 7674611221371986198536) (lf 319495)) (node (lf 26940786663461) (lf 756690504137375772) (lf 7453367408067613327408) (lf 26940786663461)) (node (lf 57730333745221) (lf 819754094268170292) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642343) (lf 9150539935839179931724) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5435957261) (lf 1035920282332479528) (lf 7969930265536739541004) (lf 5435957261)) (node (lf 4228259887) (lf 918820091930968092) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192777) (lf 8486529193584326639668) (lf 62128917192777) (lf 62128917192777)) (node (lf 1666396739890462770) (lf 9150621006130030886998) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7896026205551422750854) (lf 1116992772206690358) (lf 909809595080851478) (lf 7896026205551422750854)) (node (lf 100617327796375) (lf 8264961092519480180776) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 1026920779055136822) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178765) (lf 1103500665357533196) (lf 3178765) (lf 3178765))) (node (node (lf 1335331) (lf 116557561413716) (lf 7453250307880231714852) (lf 1335331)) (node (lf 1597507) (lf 1116985075021316136) (lf 1597507) (lf 1597507)) (node (lf 53332689952801) (lf 1080969471202115648) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309881) (lf 1103492972131467326) (lf 3309881) (lf 3309881)))) (node (node (node (lf 106507) (lf 810733703893778460) (lf 7674755336560062316552) (lf 106507)) (node (lf 3288670217) (lf 7084360458003596869660) (lf 7453376422963449479230) (lf 3288670217)) (node (lf 13893198019) (lf 8412580087702768582708) (lf 13893198019) (lf 13893198019)) (node (lf 16040878251) (lf 8486529206778466173004) (lf 16040878251) (lf 16040878251))) (node (node (lf 1812111379) (lf 819754097288069172) (lf 7453250299084138692628) (lf 1812111379)) (node (lf 91880723694654925561987088) (lf 8412679153700431380508) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1080978823360118928) (lf 864791190053584950) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023543) (lf 1117024657037197402) (lf 2023543) (lf 2023543))) (node (node (lf 85232590831888008332066826) (lf 105562176700480) (lf 7969849208440028119066) (lf 85232590831888008332066826)) (node (lf 8120705077) (lf 9150449844055423057960) (lf 8120705077) (lf 8120705077)) (node (lf 136903762043093) (lf 954865381624414266) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162391) (lf 1103489670912180246) (lf 3162391) (lf 3162391))) (node (node (lf 1351717) (lf 1008923973604081750) (lf 7969930278730879074340) (lf 1351717)) (node (lf 46734412161093) (lf 8264961094718503436332) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789635) (lf 963882476215304264) (lf 15369789635) (lf 15369789635)) (node (lf 3211591) (lf 1103500669920936016) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 134705073422430) (lf 286725)) (node (lf 55528894341157) (lf 117657073336406) (lf 7453250308979743342630) (lf 55528894341157)) (node (lf 97926090784102505085681668) (lf 9150422824656682041388) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859779) (lf 1117004865827602504) (lf 1859779) (lf 1859779))) (node (node (lf 1269899) (lf 819740903416971292) (lf 7969930263337716285448) (lf 1269899)) (node (lf 92919941079177) (lf 810733700873879580) (lf 8191264200311683235902) (lf 92919941079177)) (node (lf 42336231399437) (lf 918833285130944564) (lf 42336231399437) (lf 42336231399437)) (node (lf 129757540335786) (lf 1035940072937799756) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 14161191059) (lf 864790093830291508) (lf 7674755343157132083220) (lf 14161191059)) (node (lf 106114751766673) (lf 1026906483659063324) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839167571) (lf 9150449851752004452406) (lf 5839167571) (lf 5839167571)) (node (lf 8523800679) (lf 9150612004428334268512) (lf 8523800679) (lf 8523800679))) (node (node (lf 102814874558611) (lf 1026926277217255488) (lf 8191246166121964421146) (lf 102814874558611)) (node (lf 1405189058732671016) (lf 92365017120808) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 136904298930389) (lf 9150548933142830039098) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326231) (lf 1103472078994309146) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597587) (lf 3391845) (lf 7453160220494521352200) (lf 1597587)) (node (lf 99517413499013) (lf 9329164378) (lf 7969903258232626429990) (lf 99517413499013)) (node (lf 56630687899719) (lf 8486421102795223040044) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 117656200593480) (lf 1892455) (lf 1892455))) (node (node (lf 112711552966797) (lf 1008892084880637963) (lf 855760899175350284) (lf 112711552966797)) (node (lf 12550774955) (lf 819740902544556060) (lf 999906876395864132) (lf 12550774955)) (node (lf 5436465227) (lf 9150503893848021368884) (lf 5436465227) (lf 5436465227)) (node (lf 69826572574799) (lf 8412724220483030745172) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14295408787) (lf 1080962875676033076) (lf 7010501420816051503126) (lf 14295408787)) (node (lf 12550840499) (lf 6641602578033813061672) (lf 12550840499) (lf 12550840499)) (node (lf 119311307530437) (lf 9150503894947532996662) (lf 119311307530437) (lf 119311307530437)) (node (lf 1693419988264484952) (lf 1103463281693196296) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10537353356) (lf 123154362794056) (lf 909823886718533664) (lf 10537353356)) (node (lf 35738356244535) (lf 8412670153098246389800) (lf 35738356244535) (lf 35738356244535)) (node (lf 696349) (lf 1116998268757803072) (lf 696349) (lf 696349)) (node (lf 3227943) (lf 1103486373316771876) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221568645) (lf 3457393) (lf 738665112659066888) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 1080990363466727526) (lf 8191246174918057443370) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 1008900882987483180) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805189808295) (lf 1080990361923141704) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695889) (lf 864783496492089384) (lf 7969849200743446724620) (lf 1695889)) (node (lf 97318390243469) (lf 918820090991411228) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 1008905279020679220) (lf 14966972615) (lf 14966972615)) (node (lf 1657386792259289136) (lf 1117010363385856086) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 10256632915856606773254) (lf 963870385144250422) (lf 8191210135125922136086) (lf 10256632915856606773254)) (node (lf 134152566636692) (lf 8412526037910170271784) (lf 134152566636692) (lf 134152566636692)) (node (lf 103367511432038939215151126) (lf 1080963973643976758) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3252619) (lf 1103463281961631756) (lf 3252619) (lf 3252619))) (node (node (lf 12819095703) (lf 112156226453515) (lf 111057654333472) (lf 12819095703)) (node (lf 1581121) (lf 8855446054063609479208) (lf 1581121) (lf 1581121)) (node (lf 123710025162911) (lf 954868682575216704) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244337) (lf 1103489672254357546) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1630343) (lf 3359103) (lf 7305793433487435923464) (lf 1630343)) (node (lf 26940786663433) (lf 8264898035527627112476) (lf 8191264192615101841456) (lf 26940786663433)) (node (lf 57729796874249) (lf 9150404814656219037748) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273269289) (lf 1008918473160212556) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 5436088337) (lf 1116985075893731368) (lf 6051225691885624573972) (lf 5436088337)) (node (lf 4228243495) (lf 9150503880653881835548) (lf 4228243495) (lf 4228243495)) (node (lf 101553901350691461298454544) (lf 9150620987438333214772) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023651) (lf 1026943867054456922) (lf 2023651) (lf 2023651))) (node (node (lf 10067542152) (lf 864793392096739386) (lf 972859989864153110) (lf 10067542152)) (node (lf 1107989974220161190) (lf 837761894499958824) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332287348821) (lf 1080963974583681078) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162383) (lf 134700106776596) (lf 3162383) (lf 3162383))) (node (node (lf 6644129827) (lf 1035944471588290644) (lf 7453340379872779288612) (lf 6644129827)) (node (lf 14161584323) (lf 810742496966901804) (lf 14161584323) (lf 14161584323)) (node (lf 123709958062288) (lf 8855446067257749012544) (lf 123709958062288) (lf 123709958062288)) (node (lf 3522875) (lf 1103500669115629636) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 6124949611188743929864) (lf 1106053)) (node (lf 95119098552483) (lf 125351037190155) (lf 792724800862027814) (lf 95119098552483)) (node (lf 125908377247941) (lf 8265006130714777223212) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731139018789) (lf 1008922871206674504) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 42334217805837) (lf 864776899690758172) (lf 999873891047030792) (lf 42334217805837)) (node (lf 96768366002340) (lf 8855247889082935050268) (lf 936853183077679166) (lf 96768366002340)) (node (lf 114912724082829) (lf 1008905279020531764) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941709) (lf 8265105231896812109908) (lf 1941709) (lf 1941709))) (node (node (lf 12013756563) (lf 918833285130780683) (lf 8781559987581718446100) (lf 12013756563)) (node (lf 132504104607913) (lf 85770363420700) (lf 132504104607913) (lf 132504104607913)) (node (lf 14430150867) (lf 963870381587365942) (lf 14430150867) (lf 14430150867)) (node (lf 7986798647) (lf 9150666047623862812768) (lf 7986798647) (lf 7986798647))) (node (node (lf 837755303000948874) (lf 1080969472745799744) (lf 8191264180520473935898) (lf 837755303000948874)) (node (lf 1414164371814629418) (lf 1080956277062434856) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1117015867454570708) (lf 9150611983537613340730) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3277083) (lf 134701180551200) (lf 3277083) (lf 3277083)))) (node (node (node (lf 872488965) (lf 3539301) (lf 693629111553441800) (lf 872488965)) (node (lf 6641602578041397330052) (lf 1117015861950873696) (lf 7969930279830390702118) (lf 6641602578041397330052)) (node (lf 98531217821735768159698950) (lf 8265096202707324796972) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808136231) (lf 131948912263240) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7527046286980976582794) (lf 1035913685262712860) (lf 7453223273088327909388) (lf 7527046286980976582794)) (node (lf 26941055131685) (lf 8264979100320919928860) (lf 936857581124190278) (lf 26941055131685)) (node (lf 5302214727) (lf 8412670159695316156468) (lf 5302214727) (lf 5302214727)) (node (lf 16175194319) (lf 1008922873220038740) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537312389) (lf 1116991672963498036) (lf 7305658333195195957270) (lf 10537312389)) (node (lf 12282388643) (lf 774711500924616744) (lf 12282388643) (lf 12282388643)) (node (lf 1098995421161226388) (lf 8265096208204882935862) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712106200) (lf 1103472077786349576) (lf 16712106200) (lf 16712106200))) (node (node (lf 2214846487) (lf 126452897726536) (lf 909834881834975264) (lf 2214846487)) (node (lf 96111964126363120197550110) (lf 8265105207707556298792) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690034767) (lf 8265060184905422045248) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162411) (lf 1103496268921569316) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074183301) (lf 3391859) (lf 7305658325498614562824) (lf 11074183301)) (node (lf 127005875298467) (lf 126452897923174) (lf 8191264189316566958122) (lf 127005875298467)) (node (lf 44535120453641) (lf 9150666019036560490540) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108012517094375590) (lf 131949851967560) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695879) (lf 92368037019688) (lf 882782499758440460) (lf 1695879)) (node (lf 792728653582860428) (lf 1008892084880998428) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750412365) (lf 1116991671688183860) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507124990128) (lf 8855446079352376918102) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 12282159251) (lf 1008906381149601846) (lf 882787997316579350) (lf 12282159251)) (node (lf 4228309015) (lf 810740300359565352) (lf 4228309015) (lf 4228309015)) (node (lf 122610110881943) (lf 8486511180285328752694) (lf 122610110881943) (lf 122610110881943)) (node (lf 3482023) (lf 1103472078054785036) (lf 3482023) (lf 3482023))) (node (node (lf 35736342732817) (lf 1035940071326973963) (lf 118754235842592) (lf 35736342732817)) (node (lf 4362477601) (lf 8855464068462118993960) (lf 4362477601) (lf 4362477601)) (node (lf 123160269275294) (lf 8486466149786613104704) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391797) (lf 134701583761450) (lf 3391797) (lf 3391797)))) (node (node (node (lf 79791760605864921497911300) (lf 3473791) (lf 882780300735184904) (lf 79791760605864921497911300)) (node (lf 57727112241161) (lf 9150341751067296202780) (lf 972874283515314224) (lf 57727112241161)) (node (lf 99135754527527676485861384) (lf 9150422829054728552500) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500738633) (lf 1117004865827717196) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14026940557) (lf 864785695783780396) (lf 855765297221861396) (lf 14026940557)) (node (lf 62125695688749) (lf 8412670146501176623132) (lf 62125695688749) (lf 62125695688749)) (node (lf 132506252353743) (lf 837769591081353270) (lf 132506252353743) (lf 132506252353743)) (node (lf 1859763) (lf 123153758814298) (lf 1859763) (lf 1859763))) (node (node (lf 14496743560) (lf 1116994970222805003) (lf 7453223280784909303834) (lf 14496743560)) (node (lf 4362526773) (lf 7822284270745919422504) (lf 4362526773) (lf 4362526773)) (node (lf 66526963769431) (lf 954865381221662778) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293455) (lf 1103500665894404116) (lf 3293455) (lf 3293455))) (node (node (lf 15235063971) (lf 1117009264881107028) (lf 882795693897973796) (lf 15235063971)) (node (lf 15235342531) (lf 810742499382820908) (lf 15235342531) (lf 15235342531)) (node (lf 15101264080) (lf 9150611986836148224064) (lf 15101264080) (lf 15101264080)) (node (lf 3277119) (lf 1103496271203270726) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 630578721601978376) (lf 1597573)) (node (lf 125905692565667) (lf 126450683035659) (lf 855775195645329446) (lf 125905692565667)) (node (lf 1026937276964839618) (lf 918828887084433452) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1603338648727093284) (lf 1117009263874179144) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 81000834017453136398098442) (lf 954848891969896476) (lf 7453151215494289850380) (lf 81000834017453136398098442)) (node (lf 1400875) (lf 819740898920677404) (lf 891820485338775620) (lf 1400875)) (node (lf 130306155323533) (lf 1116991671688036404) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177901) (lf 9150548947436481200212) (lf 16175177901) (lf 16175177901))) (node (node (lf 46732801122323) (lf 963869285364187188) (lf 7010456384819777716246) (lf 46732801122323)) (node (lf 1080969475564863656) (lf 9150593952646429409308) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14430134419) (lf 1035927976699035702) (lf 14430134419) (lf 14430134419)) (node (lf 16712130743) (lf 9150621013826612281444) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236557) (lf 1116998270033264704) (lf 8191291202118238208026) (lf 18143888236557)) (node (lf 105015911276699) (lf 918826689000734760) (lf 105015911276699) (lf 105015911276699)) (node (lf 794715) (lf 918839882200711232) (lf 794715) (lf 794715)) (node (lf 3244321) (lf 134703730999328) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1409392645) (lf 3457383) (lf 891787497707929608) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 123154631475296) (lf 999890383721447462) (lf 8412526040113556504708)) (node (lf 127008023109831) (lf 8855401020266358947884) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118569510) (lf 1035951066443415624) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 385041) (lf 85770967695388) (lf 747674510937079820) (lf 385041)) (node (lf 1351106279510458404) (lf 7822284264148849655836) (lf 8781650087062056714310) (lf 1351106279510458404)) (node (lf 7449862223) (lf 954862085505450036) (lf 7449862223) (lf 7449862223)) (node (lf 1974385) (lf 9150621005030519259220) (lf 1974385) (lf 1974385))) (node (node (lf 14295408773) (lf 864791193341919286) (lf 8781397859094644441110) (lf 14295408773)) (node (lf 1482805) (lf 6715425583125804515368) (lf 1482805) (lf 1482805)) (node (lf 48934106587159) (lf 954863185017077814) (lf 48934106587159) (lf 48934106587159)) (node (lf 1720444884563640414) (lf 1103489669972656136) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 4228112411) (lf 136348502523976) (lf 909835981346619424) (lf 4228112411)) (node (lf 106115691405471) (lf 963862687690440744) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825498701903) (lf 918839885556187200) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309867) (lf 1103512761596231716) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1105927) (lf 3408249) (lf 747672311913824264) (lf 1105927)) (node (lf 1035927981128999046) (lf 6641584557038233780252) (lf 972870984980430890) (lf 1035927981128999046)) (node (lf 48933703852101) (lf 7527091336166825705524) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500755045) (lf 8412670172889455689804) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1140957193) (lf 92368305602600) (lf 7674755338759085572108) (lf 1140957193)) (node (lf 1062946280693858444) (lf 1116978477548503068) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53331750395977) (lf 8855446060660679245876) (lf 53331750395977) (lf 53331750395977)) (node (lf 974947) (lf 8855464093750886432854) (lf 974947) (lf 974947))) (node (node (lf 14429905047) (lf 1026920779927552054) (lf 891795196571336726) (lf 14429905047)) (node (lf 34638307581975) (lf 7822239234749645635624) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976533143) (lf 8486529194683838267446) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260681) (lf 1103490769752735756) (lf 3260681) (lf 3260681))) (node (node (lf 10625756967207516225564) (lf 963886877550231636) (lf 7453232293481722200100) (lf 10625756967207516225564)) (node (lf 1581246) (lf 9150620980841263448104) (lf 1581246) (lf 1581246)) (node (lf 6510338137) (lf 1008911876090445888) (lf 6510338137) (lf 6510338137)) (node (lf 3211577) (lf 1103500667773452336) (lf 3211577) (lf 3211577)))) (node (node (node (lf 11342585993) (lf 756690508365234204) (lf 8191246156226359771144) (lf 11342585993)) (node (lf 2751766537) (lf 8264916049926136627228) (lf 7674728344649111994430) (lf 2751766537)) (node (lf 12175256455500754599946) (lf 7896071253637961613364) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66528037642281) (lf 8855446073854818779212) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 936845489248239752) (lf 94564040146955) (lf 738671709728833556) (lf 936845489248239752)) (node (lf 62126769446957) (lf 954848891365916700) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353681) (lf 7527136373262611120182) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007269) (lf 125352782102618) (lf 2007269) (lf 2007269))) (node (node (lf 32437539397651) (lf 954868683447631936) (lf 7453250302382673575962) (lf 32437539397651)) (node (lf 8120705079) (lf 8412580081105698816040) (lf 8120705079) (lf 8120705079)) (node (lf 66526426865737) (lf 7822338323837052616762) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227925) (lf 1103472078725873686) (lf 3227925) (lf 3227925))) (node (node (lf 12013887651) (lf 117656804606038) (lf 7969903257133114802212) (lf 12013887651)) (node (lf 1613893) (lf 7822239236948668891180) (lf 1613893) (lf 1613893)) (node (lf 6778806307) (lf 1080969472141819968) (lf 6778806307) (lf 6778806307)) (node (lf 3547567) (lf 1103496271471706186) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3342687) (lf 6124994647185017716744) (lf 1204363)) (node (lf 125905692598437) (lf 136348502523994) (lf 7969885243834116915238) (lf 125905692598437)) (node (lf 8412670172895966150788) (lf 94566456295468) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099008066820260004) (lf 1026938369496236104) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 112711552868493) (lf 85767946993675) (lf 7010456379322219577356) (lf 112711552868493)) (node (lf 10994520700901422022666) (lf 819740900128636956) (lf 7969930296323065118788) (lf 10994520700901422022666)) (node (lf 1062963875027697804) (lf 8265060178308352278580) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1957999) (lf 1035944469373599828) (lf 1957999) (lf 1957999))) (node (node (lf 10182981046450943836164) (lf 1008905281906409524) (lf 891795194289324054) (lf 10182981046450943836164)) (node (lf 3691421747) (lf 9150611967044938924060) (lf 3691421747) (lf 3691421747)) (node (lf 5973385237) (lf 7822338321638029361206) (lf 5973385237) (lf 5973385237)) (node (lf 1117028512710705334) (lf 9150666050922397696102) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 18143888187405) (lf 116557292929096) (lf 909818389160312864) (lf 18143888187405)) (node (lf 104466155454618) (lf 9150503887250951602216) (lf 104466155454618) (lf 104466155454618)) (node (lf 794709) (lf 1008911876090298432) (lf 794709) (lf 794709)) (node (lf 3227941) (lf 16442523680) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3342703) (lf 6125057697579801018376) (lf 4630814725)) (node (lf 88858040197222780681601030) (lf 1080989264223535204) (lf 792726999885283370) (lf 88858040197222780681601030)) (node (lf 1035945575865442438) (lf 1116987273641672748) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 127008828350631) (lf 1035953265466703944) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81605370723245044590002182) (lf 810740301231980584) (lf 7453277316283856453644) (lf 81605370723245044590002182)) (node (lf 1351106279510409228) (lf 8412580074508629049372) (lf 972891875701358672) (lf 1351106279510409228)) (node (lf 16040730831) (lf 8486466143189543338036) (lf 16040730831) (lf 16040730831)) (node (lf 62129454063665) (lf 1008923970718351446) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117110136348821) (lf 100064886849590) (lf 7453277321781414592534) (lf 117110136348821)) (node (lf 99517816152213) (lf 7822230227550390878248) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641470535) (lf 963870384271835190) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162371) (lf 1103500665089097736) (lf 3162371) (lf 3162371))) (node (node (lf 6375858207) (lf 954875280248963148) (lf 1071965570347876384) (lf 6375858207)) (node (lf 105565935583414) (lf 1116985074618417192) (lf 105565935583414) (lf 105565935583414)) (node (lf 69825364418639) (lf 8412670166292385923136) (lf 69825364418639) (lf 69825364418639)) (node (lf 3457325) (lf 1103492970520854566) (lf 3457325) (lf 3457325)))) (node (node (node (lf 581639) (lf 3506553) (lf 7453277314084833198088) (lf 581639)) (node (lf 2751782949) (lf 7527028272577902870556) (lf 7453376415266868084784) (lf 2751782949)) (node (lf 48933166948361) (lf 8264961099116549947444) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129454243913) (lf 954875279644983372) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 2214731785) (lf 1035920282600914984) (lf 8191291194421656813580) (lf 2214731785)) (node (lf 7449485359) (lf 8265060165114212745244) (lf 7449485359) (lf 7449485359)) (node (lf 62127843385361) (lf 8855464075059188760628) (lf 62127843385361) (lf 62127843385361)) (node (lf 2023669) (lf 1035945570495938646) (lf 2023669) (lf 2023669))) (node (node (lf 10134659209) (lf 1116992771199516683) (lf 8781559988681230073878) (lf 10134659209)) (node (lf 105015642742935) (lf 8412535045109425029160) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076770979996205891734) (lf 8855473083357955145782) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195149) (lf 1103503963892465676) (lf 3195149) (lf 3195149))) (node (node (lf 2617548835) (lf 1008922873824018516) (lf 7969759141945038684196) (lf 2617548835)) (node (lf 4765294659) (lf 7084360466799689891884) (lf 4765294659) (lf 4765294659)) (node (lf 6510288977) (lf 1116998268757950528) (lf 6510288977) (lf 6510288977)) (node (lf 3359035) (lf 1103500668712976446) (lf 3359035) (lf 3359035)))) (node (node (node (lf 221195) (lf 810733698323546123) (lf 7969903241739952013320) (lf 221195)) (node (lf 7046832169) (lf 810733699665920028) (lf 7674737351848366751806) (lf 7046832169)) (node (lf 927853687049044106) (lf 8486367063997741006900) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040681643) (lf 8855464088253328293964) (lf 16040681643) (lf 16040681643))) (node (node (lf 1812127763) (lf 819754091852234763) (lf 7453277320681902964756) (lf 1812127763)) (node (lf 91882494649641645491159056) (lf 8855401011470265925660) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 8855446076609906966672) (lf 8265006136212335362102) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8523817079) (lf 131949851967578) (lf 8523817079) (lf 8523817079))) (node (node (lf 85232590957989897477251082) (lf 105559156588555) (lf 855768598575562778) (lf 85232590957989897477251082)) (node (lf 8120606761) (lf 864783495888109608) (lf 8120606761) (lf 8120606761)) (node (lf 14564384981) (lf 9150539925943575281722) (lf 14564384981) (lf 14564384981)) (node (lf 3211543) (lf 1103492969447112726) (lf 3211543) (lf 3211543))) (node (node (lf 55528894275619) (lf 1026938369496236043) (lf 936838889426518052) (lf 55528894275619)) (node (lf 55530505183301) (lf 8412535047308448284716) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789603) (lf 112156226453576) (lf 15369789603) (lf 15369789603)) (node (lf 3293511) (lf 134704133898320) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 548869) (lf 3178833) (lf 134706147213416) (lf 548869)) (node (lf 55528894275589) (lf 123154362794074) (lf 765703203097755686) (lf 55528894275589)) (node (lf 117111747289283) (lf 864785691287486508) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859747) (lf 112158642372680) (lf 1859747) (lf 1859747))) (node (node (lf 1400971) (lf 837755301926486044) (lf 936823496263729160) (lf 1400971)) (node (lf 97318121824393) (lf 8264952078723155656732) (lf 909831585313407038) (lf 97318121824393)) (node (lf 44535388872717) (lf 954862082686779444) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857051963562) (lf 9150666036628746534988) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10403111059) (lf 98965106786356) (lf 7969903248337021779988) (lf 10403111059)) (node (lf 132504104607917) (lf 1035913683048022044) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107603027) (lf 864791192469504054) (lf 6107603027) (lf 6107603027)) (node (lf 8523800663) (lf 1026943868799320160) (lf 8523800663) (lf 8523800663))) (node (node (lf 6862900449933387776138) (lf 1026926274868150283) (lf 891797395594592282) (lf 6862900449933387776138)) (node (lf 1405189058732654632) (lf 1008898681950765096) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 15101272277) (lf 1008908577555562554) (lf 15101272277) (lf 15101272277)) (node (lf 3162395) (lf 1103489671180615706) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597603) (lf 3424613) (lf 7674521149379438624776) (lf 1597603)) (node (lf 125906229502117) (lf 1026943869403299936) (lf 8191264187117543702566) (lf 125906229502117)) (node (lf 56630687883331) (lf 8855355984270085161004) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029942616135) (lf 123151745499208) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 6346382602072256233604) (lf 1008892087766876188) (lf 891789696731185164) (lf 6346382602072256233604)) (node (lf 12550758563) (lf 7084387479601361141788) (lf 7674755370644922777670) (lf 12550758563)) (node (lf 5436465223) (lf 7896161325630509187124) (lf 5436465223) (lf 5436465223)) (node (lf 13503521126143398363182) (lf 8486511196778003169364) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 99516339626131) (lf 1080962874132037643) (lf 7305649325995941199894) (lf 99516339626131)) (node (lf 12148170915) (lf 7084324435803647606824) (lf 12148170915) (lf 12148170915)) (node (lf 119311307415701) (lf 918834387998048310) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905708437720) (lf 1103464381204840456) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10537304204) (lf 123154631229512) (lf 909831583300042784) (lf 10537304204)) (node (lf 69823350956091) (lf 8855392010868080934952) (lf 69823350956091) (lf 69823350956091)) (node (lf 630813) (lf 105561572573248) (lf 630813) (lf 630813)) (node (lf 3260711) (lf 1103489671851704356) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 6494001586253917896712) (lf 10000375941)) (node (lf 100616656707747) (lf 1080990363735162982) (lf 891806191687614506) (lf 100616656707747)) (node (lf 40136939708425) (lf 8486529189186280128556) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108016365720846534) (lf 1117019159478976584) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1302667) (lf 864783491727163403) (lf 855760901994168332) (lf 1302667)) (node (lf 130304007577765) (lf 954848888547246108) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 1026919677798596660) (lf 16040714439) (lf 16040714439)) (node (lf 132507191877809) (lf 117656200626262) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10256777031044682629126) (lf 100064618561590) (lf 855766399552307222) (lf 10256777031044682629126)) (node (lf 1499191) (lf 8486313014205142695976) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 1116992771199811638) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260675) (lf 1103464381473275916) (lf 3260675) (lf 3260675))) (node (node (lf 14966579351) (lf 112159514902604) (lf 1071967769371164704) (lf 14966579351)) (node (lf 4362592305) (lf 9150593959243499175976) (lf 4362592305) (lf 4362592305)) (node (lf 123160269340878) (lf 963875879414054976) (lf 123160269340878) (lf 123160269340878)) (node (lf 3260721) (lf 1103490771766001706) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1122313) (lf 3383707) (lf 7453367386077380771848) (lf 1122313)) (node (lf 57727649128487) (lf 8412471988117571960860) (lf 909823888732012592) (lf 57727649128487)) (node (lf 57730333745161) (lf 819754096684089396) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642341) (lf 1026932871938129996) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5436219409) (lf 810742494416699403) (lf 7010456383720266088468) (lf 5436219409)) (node (lf 7449468967) (lf 918820094346887196) (lf 7449468967) (lf 7449468967)) (node (lf 101553901350691461164236816) (lf 9150666023434607001652) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2023635) (lf 1035951066443415642) (lf 2023635) (lf 2023635))) (node (node (lf 118757323341960) (lf 102263910252602) (lf 738675003700281370) (lf 118757323341960)) (node (lf 1107989974220161174) (lf 7896044225443127574568) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 48934106603593) (lf 1116992771602710582) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211535) (lf 1103472078591655956) (lf 3211535) (lf 3211535))) (node (node (lf 11208532131) (lf 1035944469373550603) (lf 7969849213937586257956) (lf 11208532131)) (node (lf 15235326147) (lf 8264952087519248678956) (lf 15235326147) (lf 15235326147)) (node (lf 15101313240) (lf 9150593972437638709312) (lf 15101313240) (lf 15101313240)) (node (lf 3162431) (lf 1103503967650562116) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 7231754255613330292744) (lf 1138821)) (node (lf 99517145063587) (lf 125353654517850) (lf 7305766428382346068006) (lf 99517145063587)) (node (lf 117111747289221) (lf 8412580083304722071596) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603338648727339076) (lf 1026937269984591944) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 80999653353768227677749252) (lf 85770967253020) (lf 1071931485487693832) (lf 80999653353768227677749252)) (node (lf 92919873962120) (lf 9150395794262824747036) (lf 972881980096708670) (lf 92919873962120)) (node (lf 112713566560397) (lf 1026919677798449204) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941677) (lf 8412679184486756958292) (lf 1941677) (lf 1941677))) (node (node (lf 14161240211) (lf 918833289358835764) (lf 8191291198819703324692) (lf 14161240211)) (node (lf 132503030800529) (lf 8412724189696705167388) (lf 132503030800529) (lf 132503030800529)) (node (lf 14295916739) (lf 100061598515254) (lf 14295916739) (lf 14295916739)) (node (lf 7986667575) (lf 1080987064327864416) (lf 7986667575) (lf 7986667575))) (node (node (lf 837756402512576650) (lf 1116998268757737479) (lf 909811794104107034) (lf 837756402512576650)) (node (lf 1414164371814629402) (lf 1116985074618269736) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6376087579) (lf 9150620990736868098106) (lf 6376087579) (lf 6376087579)) (node (lf 3293467) (lf 134701985955872) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1409359877) (lf 3359079) (lf 7453178234893030866952) (lf 1409359877)) (node (lf 8412526040113757855906) (lf 1117015860944044043) (lf 8191291208715307974694) (lf 8412526040113757855906)) (node (lf 118211393151171) (lf 9150539918246993887276) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563847118798918) (lf 136347495645256) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7527046286980775231620) (lf 1116978478555529244) (lf 7969732107153134878732) (lf 7527046286980775231620)) (node (lf 26941055131661) (lf 837755301054070812) (lf 8191327255104513048646) (lf 26941055131661)) (node (lf 6375989323) (lf 8486457135990288580660) (lf 6375989323) (lf 6375989323)) (node (lf 132507192058063) (lf 8486529211176512684116) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12147990677) (lf 98965107228724) (lf 7453232285785140805654) (lf 12147990677)) (node (lf 12282388627) (lf 8264916056523206393896) (lf 12282388627) (lf 12282388627)) (node (lf 1098997070629994644) (lf 8412670160794827784246) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2007277) (lf 1103475376321282056) (lf 2007277) (lf 2007277))) (node (node (lf 4228128799) (lf 126453166161992) (lf 972885277557686304) (lf 4228128799)) (node (lf 96114251527134608856825886) (lf 8412679160297501147176) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825498701915) (lf 8412634137495366893632) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195179) (lf 1103500666968145956) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221666949) (lf 3424627) (lf 7453232278088559411208) (lf 13221666949)) (node (lf 819747502366670982) (lf 1117024657037197323) (lf 909820590197129258) (lf 819747502366670982)) (node (lf 57730333745223) (lf 1116987274044571692) (lf 57730333745223) (lf 57730333745223)) (node (lf 1108016365720617126) (lf 136347898544200) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695903) (lf 92368305455144) (lf 7453376395475658784780) (lf 1695903)) (node (lf 1062946280693907620) (lf 1026906483658915868) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62127843434573) (lf 98964502954036) (lf 62127843434573) (lf 62127843434573)) (node (lf 1085498367919390896) (lf 9150593984532266614870) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14429642899) (lf 1008906378532012043) (lf 7453376400973216923670) (lf 14429642899)) (node (lf 7986470967) (lf 7084369471799921393704) (lf 7986470967) (lf 7986470967)) (node (lf 119311441649815) (lf 8855446061760190873654) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178761) (lf 1103473177566429196) (lf 3178761) (lf 3178761))) (node (node (lf 53330676293661) (lf 1080976068271767563) (lf 1071975465952673824) (lf 53330676293661)) (node (lf 1441187619047604256) (lf 9150611973642008690728) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1008928926440472734) (lf 8855401031261475225664) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3424565) (lf 1103489672657010736) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740205152082650513412) (lf 3506559) (lf 7453376393276635529224) (lf 9740205152082650513412)) (node (lf 3288670245) (lf 7527046286976412385308) (lf 999895881279586352) (lf 3288670245)) (node (lf 1663051) (lf 864790089333997620) (lf 1663051) (lf 1663051)) (node (lf 66527500738601) (lf 112158642487372) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11879456905) (lf 918828891043889196) (lf 909808493555613716) (lf 11879456905)) (node (lf 62126769446959) (lf 8486457122796149047324) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353741) (lf 837769592289312822) (lf 132506252353741) (lf 132506252353741)) (node (lf 1728691) (lf 1035953265466703962) (lf 1728691) (lf 1728691))) (node (node (lf 14496727176) (lf 105562176553024) (lf 7453232287984164061210) (lf 14496727176)) (node (lf 3691421737) (lf 7896071247040891846696) (lf 3691421737) (lf 3691421737)) (node (lf 66526426882121) (lf 102260621770810) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326223) (lf 134700107366420) (lf 3326223) (lf 3326223))) (node (node (lf 11476983971) (lf 1117009263874179083) (lf 7453376408669798318116) (lf 11476983971)) (node (lf 14161633475) (lf 7084369473998944649260) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 1026926276613275712) (lf 1859683) (lf 1859683)) (node (lf 3309887) (lf 1103500669249847366) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 7453151213295266594824) (lf 1204359)) (node (lf 125906229436579) (lf 126453166162010) (lf 7305793449980110340134) (lf 125906229436579)) (node (lf 954875284410613892) (lf 954857684640268332) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 125909316706469) (lf 116556688949320) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 81000834017453136196747268) (lf 954848892238331932) (lf 7453160222693544607756) (lf 81000834017453136196747268)) (node (lf 32438747504683) (lf 7527091322972686172188) (lf 7674755369545411149892) (lf 32438747504683)) (node (lf 130305886822541) (lf 98964502806580) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676941) (lf 963886876946251860) (lf 15906676941) (lf 15906676941))) (node (node (lf 46732801187861) (lf 963869285632622644) (lf 7453178242589612261398) (lf 46732801187861)) (node (lf 1080961228892078224) (lf 1008892086894460956) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1744981) (lf 1080963973643829302) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 9150666049822886068324) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214830107) (lf 105562176995392) (lf 8191327230915257237530) (lf 2214830107)) (node (lf 105015911211163) (lf 8265060171711282511912) (lf 105015911211163) (lf 105015911211163)) (node (lf 745557) (lf 954868679756546112) (lf 745557) (lf 745557)) (node (lf 3277089) (lf 134704133701664) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483134469) (lf 3506535) (lf 909801896485847048) (lf 2483134469)) (node (lf 8412526040113757855876) (lf 1035953267949748324) (lf 1071947978162110502) (lf 8412526040113757855876)) (node (lf 963883583311200390) (lf 9150548925446248644652) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108203214782563297027211302) (lf 1080987063388209224) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 647185) (lf 85771236130844) (lf 7453250294686092181516) (lf 647185)) (node (lf 11068262641749675245580) (lf 7896071240443822080028) (lf 7969930299621600002122) (lf 11068262641749675245580)) (node (lf 14027448523) (lf 963869282344288308) (lf 14027448523) (lf 14027448523)) (node (lf 62129856913489) (lf 1035944470984310868) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14295670933) (lf 100060390408199) (lf 7305676347593705472022) (lf 14295670933)) (node (lf 3557187621) (lf 7084360464600666636328) (lf 3557187621) (lf 3557187621)) (node (lf 52232775721031) (lf 963870381855916086) (lf 52232775721031) (lf 52232775721031)) (node (lf 1720444884563640382) (lf 1103490769484300296) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 6375596059) (lf 136347495497739) (lf 936857579513495584) (lf 6375596059)) (node (lf 106115691372703) (lf 1008898681950912552) (lf 106115691372703) (lf 106115691372703)) (node (lf 52232909938767) (lf 7896161332227578953792) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375405) (lf 1103486373450989606) (lf 3375405) (lf 3375405)))) (node (node (node (lf 73735) (lf 3424633) (lf 7305676339897124077576) (lf 73735)) (node (lf 1035927981061849222) (lf 6715371533333206204444) (lf 7453340386469849055280) (lf 1035927981061849222)) (node (lf 57729796874309) (lf 7822239241346715402292) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273498697) (lf 8486457149184428113996) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 2214731789) (lf 1008898684568207400) (lf 7969903243938975268876) (lf 2214731789)) (node (lf 3288719403) (lf 85770363273244) (lf 3288719403) (lf 3288719403)) (node (lf 62127843418185) (lf 9150593965840568942644) (lf 62127843418185) (lf 62127843418185)) (node (lf 811091) (lf 9150611998930776129622) (lf 811091) (lf 811091))) (node (node (lf 118209782145171) (lf 1035927979182309430) (lf 7674755344256643710998) (lf 118209782145171)) (node (lf 105015642841255) (lf 7896026211044618059816) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002144061571270) (lf 8855464076158700388406) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293449) (lf 1103492968776024076) (lf 3293449) (lf 3293449))) (node (node (lf 10625756967207516225552) (lf 116554273030151) (lf 8191102056431446442020) (lf 10625756967207516225552)) (node (lf 12953567408) (lf 9150666016837537234984) (lf 12953567408) (lf 12953567408)) (node (lf 53332690018385) (lf 1026926274868363328) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227961) (lf 134701986414640) (lf 3227961) (lf 3227961)))) (node (node (node (lf 756683911430455428) (lf 756690501989793803) (lf 891787499989942280) (lf 756683911430455428)) (node (lf 7046766629) (lf 8486276978811053899804) (lf 7969876249829001691198) (lf 7046766629)) (node (lf 13893214411) (lf 864790090541957172) (lf 13893214411) (lf 13893214411)) (node (lf 62129453998121) (lf 9150593979034708475980) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1204243) (lf 1116987273641295883) (lf 7453232284685629177876) (lf 1204243)) (node (lf 62125695672337) (lf 963856088204754972) (lf 62125695672337) (lf 62125695672337)) (node (lf 1080987069898670284) (lf 7822284278442500816950) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2007253) (lf 1117019159478976602) (lf 2007253) (lf 2007253))) (node (node (lf 50031738724379) (lf 963875882433953856) (lf 7453277323980437848090) (lf 50031738724379)) (node (lf 8120623145) (lf 8486367057400671240232) (lf 8120623145) (lf 8120623145)) (node (lf 66526963769417) (lf 9150503897146556252218) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277077) (lf 1103473178237517846) (lf 3277077) (lf 3277077))) (node (node (lf 15235113123) (lf 117657073041494) (lf 8191264186018032074788) (lf 15235113123)) (node (lf 55530236715075) (lf 7896026213243641315372) (lf 55530236715075) (lf 55530236715075)) (node (lf 15504023779) (lf 1116998269160849472) (lf 15504023779) (lf 15504023779)) (node (lf 3178821) (lf 1103503968053215306) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335435) (lf 3490145) (lf 7010438362724686807048) (lf 1335435)) (node (lf 99517145063557) (lf 136347495645195) (lf 8191246172719034187814) (lf 99517145063557)) (node (lf 1026937276964839556) (lf 7822338316140471222316) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1099004218327990436) (lf 1035945568885194824) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 95118293049477) (lf 85771235835932) (lf 7453178237092054122508) (lf 95118293049477)) (node (lf 10994520702000933650442) (lf 8264961085922410414108) (lf 936856481612562500) (lf 10994520702000933650442)) (node (lf 1062962225558880396) (lf 8412634130898297126964) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69826572574823) (lf 1080980466318393428) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10182981059645083369476) (lf 1026919677798285323) (lf 909809593067241494) (lf 10182981059645083369476)) (node (lf 3959857203) (lf 9150620974244193681436) (lf 3959857203) (lf 3959857203)) (node (lf 48933972254741) (lf 7896125297933001785398) (lf 48933972254741) (lf 48933972254741)) (node (lf 2039929) (lf 1117019159881777254) (lf 2039929) (lf 2039929))) (node (node (lf 86322065875085) (lf 116553870278667) (lf 91266444738592) (lf 86322065875085)) (node (lf 104466155389082) (lf 7896161319033439420456) (lf 104466155389082) (lf 104466155389082)) (node (lf 794701) (lf 1026926274868215872) (lf 794701) (lf 794701)) (node (lf 3309861) (lf 1103473179177041956) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9463472261) (lf 3375473) (lf 6493992579054663139336) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 1117018059967332363) (lf 7453340383171314171946) (lf 88859811084653856798556166)) (node (lf 8486466157489704943750) (lf 94566456442924) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805726941383) (lf 1080989262411497544) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187979) (lf 819747500218302504) (lf 7969786150348663422988) (lf 1187979)) (node (lf 97318390292645) (lf 8855301932278463594524) (lf 999913473465630800) (lf 97318390292645)) (node (lf 13893198023) (lf 8855401024664405458996) (lf 13893198023) (lf 13893198023)) (node (lf 1657386792662138960) (lf 1026938369496268886) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 117110136283269) (lf 918834388870463542) (lf 792716004769005590) (lf 117110136283269)) (node (lf 134152566751396) (lf 7896017203845363302440) (lf 134152566751396) (lf 134152566751396)) (node (lf 47834326425623) (lf 1008906378532306998) (lf 47834326425623) (lf 47834326425623)) (node (lf 3187075) (lf 1103503963624030216) (lf 3187075) (lf 3187075))) (node (node (lf 10671579287) (lf 954875276826345483) (lf 936859778536783904) (lf 10671579287)) (node (lf 105565935583390) (lf 92367433187368) (lf 105565935583390) (lf 105565935583390)) (node (lf 69825364418591) (lf 8486457142587358347328) (lf 69825364418591) (lf 69825364418591)) (node (lf 3522861) (lf 1103496269055787046) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1122439) (lf 3187075) (lf 792708308187611144) (lf 1122439)) (node (lf 22542605918217) (lf 7822176177757792567324) (lf 891809490222497840) (lf 22542605918217)) (node (lf 57729259970569) (lf 8412535051706494795828) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454243881) (lf 8855401037858544992332) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 3288473609) (lf 1080956278874701864) (lf 936825695286984716) (lf 3288473609)) (node (lf 3154468903) (lf 8412634117704157593628) (lf 3154468903) (lf 3154468903)) (node (lf 101553310987325458780586000) (lf 9150611980239078457396) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007267) (lf 9150666042126304673878) (lf 2007267) (lf 2007267))) (node (node (lf 14563860629) (lf 1116992772475125814) (lf 7969930271034297679894) (lf 14563860629)) (node (lf 135802505322647) (lf 8855256902879259574312) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061472918) (lf 9150620988537844842550) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244301) (lf 134699570495500) (lf 3244301) (lf 3244301))) (node (node (lf 2885984291) (lf 1008922874092453972) (lf 765702103586127908) (lf 2885984291)) (node (lf 5033746499) (lf 810742495758942252) (lf 5033746499) (lf 5033746499)) (node (lf 53332287299617) (lf 105561572720704) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391803) (lf 1103490773510832196) (lf 3391803) (lf 3391803)))) (node (node (node (lf 352267) (lf 810733704162213916) (lf 8191264170624869285896) (lf 352267)) (node (lf 57727649128457) (lf 7527082315773431414812) (lf 891817186803892286) (lf 57727649128457)) (node (lf 1679437) (lf 8855301945472603127860) (lf 1679437) (lf 1679437)) (node (lf 130857723248842) (lf 9150611993433217990732) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 10134659219) (lf 819754097556504628) (lf 7453340371076686266388) (lf 10134659219)) (node (lf 106114751766697) (lf 9150548916650155622428) (lf 106114751766697) (lf 106114751766697)) (node (lf 1080987069898670224) (lf 8412580088802280210486) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8121147495) (lf 136347898544218) (lf 8121147495) (lf 8121147495))) (node (node (lf 85232590957989897410068490) (lf 105562445135936) (lf 7453367395972985421850) (lf 85232590957989897410068490)) (node (lf 8120705065) (lf 918826688061177896) (lf 8120705065) (lf 8120705065)) (node (lf 136904298930391) (lf 954865384040333370) (lf 136904298930391) (lf 136904298930391)) (node (lf 3227927) (lf 1103500666028621846) (lf 3227927) (lf 3227927))) (node (node (lf 29140078370853) (lf 1117010364392734806) (lf 972867686445547556) (lf 29140078370853)) (node (lf 55531042054213) (lf 8486322023603420708908) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892579) (lf 1008918473160097864) (lf 1892579) (lf 1892579)) (node (lf 3342663) (lf 1103503968992739416) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286739) (lf 3244369) (lf 5534653800828964536328) (lf 286739)) (node (lf 88253503491431971867082756) (lf 123151745499147) (lf 7453277330577507614758) (lf 88253503491431971867082756)) (node (lf 125907840311491) (lf 7822284272944942678060) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 963886874261880904) (lf 1876069) (lf 1876069))) (node (node (lf 1663115) (lf 864776899422322716) (lf 8781587002582412951560) (lf 1663115)) (node (lf 97318121808009) (lf 8412526031313100505116) (lf 8781560010671462629438) (lf 97318121808009)) (node (lf 5167947789) (lf 963869282075738164) (lf 5167947789) (lf 5167947789)) (node (lf 1974509) (lf 1080976069211586636) (lf 1974509) (lf 1974509))) (node (node (lf 12013723795) (lf 98960878764043) (lf 8191264177221939052564) (lf 12013723795)) (node (lf 132503030833297) (lf 1080949679992815644) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107619411) (lf 918834384642572342) (lf 6107619411) (lf 6107619411)) (node (lf 8523800631) (lf 8855473106447699329120) (lf 8523800631) (lf 8523800631))) (node (node (lf 711654513434574986) (lf 1026926277485690944) (lf 7674755346455666966554) (lf 711654513434574986)) (node (lf 1531963) (lf 1026913080728682536) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 1116994970223067194) (lf 16711885013) (lf 16711885013)) (node (lf 3195163) (lf 1103492969715548186) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7158066364012550996100) (lf 3457381) (lf 8191029983444245594120) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 1035951068658057312) (lf 909818391173873702) (lf 125905692565637)) (node (lf 98530627489893313900199942) (lf 9150503889449974857772) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029942616103) (lf 125351037190216) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7526974222789667537028) (lf 1026906486007955484) (lf 909804095509102604) (lf 7526974222789667537028)) (node (lf 837764100167843978) (lf 7822257242551085383708) (lf 7969903275824812474438) (lf 837764100167843978)) (node (lf 6376005711) (lf 954862083089530932) (lf 6376005711) (lf 6376005711)) (node (lf 110621361578709332299202606) (lf 8855446078252865290324) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 117108525670547) (lf 1116991672695062580) (lf 7453223278585886048278) (lf 117108525670547)) (node (lf 12148170899) (lf 774711499716657192) (lf 12148170899) (lf 12148170899)) (node (lf 1098997070630109380) (lf 7896161326730020814902) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16712122612) (lf 1103466580228128776) (lf 16712122612) (lf 16712122612))) (node (node (lf 1302559) (lf 125353386082376) (lf 972881979022753824) (lf 1302559)) (node (lf 69823350956087) (lf 9150539916047970631720) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826911) (lf 7822338327135587500096) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 1103490771363348516) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3539313) (lf 7010510420318724866056) (lf 11074117765)) (node (lf 127004935774371) (lf 1117019160485757030) (lf 7674755355251759988778) (lf 127004935774371)) (node (lf 48933703852103) (lf 9150611975841031946284) (lf 48933703852103) (lf 48933703852103)) (node (lf 1108016365720846502) (lf 126452293746760) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695883) (lf 864783496760524840) (lf 7453367388276404027404) (lf 1695883)) (node (lf 130304007577741) (lf 963856087936204828) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 1035926877187555380) (lf 16040845519) (lf 16040845519)) (node (lf 132507057660081) (lf 8412724221582542372950) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10256777044239291965446) (lf 100061598367755) (lf 8781505945485701529622) (lf 10256777044239291965446)) (node (lf 3691405351) (lf 8855247895680004816936) (lf 3691405351) (lf 3691405351)) (node (lf 103367511432038939215052822) (lf 100064014581814) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293443) (lf 1103466580496564236) (lf 3293443) (lf 3293443))) (node (node (lf 14966841503) (lf 1008918473160097803) (lf 972891874627551264) (lf 14966841503)) (node (lf 4362592289) (lf 1008898683964227624) (lf 4362592289) (lf 4362592289)) (node (lf 1008928926440472734) (lf 8265105220901695832128) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3309873) (lf 1103492970789290026) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740061023700435124228) (lf 3408255) (lf 7674728314962298044424) (lf 9740061023700435124228)) (node (lf 2751782921) (lf 8486258964412544385052) (lf 8781560002974881234992) (lf 2751782921)) (node (lf 99135754527527676485877828) (lf 837768491569725492) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129454227529) (lf 1035940071327088716) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9731940489) (lf 810742500255236140) (lf 7453178241490100633620) (lf 9731940489)) (node (lf 7449600047) (lf 954848888949997596) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573325) (lf 1080962875072053300) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023603) (lf 1080987063388209242) (lf 2023603) (lf 2023603))) (node (node (lf 14496743572) (lf 1008908580172857402) (lf 855768595756744730) (lf 14496743572)) (node (lf 1107986125593821334) (lf 864783492264230952) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526426882133) (lf 864793387868880954) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244303) (lf 1103489670777962516) (lf 3244303) (lf 3244303))) (node (node (lf 11476967587) (lf 1080980467862077524) (lf 855774096133701668) (lf 11476967587)) (node (lf 13624729795) (lf 8412526040109193527340) (lf 13624729795) (lf 13624729795)) (node (lf 15101313232) (lf 8486529200181396406336) (lf 15101313232) (lf 15101313232)) (node (lf 3211583) (lf 134703328591940) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 7453115184498247565320) (lf 1204357)) (node (lf 125905424130211) (lf 126450683035655) (lf 7453340380972290916390) (lf 125905424130211)) (node (lf 125907840311429) (lf 9150449846254446313516) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603338648727339044) (lf 1035944469373550664) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 81000833945388945089052676) (lf 85771235688476) (lf 6051198665889813790732) (lf 81000833945388945089052676)) (node (lf 96768366002312) (lf 6863008536317934354460) (lf 7674737355146901635140) (lf 96768366002312)) (node (lf 130306155323589) (lf 1035926877187407924) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177957) (lf 8486466160781729382484) (lf 16175177957) (lf 16175177957))) (node (node (lf 7748434236364146507923) (lf 954862086109429812) (lf 936830093333495828) (lf 7748434236364146507923)) (node (lf 132504104607889) (lf 8486511165991677591580) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916691) (lf 1008906378532159542) (lf 14295916691) (lf 14295916691)) (node (lf 16712130791) (lf 1117015861346893920) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286173) (lf 1116998269764829248) (lf 8781559990880253329434) (lf 1286173)) (node (lf 1414162721943142426) (lf 92367433039912) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232909840411) (lf 9150666026733141884986) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178785) (lf 134703328296992) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483101701) (lf 3408231) (lf 693629116385280008) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 1117015862219309152) (lf 936839988938145830) (lf 8412490009117514285188)) (node (lf 127007486173379) (lf 954857687458938924) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563847118798886) (lf 8456454216) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 139275) (lf 1116978477548142603) (lf 738667311682322444) (lf 139275)) (node (lf 24741897609229) (lf 864776895194464284) (lf 972886378143219782) (lf 24741897609229)) (node (lf 7449731147) (lf 8855392017465150701620) (lf 7449731147) (lf 7449731147)) (node (lf 16040911055) (lf 8855464092651374805076) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295474325) (lf 864791193073483830) (lf 8191102048734865047574) (lf 14295474325)) (node (lf 12550824099) (lf 9150359772062875484200) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 8855392018564662329398) (lf 1761367) (lf 1761367)) (node (lf 1999084) (lf 1103478674856214536) (lf 1999084) (lf 1999084))) (node (node (lf 6375612447) (lf 131950455947336) (lf 999906875724562464) (lf 6375612447)) (node (lf 96114251527134608588390430) (lf 8855401018067335692328) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690001999) (lf 8486421113790339317824) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244331) (lf 1103503965503078436) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 7674593206973476683784) (lf 13221798021)) (node (lf 1035920284480454790) (lf 1117024658312331376) (lf 8781559999676346351658) (lf 1035920284480454790)) (node (lf 48933166964745) (lf 7084369478396991160372) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870067985174806694) (lf 954875277229064268) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 927828394321723526) (lf 954855489039663144) (lf 7674737324360576057356) (lf 927828394321723526)) (node (lf 1062946280693907596) (lf 1035913683047874588) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62127843434569) (lf 8412724202890844700724) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507124760752) (lf 1008923972731666518) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 12282224791) (lf 1008906381418037302) (lf 7674737329858134196246) (lf 12282224791)) (node (lf 3691307031) (lf 819747495990444072) (lf 3691307031) (lf 3691307031)) (node (lf 122609976631495) (lf 9150593966940080570422) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211529) (lf 1103475376589717516) (lf 3211529) (lf 3211529))) (node (node (lf 10625612834976808796176) (lf 1117004866834595916) (lf 6494001601647080685604) (lf 10625612834976808796176)) (node (lf 12953567408) (lf 1026913082473742376) (lf 12953567408) (lf 12953567408)) (node (lf 122609909481630) (lf 9150548936441364922432) (lf 122609909481630) (lf 122609909481630)) (node (lf 3473717) (lf 1103490772168654896) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9740205152083120300038) (lf 3539327) (lf 7674737322161552801800) (lf 9740205152083120300038)) (node (lf 26940786647049) (lf 7822194192156302082076) (lf 7305793463174249873470) (lf 26940786647049)) (node (lf 99739700883462732043010058) (lf 7527136372163099492404) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 57731139051561) (lf 8412724216084984234060) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 14026940553) (lf 918828887084204043) (lf 81370840039444) (lf 14026940553)) (node (lf 35737416605737) (lf 8855392004271011168284) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085556881) (lf 9150422830154240180278) (lf 123709085556881) (lf 123709085556881)) (node (lf 1108019663920054450) (lf 1080989262411497562) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1269787) (lf 105562444988480) (lf 8191102050933888303130) (lf 1269787)) (node (lf 8120623157) (lf 864783493472190504) (lf 8120623157) (lf 8120623157)) (node (lf 53332287332425) (lf 1116994970222919738) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178773) (lf 1103466581167652886) (lf 3178773) (lf 3178773))) (node (node (lf 12013854883) (lf 1117009265149542484) (lf 891802893152731172) (lf 12013854883)) (node (lf 15235375299) (lf 819749695013699628) (lf 15235375299) (lf 15235375299)) (node (lf 6913040483) (lf 9150620994035402981440) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 134703462809670) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 5682272789415183171592) (lf 1335431)) (node (lf 99517413531813) (lf 131950455947354) (lf 7453367402570055188518) (lf 99517413531813)) (node (lf 1026932878448541828) (lf 94564040376364) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130307497435301) (lf 117653784674376) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 95118293082253) (lf 963856091224653852) (lf 675616916899020812) (lf 95118293082253)) (node (lf 10994466657705893576714) (lf 7822239228152575868956) (lf 7969903274725300846660) (lf 10994466657705893576714)) (node (lf 1062963875027697860) (lf 7822338320538517733428) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906676909) (lf 1008922871206723668) (lf 15906676909) (lf 15906676909))) (node (node (lf 46732801122309) (lf 98965106933812) (lf 8191048005539336503318) (lf 46732801122309)) (node (lf 1080969475564863632) (lf 8486529180390187106332) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 5704933445) (lf 1116992771199664182) (lf 5704933445) (lf 5704933445)) (node (lf 16577781943) (lf 1080989263351119972) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944730714125) (lf 112155286896651) (lf 909817289648668704) (lf 15944730714125)) (node (lf 102816351084699) (lf 8412634124301227360296) (lf 102816351084699) (lf 102816351084699)) (node (lf 745549) (lf 963875879145504832) (lf 745549) (lf 745549)) (node (lf 3293473) (lf 134704670638112) (lf 3293473) (lf 3293473)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 936823494652723208) (lf 4630618117)) (node (lf 1368103) (lf 1080989263955099748) (lf 7453277332776530870314) (lf 1368103)) (node (lf 1035941177349128326) (lf 1008900880974168108) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143526599) (lf 1117015860944044104) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647199) (lf 774711504212951080) (lf 7969759128750899150860) (lf 647199)) (node (lf 1351106279510458380) (lf 864776896402423836) (lf 936859780147445834) (lf 1351106279510458380)) (node (lf 14027448519) (lf 8265105214304626065460) (lf 14027448519) (lf 14027448519)) (node (lf 62129856913457) (lf 9150666041026793046100) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 99516339626117) (lf 100064618414134) (lf 7453250300183650320406) (lf 99516339626117)) (node (lf 3557072917) (lf 810740296735686696) (lf 3557072917) (lf 3557072917)) (node (lf 52232775720983) (lf 8265105215404137693238) (lf 52232775720983) (lf 52232775720983)) (node (lf 1720444884563509310) (lf 1103492968507588616) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 4228112407) (lf 136348770959432) (lf 972886377069330464) (lf 4228112407)) (node (lf 105015911309471) (lf 1026913080728829992) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825364451415) (lf 954868680159297600) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391789) (lf 1103489671985922086) (lf 3391789) (lf 3391789)))) (node (node (node (lf 188423) (lf 3449251) (lf 7453250292487068925960) (lf 188423)) (node (lf 1384489) (lf 7084306414808068325404) (lf 855780693203468336) (lf 1384489)) (node (lf 44535120437257) (lf 7896026217641687826484) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731273498665) (lf 8855392030659290234956) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3288473613) (lf 1026913083346157608) (lf 909804097522712588) (lf 3288473613)) (node (lf 3288719399) (lf 7822338307344378200092) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192781) (lf 1008905281033994292) (lf 62128917192781) (lf 62128917192781)) (node (lf 811059) (lf 1026938371241181270) (lf 811059) (lf 811059))) (node (node (lf 118209782210711) (lf 1080963975456096310) (lf 8191264178321450680342) (lf 118209782210711)) (node (lf 105015642841239) (lf 819747497198403624) (lf 105015642841239) (lf 105015642841239)) (node (lf 8191327264458147414166) (lf 9150611981338590085174) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326217) (lf 1103496267310956556) (lf 3326217) (lf 3326217))) (node (node (lf 10625756967207516209168) (lf 116554273030155) (lf 747687705076613156) (lf 10625756967207516209168)) (node (lf 1581232) (lf 1080956278002286632) (lf 1581232) (lf 1581232)) (node (lf 53332690018337) (lf 1035933474257322048) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277113) (lf 1103489673596534846) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1138699) (lf 756690508633669660) (lf 8781541966586139164680) (lf 1138699)) (node (lf 57727112224777) (lf 6715425576528734748700) (lf 882809987549134910) (lf 57727112224777)) (node (lf 13758980291) (lf 8265006135112823734324) (lf 13758980291) (lf 13758980291)) (node (lf 66527500509225) (lf 1008918475173527628) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1543675923) (lf 819754091852234759) (lf 747678908983590932) (lf 1543675923)) (node (lf 62126769446953) (lf 8265105201110486532124) (lf 62126769446953) (lf 62126769446953)) (node (lf 1008921229322190992) (lf 7896071254737473241142) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007221) (lf 126452293746778) (lf 2007221) (lf 2007221))) (node (node (lf 85231410240267290920763402) (lf 963875882702389312) (lf 7453340374375221149722) (lf 85231410240267290920763402)) (node (lf 4362510377) (lf 8855301938875533361192) (lf 4362510377) (lf 4362510377)) (node (lf 123709622509781) (lf 918836587021303866) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293461) (lf 1103486372377247766) (lf 3293461) (lf 3293461))) (node (node (lf 8338730055520019054755) (lf 1008923973335646294) (lf 909817291662245924) (lf 8338730055520019054755)) (node (lf 55531042021443) (lf 819749696221659180) (lf 55531042021443) (lf 55531042021443)) (node (lf 1876195) (lf 954875276826345544) (lf 1876195) (lf 1876195)) (node (lf 3162439) (lf 134703731245130) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597579) (lf 3514795) (lf 7231799291609604079624) (lf 1597579)) (node (lf 125906229469349) (lf 136348770959450) (lf 891803992664358950) (lf 125906229469349)) (node (lf 1630279) (lf 8265060173910305767468) (lf 1630279) (lf 1630279)) (node (lf 9003074083391570215076) (lf 1080981565829988424) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112710479093893) (lf 1008892084880637959) (lf 8191048000041778364428) (lf 112710479093893)) (node (lf 102815948431523) (lf 8412535038512355262492) (lf 8191327254005001420868) (lf 102815948431523)) (node (lf 1062963875027648652) (lf 8486421107193269551156) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 62129856897103) (lf 1117009263874228308) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10537312403) (lf 1026919680415924276) (lf 82470351667222) (lf 10537312403)) (node (lf 3959873587) (lf 9150666010240467468316) (lf 3959873587) (lf 3959873587)) (node (lf 5704818709) (lf 918834385582129206) (lf 5704818709) (lf 5704818709)) (node (lf 8121147497) (lf 1117024657439916144) (lf 8121147497) (lf 8121147497))) (node (node (lf 86321998758028) (lf 117656804573256) (lf 909820588183601184) (lf 86321998758028)) (node (lf 102816283967642) (lf 954855486019764264) (lf 102816283967642) (lf 102816283967642)) (node (lf 794653) (lf 1035933474257174592) (lf 794653) (lf 794653)) (node (lf 3162407) (lf 1103475378200330276) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3408241) (lf 7305649318299359805448) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 1117018061242564708) (lf 7453367404769078444074) (lf 88859811120682653817520134)) (node (lf 44535120453701) (lf 8412724198492798189612) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726941351) (lf 1117018059967332424) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187975) (lf 819747494782369803) (lf 792710507210866700) (lf 1187975)) (node (lf 97318390292621) (lf 9150449837458353291292) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 9150548929844295155764) (lf 14966972619) (lf 14966972619)) (node (lf 1657386792662138928) (lf 1035945568885227606) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 7822230220957683957892) (lf 954863185621057590) (lf 7305766419586253045782) (lf 7822230220957683957892)) (node (lf 134152566751380) (lf 810740297943646248) (lf 134152566751380) (lf 134152566751380)) (node (lf 52232641372183) (lf 1026920777310224438) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195139) (lf 134699302060040) (lf 3195139) (lf 3195139))) (node (node (lf 12819095707) (lf 954875280517398604) (lf 972888576092618784) (lf 12819095707)) (node (lf 105565935550622) (lf 8412724196293774934056) (lf 105565935550622) (lf 105565935550622)) (node (lf 105784551419033653416149022) (lf 8855392024062220468288) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178801) (lf 134701315325990) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1237127) (lf 3219847) (lf 7453340364479616499720) (lf 1237127)) (node (lf 57727112241189) (lf 7895963154052764991516) (lf 7674755358550294872112) (lf 57727112241189)) (node (lf 57730333810761) (lf 8486322028001467220020) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500755017) (lf 9150548943038434689100) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5435957257) (lf 1116985075625295912) (lf 972854492306014220) (lf 5435957257)) (node (lf 4228243499) (lf 8486421093999130017820) (lf 4228243499) (lf 4228243499)) (node (lf 101553901283135817486237712) (lf 1026919679543509044) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007251) (lf 1080981566769725526) (lf 2007251) (lf 2007251))) (node (node (lf 14563860617) (lf 100064618856502) (lf 8191291199919214952470) (lf 14563860617)) (node (lf 135801968320663) (lf 9150404808059149271080) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 1035927978309894198) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260685) (lf 1103464382010146836) (lf 3260685) (lf 3260685))) (node (node (lf 2886000675) (lf 1026937272333533268) (lf 7969786163542802956324) (lf 2886000675)) (node (lf 13356277955) (lf 7527082324569524437036) (lf 13356277955) (lf 13356277955)) (node (lf 12986944728738332016672) (lf 8412724209487914467392) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3440955) (lf 1103492972534120516) (lf 3440955) (lf 3440955)))) (node (node (node (lf 614411) (lf 819740903148535836) (lf 909801898499457032) (lf 614411)) (node (lf 7046766601) (lf 7822230220953321111580) (lf 7674755366246876266558) (lf 7046766601)) (node (lf 44535388921925) (lf 9150449850652492824628) (lf 44535388921925) (lf 44535388921925)) (node (lf 130857723248810) (lf 8855473095452583051340) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 10403094675) (lf 864790093561856052) (lf 7453367392674450538516) (lf 10403094675)) (node (lf 97318390276241) (lf 963856090620674076) (lf 97318390276241) (lf 97318390276241)) (node (lf 1080987069898653840) (lf 8486367065097252634678) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8121147479) (lf 8486529217773582450784) (lf 8121147479) (lf 8121147479))) (node (node (lf 87421711769747) (lf 1008911878707740736) (lf 882790196339834906) (lf 87421711769747)) (node (lf 1405158271735988264) (lf 954855485617012776) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 15101272279) (lf 8412679170193105797178) (lf 15101272279) (lf 15101272279)) (node (lf 3277079) (lf 134700241584150) (lf 3277079) (lf 3277079))) (node (node (lf 55528357437477) (lf 1117010364661170262) (lf 999889284209819684) (lf 55528357437477)) (node (lf 46734143692805) (lf 9150404810258172526636) (lf 46734143692805) (lf 46734143692805)) (node (lf 15504007363) (lf 1026932871938015304) (lf 15504007363) (lf 15504007363)) (node (lf 3457353) (lf 134704670769240) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p37110 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dd2a1ec0cf01d206923fbc7f70e9950ee9be87f8a87318b4a1bc84b105d50d69f181d4a8670154037543185ba4d62401c85f100550be04280cea85b0c1c067542b8afe17aaa14c45709b9509e27686d0a84b01bc9d781d4a8471744271542186924d62a0fc00300cd507625c85cea8370a740038176a833030c18c541780560242a0ad3ad0f5d1db63b680baa82701540a25411a75a201aa07c763017508d611a823c9097218442586d8a81b03749b5540b80aa09740178066a8130e241d5540787be10d2a02c0db04c60b5c9b5540380aa00c422e8068a8030f2417d53ff825a0692353c5d909c50ebe0d380c10e621a9c1d786b307860c629b5c055273620643d3823b000e000c9b5539b80aa1d543c0939aa71b4e349ac47eb906e1faa9b7c0bb26de07529fec3c305520c429fdc0fb036201f41c4835302ee4fa49fcd3910f114dee00480bb26f61cfa9fbc8190f654fd60d9807b27e91ff63f787fca7eb0eac0bb87ed10321e323b3c76701754fce3b280baa7e34ebc0e753ed80aa034c9f653ef81820c429f6c08d00d24fae9d6875ca7d303ec0a153e790ce1f7643087dca7cb015406d81ab039e050c9f1d3910f254f8641b87b0a7bf017401f80ed00e94f7604693db8f6620643b053d981d20b0c18853d7810203a416193a2a7ab0e841e9481790c2205a436d3910f5d215642b88548ed71dac05d48139026207c436480b90c2202a9e9c57f0bc94f4618e838ca6131eac98482f8a79f09241b153cd83860d9a9e5c20305754f2638285b10e6d4f1e0df83c0a78b0c7c1d4838c90c721944319332a78730ec2db8c34a78312ec06753bf898e172a9dec0e70e914d4e06080c526a54eee14b93b981764dec3d653b790ba1eaa9dac1c7019d4ece1e182fa8487077c3158242a763213c3d153af8f264eb64278750a703016413193808fb721943ed53ab819a0f023adc85f0eb54ea696a8820a74f183c9b0c6d926c220829d2c0eb2747011c052539d80fa01640ef939d052e1e849d0c85f0f5929d625b80ce8ff701649ce47678ec621743ac4749810200f4052473d94ea2a241018b16800b1e7c3d3873d0e921d343fd800480d71d9c05d4005800a01aa9cfc7a710321fea9cec1df04794e369c687a488570f7429f842aa71f015c9c7539b80ce00040a15399811a0be49cbc75b272b217c3e05393810e12d4067538fa71e02ea9c8c84f0ef94e3e3b4938da602050a3e3c7490f8d00160028428a71721743bc474180ae1d029aac057005e036c03380bb26aa1d329c4c8370f154e1e41e86bea70b0f0c0e75367a6ce1e7a9c1c1b102854e060168066a6ff21743cf537d90be1e1a3fbc85d0fed4dee42f8764a6f30d141e053778f1e07429bac07d05aa0f2c0709370a6e7016413083cb0476073c3cf885d0f1d4dc60e780bb26df4d543c7474382b606820c4c08303111d0607d80bb0ec61d943b3873d0e821d0c3c787870efa07440bc85a902894db63bf88370f494dae0a1806726d31de49b3c85d0e994d960e781190f224d8e42f8770a6c32194424535f80ae050a9aec7490f4d4d6e07181ce846b1e9c05d87490ed508b6116801104690636041818ca6b3077c11d418d820a06329abc2f901761efc9aac85d0ec54d4e02280a4a6a303041e0534f80c20794126530fa61e1cd29a6c06103ca093a421c86b0d7e1d2e3a58842a697169c2f353498df61cd496bd2d70e454d1e02192eea68b087c19e5343810606329a0c71902a60cac1b247298dea15e439441f183de07c4377533f8b0e4c7299ec6f50e5d4cee26c86c2a67301cc0b5533782a60d9a99ac6fd0cbe1c8a999c6fb0e6d1f2e43087caa66304b4996c6f726594cbe38484230a814cb6190833ea657071c1de53298e264c725f3c37917cd07a60f48026a64f1c4437885810e514c96023822ea64704bc0d053218dea142c2bd812f0a514c7e37a8323026a0cfa98ec6f10e51213642686d8a6371bc43878726902b219440a480f90ca203a3e6c8570f994c661ea9317861e033a98ac09903454c4e36e872e8feb1a5420584968807100c00487f510ba1cea988c733261f1af427fc86310ca20f227ac4f5018613fa2aec3e70ab90cf637b833ca61b2e4472c866d1ca5471e98691b70892471a986c45f089a46d2985d30b21061124838530ba6064214226906ea61321743df530789860714982c5530b8d4c0e22f844720e94c0641b877ea5ff0c8c19e52fd818e032c01341e983d207ac37752fb80c612f421a472580c61c94387871108794be636492f7898e033a97ac6e30dd21562395c6f10e554bce02e80ed050e01d22aec087097a11ea2abc55d0dca155a975c08707c24baa978c4b70b93018c1ef84368b8b172406685c4a5df01740778074a5db017425b8436a5d7122425a847aa5d312dc21a52e78452085401352e583da0a9a971c8531047218441152e18d321cba96fc6ed0dca09241b352dd8dda1b940de81bf06c94b6e32092cca5b3040c08681a0a5af214496ac86510c54b4e0868186a5a314342878026a59f0bcc36152cd83da0952965d2cb0ad615b46cd52cb9b2e15d46e352c9a592342c2ba8d36a59315ac2b68d0ea58f4b1c1b9837d16b215ac5aa52c7a58e0dd467b856b19f54b1e5b6856b16e14b161b9837d16b94b0e6e78de50ad2368a960c2f305654afe26a84d91ce9) (ReplayFast.packedGroup 6 0x46940709177035248f40ef807b05ae039c0ad90fd079606440e78795106e1ec414b82a903421d223bec6950e5d01be3c6806f0f3e0b643be916d205a42748b9916904c601e415681df052e4e34a0f477d83661df402c87ad20ae42d48cf80dd04c600ac1e481930f674fc403347ad80f60b641c481df053a1eb413194208f5b0b6481a87b3201d1df603d82d9240641348cd90b1071203740c9802b055a1df23d1d015032e403a037c78d00de1e7e8ba9207069b48dc03d838905c6077c1a6476380f603e40c8817680df1e343bc805f05b201bc8b9920320ae06cc02c80dd04c6467c1e4876321f2011407e815d24920f3c1a48b4d05121e7c3d180eb248e1e9e2ee846128491e8e04080a50152063c34593730d0607643c2479f81020b2410586830f0b180c0134765892213e23b1c0dd03224fc49c043ad8d161cba05dc8450f7501be16c878d0ef202ec02c83ad205a45a406e8263035a0f243d590e702ba46241a493590f4e1e7c40c885d0eaa1e5c3e8806f03aa16e62ba8382875b077c03e82d907120d3614e87af109e1e8a05dc2d9209a45b48cd80dd03660e241e4946121ea057491180bb0182071491285d703aa1e543c38837031e1ec49cd40bb84f20b6406e81b307120f2402a807d069a0a74003800300ce1d343a8885d109e1d8c3c287e50f2602ec0be83ad03aa12842dc85d10b9648921a6c2790792037402a807d05b21ebc3d6884f10be1d443b287c10fce51a403780bb28020eac1d6846508c20d3435193108f570f240d6826301ba077c02c807d05b202049c0874d0ea2217442787630f561e4c3e180bb052e07540e7940105520aac268818f22d64e948c3546980aa1d943c887e701760eb42d981d4a8c306449ee47a38f464d6602c834928b64d62a06c0dd27015026249872e8f1b1e348ba9207246e0b8c03d81df07120a743d6885f0fce06cc1a4945928111e363bc878d281a5182a33c15b033d51868cf83c901c245cc0d9805905b20f3c1a4826102b643e46788191039e1e4c3ca884f106e1e8c3e2924d0482196c17d540d85b201f40ef9461281a42748b482ad052e1eb442f87c104c2507a3d9c0d7055a064c3d95465a8ca064c0c89092a8cb429c0cb90ec8f6701f41c4829d0f6620643b093e100020232a0fc2d9283d51860ef805905b250348b481ad01c20f241a49460a8bf1e8c4279454a81b077c03e805905b20e2414e87af109e1e8c1a4940ca8431ebc42787a300b20b64a10541f81c20f2417c541b8692517a9f0c07d03660e249f081768f1b0b64901916d00fa06cc1c4919b01c24e5485882ad03260a643d988190ec21e34a335395879203841c481b305b2039c9ca82a90e92063c9eec787039d4e8e2ec92248f0f01f43ca8791106e217c3d8878728354e5616c838901c20f240d9807d05321eb442f879102b6073c0c890f4a71b4e543d6477da7ba0a623bcd3a30ef2483c92a923d228245dc07d81b105ae01641a7826127191de63bc9175240e48dc89d807b07120b8c0ef829d0f5e213c3be93e88ef31de4a32941f22e644dc85a80d7233e0f240c9945d83664fa49f181cea83f0b6403e81df28ba507c88a5467811a00040bb545d83be01f402c82d906a6519c1a981df00fa016416c838928ba0a72a33d09d055a0a5ca2ed45d0f5d519616c920322da44b4858807d03660e2407d82ad05321ecc40c878d02ee511e0c9919a8ef3501ca2391730ef244da552c699092d1de60d9803d01ce0b6402e93e90ef221743c787bf233e03841e481cf031e1d241548aa505f1518e17d86592499511ea23911528c603848b4546386a606dc0ef805905b245a41e49461a8aa517642787a32819515603e80e70f261ebc0e78297031e0aa43a4544783be01f416c941f87120a743d7884f0f46016416c9457281b09849ac53e9836601641a993e8a80f45b489680570366480c1c480e705b250340c7939b280e1ebaa06d12d01f6015c0d9838900fa05dc3c49407909e1df4a2b93e8a7474e8ca309176a5070374033803124e201bc04082a9015211f4248927f09c2112c230928324f24a0403184c30a9220123fac025004608cc3fa813e900b019c018940724e11386a2384a70bb21d8c42e878f100a075417984e0a74750349039203209a45b489694570efd4e6e03e8081053a0a640ee82a92746474a3bfc1b301ba01541c4807d05b24fa43bc877f0efa217441b884f0e9a4e6c3d887e905320bbca04539b80aa01f49cd88190f66507c14e540da8ae0b8ca06902d22ea445406e826328a95036171805900f606cca06838903be0a743d787ad109e217c3d187e726b25174a04540da81a48da21ec0630879503617181b3226e415c131940ca7c30a743c5d3e10f151fb640c87eca8bf0b8c02c81b32812517c9ac545b84c2516aa30d20f24aa417c8a082d701ba098c9b5c1b1069e4daaa2fc7a3109e1fa2a2ec3c528b7099c82d5459878a0f1c8d1545786920d2c8965455836e4daaa29c85d0f09514625d849a828703dc0a1544f8046106aa26c023001e1062a25c0ed00eb017403a52f380824bca61dcbe318760de4604544983ca08ba9dcd3b90531511e07284a70175511632d93108ed31da405d53fb80b24fea53ac0f114e9510e07894418972033a3b3c76701212a9612b8074951f2a3c1d38aa4a87f057c2aa4775906e)) (q (ReplayFast.packedGroup 6 0xf2c97f811102c2056c911912d01f6078415493bd031e073c3c8879726fa1f1c0bc85b505f5078607d80e1079621940d482d500fa0be43c687c30f8a07840f193910faa1e549af814503aa0d44299856b0db20e143e48338a5ff466c1e580e103520b5487a8191039e1e5c3e382f924ab0aa435bc1a1277916d607083cb039e1e4c9c8805d00ae05149ba85b5244a071c35b4a758552063c9de486580fa0aac0ee878c907744b41b592da900b09e482647e7a42e1eae3d5872e8f7f0f941f186ee8f57011c164849501511dfe033936925b50f2624a872e869b0b5415580390533077419b8297040e1e6c3d7406f85320d34037925522ea48dc85d82df071206cc0ef829d0f624fdc9c487612346064c06a817b10ae00043b84369832e1fd2037c34d053201bc1a2836922e648f485a919f03660f240c9836104c21dfc82b802b0f651dfe13090b5233e0f248b9819301ae06cc0af81cf24921e4c3ea877f24991de60bc87718b2e023a1b4c29905ae0d34037834503be0da484e82ad0ee20a5a1b4c1df05ae0da43b8c7af2762098411d45b9a7624b921b4c29d052e0e2415690c0869b0a641b485b924aa0d348ba45b986d20a6403783450b7245cc91e90570366098c06e919f079220ec974913721f201140ae92490f4e491c075877100061ecc033818f0eaa1de4052477185ae08ec430937f031e1efc3b880a48ef31f1c3b8c2a9283d16e614c82d706d20164037834500fa16e482f9177234a098c06e883b03521dc4972914121fa4d7402f87550ed612840a9815d28662014940844f24f116e60ef82d7068a16e41319035205a0f241c492fb053a4e843f345b983be0b5c1a292e50f421e949ae93a10f2a1e643aa829d071240b48b480dd0f560f2441d81ad21ce44540ae943303aa16e48c44369853201bc1a2836924aa45d491b82df071206cc0ef829d0f621faca2c83aa86d30a6403783450ef20da48cf923d04c203848b981a907920b5c0ad90f90322073c3c9879727621f543e3824128c60e0a1b4c2d703be0da48bb9169079206b4070826128be4b921b4c26106d11fd607c885686d3077c16b92e50f424e8414e829707120aa48d293bd0352063c430436186c21b9c1b447e9a73e10a23bfc72107050a66037834522da483c901920707120b7c3bf90b1055a0a643d887eb078a4bea3bfd16d241e06cc90182df0712481c0378345010229d482680dd0efe44b402f919b07920eac43287e90fce43d43ea93a1008a03f414e829903b2001c0ee82a9004e4fd48e9818f273602b407587f5066609e41bf52c38f621fac1d5522d889648b253ad16d241e480c9039407272a466a270c0e509c10ebe25983ae90cb06a4a30486181c24dca3a0c1b50e811e9e02a87a68f1b0b543c647f580261fd242fc07927311d9e03c8766846b016411a400580b6001242ec1ab26a9215e16f93e08d4f037ca1444ad894e1a9a121c05b048510ae256842a909f01e49f647258de21c92426d2cb2585050e0d581429093018c53a48458356504a41dc1ab280920e603c9416906f0b749ce483388c24c0a033c05500cd01b602a806c80d30154034417780f605da11dc0590475024603c8090812b01e404a429b80fa0a6a14bc07d052d05e603d817882fb01ec0be442980b610a2046c079011911c603f8470884f016c213417b80f605ea11fc059047d08f602c823c84830164120414580ae05120a3c057028d11be03f846e811f01e4047409380f2024a14ec07d053911ce03f8472853301f414c483190ae2132412c8571061204642b8810903f215c41247b790c21eda3eac84f0fa91e6e427879a8ee7213c3b947f390ba503a39dc85d0e751fc63f987f08fc71fcc3f147bd8fe61ef240ec81f1039203640f880c9003207c400482d908a20ca3ffc8450ffd209e42288268db3219436c481b90ca20b23f7c7ef107520663f7881a90131fbc40447d9903220e23ebc8190fb11e7640c879c8f3320dc3eb4795906e1e5239fc85f0e7d1d1e42f87988db3212436c40098e8e00223a2c74500111cfe39f80088e771cec00447b381b601543d952fb871206cc16f83aaa5d301540d480dd04c600b40c887b2a5cb0164a1852db81f6015c9c1476383521d8a394c7110e514b4e03192e888f7021c23d40ad810202b2054c0810151186e379861a86831bdc1a052cd80c24b6a126c06104990956030825484a30184128424f80c2093a129c06104a50a9e04282a6a507021497245298dea14a221bc063086d056602f8158814f020405340a581020292055c0810155186637986188c431bcc310461d8de6187230fc6f30c3d14b637a852c8a4f1bd4293452b8dea14aa19fc6f7067d0d0e37b83428e4f1bc439347e581064b4a0c3c083030d061604181848317020c0c5443980c610e221dc063087510d603184348f831c3c98e47bb8dee4bfa3d6c3e725f51e7e03092cc8ea30e1c1dc46b7a44e1adc35d9229278248823a4c4a1019d01be3bc806f241e49548bb923d05ae01ec0ef91a501c21d2486082ad04c20f2c3c64749a4aa46940709177035248f40ef807b05ae0164040874920be098c3b890fd008a057494083cb0f1a0aa43d3927f01d64a0c0528751031e213c3c981ce8f1b4c2414b477181c206a407c8191005a4e043a7875110be213c3b887930236166c0e84749a4aa) (q (ReplayFast.packedGroup 6 0x441e17d81a704c2077c16b90e7254a5032430c15b00fa49543c642fb81c209841e5886522d6011c0ef807d0f1a0aa4430902d05f6439c94a80eb230e4ecc8c642fb81c20b5c02c802d281a1ecc3a687530eaa063c3f987950f8e02940ea82fb01d613448c3486184c2077c070807d07961e34154808105ae016402e80e7277a063c9ba886109420d3c88a91058386033a34fc19522d113863d7834f0b710b562a9843a832b078403780dd05aa09840d493a50386065413080e107960b5c0e7878f07ae505a16ac0dd03c201bca18869f04c606a407081df00fa0b5c270910707961e3415492950182030c0759155276651c488282d500ce50cc018844b22b2057494b92b9254e0f7ca3d5155a2aa4adc0ae92b4a56f098c070938d2866119495b538d83be0b5c952c74d26fe4edc972829d068a0e1c1e052958796011413180e105ae016405280a9031e4dd40e787b309421e4c3cb8031275a4ec43e394330ff60bec2108623099e4a5424884931fbe1cba94ad2950b924a929c1c4610bba50cc9d781d0a20f098c9b9510581c201f416b805927051ae6261843489c3098c9f881a901c2077c03e82d700b20f2c9b992e90f1a438487882a900be011c35c80eb22061e9c88282d5220e4e34a0042d583be038403e878d05ae016427085d905aa075235cc3cb01020294054818f26ea1ecca128031092243fa34fc0e104c20f2c4329041008e077c03e878d055206a416b937320461a7c0c78191014a405406180eb20f2057483d85dd03aa1e4ca1093b10d661ae43fd90810c461ac29edd3db25c91a7e1e5826101c20b5c02c9375039e12843c9879727621f1c3fd82fb0c461a7c35986b1210150c606e81e128b2520c130803d01ce50c40ad82a90556449c9de80a9025a51a2a41c1e104c24dcc0f05481a72251fe1a792daa8b3039c0f0826128b1078e15781e2a8fb0c741c541e1a2da0784901547b8aa610d2a3cc0eb05ba077c02c80290062496424880a905520a5c41b87af2742188c9d693f325e250cc210925aa8ef17740e8546d805a4d541e1946ca8eb05143a2d3010e8951ce25b84f6a8bf517c252806324b551b606f82dd28da019a3e4c2a90f914e0e3a687530eaa1fcca0b87950f8e0f0c9c154718f4e11841e1946d286551be1e1946da82e1d32a00c0d1018650cca00844b22020f7c2a48434a8d70f7c20a44cd804a105a16ac0d100b20b5403e878f284213343f953b381a2030416a84630d7650cc3a693b30ea951a634585b4a8c71bc439753e38bae14dc0e893e3028951869c5876ea8bf129c3a481c724c54e7e313862924ce4e7c92d545981ba07840ef803d28b2503e154940ea86303840ef9430a8b30384a18c07d07961e32a14c47d09bd4fe62d785ab028a4fe40bc54258942440c25393b5220d508606082d50f2e1e3c9d9c7c72766505aa0fc7af0f624ec43ca823b282b073c299c3450a6516d634185f70c0a08ca06ec1e104c20372164c2a9015103760f081df05aa0b2406e94150b6a429aa0bc1df26fe4edc3a8c23b053a0d143a845b5855a00ac2da5415859203740f081df05aa01bca0a9373223a070ca0b80eb237a05748df846128661d349bf93b704760a741a29420a82f4dcc88e80fd27e2465c023808101ba05748df941f055202a4a12834525ca4d743aa8067286600c42309416a84b4fc48cb804701024dcc88e941f055202a40e18f9303be5094a0491bca84b037416a846128661d349db829d28430e1c1eb83b8a83f070c02f80dd03be016416a807d052e1ebc9fb8749275a4ec43b59433047606d42278345238246cc2a98158a82f46f424891aa8f1705dc3c5829ca82b0b240f081df05aa01bc876940d0e9a4dfc9db823b053a0d141c39373223a504e0e183c0a81f06840525407a6ce4b92a02c4912205500606e940d00ce00c487f53f181ba0b5415587c48ec316e43d742c98ec2035c16490a6a7db0aa4a0480a8a7c3124c0545395a6e64e529ced37322a91d860f081df05aa0b248539035055a0a5c9fb8761069a429ca32939d21d91e8e80787a3273a40529edc7a50f320dfa9d2d37321294e7e26280cea73b00cc04642c983c20b2481a834d82b64e62164d0350d6e43b41a6919705923e4c3975399a6e644728a6d2ed22994e567bd872ea7033deca049154a6e70d3c402d2e526da4b6a0f0d19b03c2201412b826d23a601041e580e103520b5490b90b10326073c3c8875b27420ab40468003052d485e07380748ecb03ec0d4875d0eb21d7c9c894530f2a4d7c0bb81cf068a0e1c299c3c3077107868cd80e103c24134299805501c206a416a807d079621948e9804726e60aa49c08031242e1d940c780a501d6488497f9433271b1d343a987550fe61e543e3938383aa134417d47658796015407082d526ea073c25087930f2e1f1c17d86b30eca4eb4a194765a5fe1d929c0c05501c20b5403e80670f661d343a98755031e1fcc3ca87c7014a075417d80eb09a248829b9c2d500fa0be43c687c300064d669d68066a6ab06a40c8802d0f654c260759303892202a297fc463244d217e1ef84188ecb488407587648f934fdc14b47c583ba00bc2dac297282a019a0f0d19b01c201bc0f08533a162064c1e582ad05aa01f442f80030f190d4634682ce83c700d40ee808d27b60a5a0f0d19b01c206a416a808101ce) (ReplayFast.packedGroup 6 0x483c16f8389108a468c90387590e9a095c046806905524bfc91080f1233645541e183109f771b1c3974845a2da05dca2390b08fcf0b1439742d584fe489a0bbc0b9209a3eec03780e902ee095c13991d3008e0b520bbc06f01d2020405c904d22da480c7dd919b01b643d4903920f02ee00bc01887e723a505de06d81a900aa01ec3d9806707861d343a993ad2716514c3ca81d1244644b407d884525b605dc0bc85a9068a0e1c91281c70771488e02f81c3019e128403582e124521d1c97b93a32441481e8d1874d00ce00040018856a3470e2416f9453276e468c003829ca1eb03a40c7819121ea011405282c71f761cba8d1c389036605da883c2c70e5d02e603780b9220e09d4913483b85be0e241e39154903305dc1c383bc8f3703b401e8074846b0ecc06741dd858a1a0c37581eb0bee0cfc11840b9a2da480c8cd80b9216201bc0ee9106840f007443b812d045608c416282fa83bb03540c981a903ba00d415781e3011a20643ae875f21ea4e443cd879502b6081c41d81ce817301bc8b69203233608d490781a901da01747dd8081007a14cc8e981dd017202cc0719221053648948d1815b02c244b491180fb0a6e05143bd93a127da0a5a8d1cfbb0a66474c87a85d78072495414c429b838e510a05ccfbb0a66474c04081a901da017405c829b05c248a440c90f502b60584896922301f64f8c2eb481983ba03e401c833705921dbc3bb94530f3a1d8c14a82068a6700f4076828705ab0b0c18a905b01510a6e05c8081035203b402e81dd053643d40ad8161225a488c07d853327c6128416a429b835203e4164876f26c6514c3c881790b26074205cc081035203b402e807b031e06449de93d721ea0aa48e9815b02c20774896922301f6468c05c82e124520a6c2ebd2250b7f071c97b429b81f606a429b85d7028a1dec3c193a110320a6c0ba85bea347015c14b87af27424e449f98145094214dc16ac2d5019d45d63588a758bfa1a0a299c1a900f6015c07d87410fe61da43c592250f1e4c041c381c7039e14cc96d423585be0e241e382352162064c06a9154846b0f1c1c482df01da45d411a90f502b644b4a2b80fb27e908d601e838901f21d8c53a88570f12474c0ec80030ee60a1c11a5175878e0e2416f818f03224e6c87a87b102b61faca2b92faa2ab06a49ee479780661e5a89dc6ab019d441e97991d2a1f70a1c9ec50bb81520c5c82dc6910e5d29d60ee82df01f200e442b8a7505310b560e39224846b04641618333045502b635a87fb0d4a1fbc3d4406f815a45d491b920705ba01bc11a905b28b64dcc89d81c3234606a406d82d521761d26015819300ce51bc3d942d581b606a40e182dd05aa03ac92f946d28e243ec0ae926085ab020406d81a90386017c03d82dd00b20b5492d87490fe61d34033943328f2112c92f42d58102036c0d4807b05ba0164883925f28f21d1c03392670e9a0b543f9510781b606a40e1807b05ba0164a36945f21f61dac3f980fd26ba1d349729433068a11840ac854d24c1219607e815885ab0b7405b84b328f2498c03382d50e9a188c9bf87fa8e8f070c02f93c0846b02b4903823504d2499211ac0ad2346481c91b917500de4dcc89d823501a2035485d815b22ea00f4040923726e644ec0e1805d24ca4e7ca0788368e4b077c16e805900720b243b7937f0e761fec1ec8623086d08d6903917526e644ec8d181a903be01ec16e805902b643ec07c81910f160e1c432819f046a057c93080c301de01cc92f8a590bba114c22381d124b2496c3c783df0fe61d1c21a423582b643ec0af926110ca42ec01981c300ba077c16e9265046a1c9492d844d111e1d2211ac05927e61fcc11a93630f1e4e7c08d81d10ade223a392d26124ca1c842509107003e1c9445848658386017404080e710c9441e0e1874890cb0b7402c87490ed61fcc9ae878f282a4b923e3c1d1011e1f0e3ad87908f4f010403a4797855e0a623a3c4a5094e496c2a99262859300e419b811883c31efc20c40ad83c202b4130917300de467c0d483cb0e8e415c16490b50f1b00ac0c987b285930b5c13080e103520f2c9b5913725d243e43c69247023a0b223c6c7a702ba4922164c0e101d61e340c781cf0f661e5c01887c7247e0be424882c88f1b03ac05280a70552124417c923f0f8600c49ac4747a33e45cc3c69173233e038416b826107961d1ca3f91370352064c0e787930ee61e443ad819302b643e407c803310c3023c2d0811a8f1b42d4073808105ae09841e5874728fe44dc0e1805d0352038403d805902b643e40c881cf0f1e1d243f94747835203843c0938b0f8e1e3c17c81cf0552063c0c993bd21691a7e26386b089bb0f7c21a43f786ba0d5c37742d589860b5217dc5f70d05047603d805900520114023804900ce43e48ec923f0e9e03e40ed833726c61d1c39f811d07ee08220e4c5fd0c9506561a792db26da090206ec6870d0502b60f081df015a0ab406b807d01ba09843c683cb22d103760f081df05ae02b415682970f621e5406b80dd0352064c1e581ce815b07840ca8261213a077c03e806f0d3e03841e588650f1a45ac154804705f602dc0d5911510c240b4883929501d6461c8aa818f039202b423e815d23121184a19941109b94a567c380a50152063c8aa9409230d45560ae91890bba11840eb93af2865)))) (q (q (ReplayFast.packedGroup 6 0x46221a6c2dd03be4ef415484e1052d078e0f180c1018603b407480f1201e40d483c8193069a408c41d81a905ba16d41e194170ea21e3c25284a703a241b483e85d1260916d60d482dd22aa073c1c3879327620d4e9bc92e4869b06a416e81df01f61e2c1c383bd0352488a0f1c34d10760d3481a81a905ba223c81181c300be0d4c807819303c6468c820800d003e031c896907f0f4647cc1e19417062e1e3c2da81d102ba41ec2ee90790d8e1b1434051f383520b740e7879327621fec3118629086e41b23d1c19303520b740ef82a905fa0a5ca0b941f0eb20e1c04680010f150d4e0d482dd03be01f402c80812346033c1a982948b6b003400e876f0eb2403c0f19041202a1e8c07c80330552046418b833304661a3c2da50f58fde1acc352488fa6e620ee134907e8e8320ec188434d85ba0d34044874121ea078c44782dd03c64bcc13491f6911f070c8e991970352223a8e9c05d050e01040ad912d019e077418a86870d561a02447c1c300ba465c8d1815b02be067c8f991f7111e1c8422f8459089a22c48f891e923da1f0497850f5811248623a0c2dd108a43d40f191d32406071c3a0826922b11d0697980fb05ba01f48cb91f528fe1d049fc938b26ed480e16e90f503c6474c12b805d2406003403a52238786488c0e75203908a0b740ef807d00b2033c25087f327e61e3c9d082970552480c1889385223948862fb8618a3a74bcc893512d90ee081c0cf5127a6e6449a87ac0890326519488e803f22591c96a3f90e0869b43d41a691d3069a429c0d481c300ba01f490c91a3018e056c0af819f2126435443b80f9050e42ac86b888f0e4a1134866521982b651921a6c1c300ba0b740ef807d00b2020406784a1069a095c90c81a90f0e1dac3b4818f27ee1e540e793fd052d0d3602e81c30102033c25082dd069a06a40da91c125ee0a6c26191c5237a46cc31587fb0f521fbc35286b523850d3602e81c301020b740ef80590f0e063c8d1834d034143d687a93a523a7096c97990aaa1eb211487a91d324423dec2999156a4434864040805d05ba01f490181c724421d0407d93f903a2488ea408792a4433fd412d853323e948667c98533241f096c8cb520385ba01f402c80cf0942520403551d385ba077c0c7829527ae0aa414b87af272251fc8abc25b224d43d6040884500ba0b740ef807d00b243d49b9911d2346455c035876b0ed24ec49fb879525ca0a740e78345070e0f0c1dd5157838e455c06684b3094e456c9ce86c5270213e28d1c2dd00fa016406784a10ea20f0c9b850f5852a0b1c9ca4845835206c488e475185ba077c03e805900d61dac9d893f70ea120ee15482968f0f017403e8081277a033c1a9c2a909424eea0bdc0b905ba077c03e805900de05ec07680e901e240b482f9035201e0b5483c838903261e1c3c5829d2346074400093a10eb24fcc265808e82f702e40bd9177205a45a40d690f5213a0d4c88a8845078e0d240e7883b0f2521160cd836982b6439a1a9d0f5213a45a402c835306d2439c019819b028603dc422877a86d30d4c8b481ad02c246241e3836923374b943d293010f2a1e640a381d50ad60e0a8b6c2dd03be0abc14b87af2762413497250f5a2d206b416e81df078e0d24a2a883ba7624b941b4c269231905ee05c82dd03be01bc0bd82d50b560da482f90350712215c8d1878700021d6487a436985ba078c1b492f323c50da60ef836927f645b22d5c08905ba077c0c99465206a46941c4829d0f5e4e449f4815b22390b7ea2b92e482f702e416e81df00fa016416f82d51076417c807903507124fec0408787053a408c0e887b12742017c9c493f302f612842d5907d038a033a41dd19b218220ec853519b817201bc8e9815b05aa466c8d282dd03be43f407c920324aa0a5a901c7af0f621dcc3ca82c9039e478c1e190faa3a7466c01e912d2281466e0ef885727f603e48b6d16d02b620ec876516d90764472896d373209b095c03a42df80de02e416e81df00fa016416a82df20be403c1c48081052a0a7416387af27424e449f993e90942408c02f80cf038a41f425384b320f24204362917485bf0b740ef82df031e0b740ef93bd05520a5c3d79391209a46940c890fd2163056c3b8504d831e4ef4154803d00ea077c16e82970f5e4ec412b886186924b923b8d47f22810b7e860946507120a743d7939127d2056c84a42d5836606a48d24295831e4ef40529035008a064480a4177871206cc1a492c3053902e6037916d240602e48268177216200ac0699447233606a416a82df10c203c491092ff00d2213c3a6874f052a514c3ad877102f5218617092290352034c01588610e9e1d4c3ad879521eb023c3b2c59d03a10b7e037916d017241340bb90b1233606a4a2380d30056015403d82df01e2488497f80690e9a1d3c3a987f30eb61e5404784cb03a10b7e037916d017241340bb90b105be511c069919b035200ac02a807b0eca1d343a787530fe61d6c3ca84a1011e074423e85d1099613dc910476585aa06a4a2380d30056015403d806710c2095c9148311055202343ac875f0fe61e5425984b103a2489490c85d1038e4c1c3b2912c85ab06a4a23802b07860b543d9486180ce01a412b83190d8a489c2319220908b1d6c9b188609033514c40c42df817241340bb90b101a600ac901916d00de) (ReplayFast.packedGroup 6 0x4e2c925878f053602b20eec04103b9132e0c9919e86ff45cc85a80ed0786467c0d48193039e1e4c3b9939128fe44dc0e1815b23a643e40bd91d8816f0a1c8ec924d06fe44dc05b803503b601ec02c80f9066e065c0bd876f0eee1dd439d879d0ebe0f64104808f0c0e182c23e923f0086105a1bfc28723b200d40ed924d00f6016407d834f28fe1dec3c0873f26ba0f6411d823f05ca188c314924f24820d36262843685ab0b543cd905685ab45cc16a834d0352467a1a6d0571f8e14cc8ec834d03860dfc05b80f9059220643b7437fa33e064405b435386420cf21a6d057249a3f1c29991d903b60204076805d226e03ec1a7947f0ef61e049b1935d047608fc17286230c52493c92084c5019e071c925919f069a0b249f190f902c249221a6d05701da131414a83010d610b5682b80ed22e60f0c17e919f052a4ef40d481cf0f2606849c8947f02b644da08cc06f000a415c05c811903c7096c0f14119800a48f4037905722e602e416a90b502324764143834d00de001405c9173247a04648ec8287216a0d2407683c3233e064ca2e913702b6474c0cf814f14a90d368cf8193078e517452b9467226d0b5682b923d22e60f4c08c90fb23b1046608c83c7233d078e97991d882f703e4164411986920b8c0ed823b0f4a4c043cc93e906fe44dc19b80b782b643e2056d477248d001605c806f015a05ec00280b7213a099c01582dd03be019c3a6937f276e4b9414e8345070e0d3ca099114816f099c07480051f0e02dc08c874d2816019c8b580310f5645f208cc0e901020b749bf92e50ff60d3c8b49115035e13848c584c70986463c3159180816f03a404080b70e9a502c033943322d600a401882c3015245f4248918708c6463205bc2dd00fa01649bf87f325ca12841a784e12229001613381190352069c16e81df000a429c01592a500cd001608c80e9010206d40d480b7034e0b7442291c100be138497b829b098647148de91b30c56112c00287fa8233099c08c82dd05aa0304078834d03c600ac01690a721a6424ca38815d21a9078e0ef82dd03c60a741c380670e9a4dfc1a9434d85ba4e943a484fa85ab077c16e81e3052e0a741c382d50e9a4dfc972834528260b7415482d50e9a4dfc3fd87530f2a1d3c3ad805900fa1fcc9d284fb00561e340c983c303a2023c18b84cb273a1b149b991590c4e456a16ac067286600c401590c7274a435c228846508c6433486a90d307be1534969411984ce020407482dd00b201f416a874d0fe6128427081df276e0a5c154829d070e1d4c3ca937f27164b941a284fb069a0464392434d810203a425084e1008a02940c781cf07860c5c1dc81c7069913ee9b5911c89c3017c882434d808a4d4c054818f0d221cbc7c98f7b1fea074407d93f885ab099ca0580e900ce50cc0148031005a0b541a682c301520c54348872f0dee1bcc116434d81020b740ef807d00b2449c8cb805f0386033c8d184a1031e1dac3e480a485ab03a416a93d70586063c054834d09c24a647fb87aa89c30204232846309c2017c0e191a302ba46fa270c2dd26d64e021a6d10921fe118ca0242d581d20204893919700be070c06791a30942063c3a882fd014905ee056817b00de02e416a917704ce427401580670e9a4dfc43042d5a2ee0b540d6916885ab45dc8b4826701d20b740ef83c706924b943d087a526ba4e843ca8755052e073c03382a9031e00a4052417b815a02e4037817b01d203c416a834d2182469493f819304ce4dcc08c9383228243f40ae9280884300ac22b848500d24fac047434d85aa0b740ef8389053a099c0f1417b815a02e413382d500de02e405682dd03be01f402c817b03c60a741c490c10056019c3a6874f0ea64dfc3f9875b0f2a1fec25091a50326023c0e8847d0ba2132c93f84fb0d8a4a1c313928483c70b7403e80590f5e4e849d693b127e6019ca1987fb094200c401584210c46431c2e490cc82f701bc05c80ad02f60b741a68fd903c6469408c90fd008a42ea08cc0f926aa00b40c880670e9a1d3c9bf936325ca0dac08c43698d161a0a0bdc3c302f6506c860878d234905ee1e182dd069a46949aa90fd03c605ea1a6c2dd03be01f402c8389240e0a740c787af27424f5c9d693b127e6502c03394330ff6128401884210c4647a42e491ec83c70aa416187c523c505ee7ec8045014a02a40c787b30e5e00c424a9270815b02e4037817b03c640b4270834d222a16bc05b81c301da017416e9169035e462c056815b0b6a033c97b84c3231e460431588370ff60aa43d490f5062902b607681c300ba0b74143916b231a0da497b829b231e461c31380ac8b5f070c076805d05ba077c02c91690b5e056c87385b52346063c0cd8787213916d68739169010242740cf819b10ed16be8b480ed0386017416e81df00fa0164143916b06d2033c8d184a1031e4fcc3c393a1213a0abc14b4369810242743cb8368869b0d34270c25b25e645aa1a6c34d035645a21a6c0ed00ba0b740ef807d00b20d342709169069e4b943d087a526ba4e8498087950ed60a5c0a381d1055216bc188918b050e071c8b591a3055e020484e44e1878645a40e7834f0b721e4a1a6c0ed05ba077c0c7834d213a13848b4819b21ce00fc1a792e522da1e848b593a1050e1d02270c18f069a42741e1916903360d3c873919b02c2)) (q (ReplayFast.packedGroup 6 0x4b419f49cb826a0cfa447c6e7067d21de389872690db03fc0c248618d0e1cba42bc3e7086d21162f585e507ae1d0614d83d28d6f1adc3a0483b8de20eb23a0c7411395107634786d08827104c009841c906f122c27a4819891a10723fdc0eb01511fde1f084148feb1b8c30d46b78d161ada3f6c3fd0c191f86388931c8d6f284c2ca86b68f930c8c1cf47c58b6e16423e1c6890d8d1ec6191833e8f5f102c29547ab82a61ea638c855e8f471c641b2479d86161b2a3cdc68f0d8d1e5e374861b0c32013c1f184148f2b142c294478b86420d023c3c40b0c3d1e1638c815306c91de637b872e8eef17dc33e47758dc21cba3b8c71902a615ec2ac476f8bf6009a3b5c6f70b5d1d9618583d68ec3085c1a9475f8de61df23acc1390a551d562fd85f9004d1d4609d83408e9304bc294474785e60ada05dc0bb0fc11d062cb8a128e770c141eb4725854619fa363c6f30e5d1ade99e89e48c7b0a8c1cc463786460e621c7c31d071d175e09d83428b730bf41e845b5897213cc06745af8d1a1cba2d5c395278d14ce03f84af0fe513ee98a80cf0102068a265d4370c5d0fd60e787c301190dfe0c4911685f700cc02b80d505aa050c16fd38b0eb10b560cd808c85931bdc3798230853b17f433e42998ed61fb41d542958062111421487f700d1082601e80a683c706f4082818483bb1a6424e41cb86964d7a0bbc08d0f86074208ec1590a9605b208cc22d045e0c9419f40b981b200dc2428090816f1a2417d40af8db61cba037c6050f0901ae31b863d0ddd00161f583e90ddd000e001800500d6415c06d919e80d70014001806f233e038c92380d5216a3f1c068803d03b90016001800501b645a4001800501a6036c8538003000a037c06d80d100de01ac0228f9303ba46f2035c003000a02e4037806b04ce020406f80db03be02bc05980d100b243b48de80f9005a4e640e18747109247148d9862b0ff620dc3d082a90e7e0f6c8d58049260501ae00280b904ce000c00280df015e02cc06880b900de01ac05b80f903c600b40ef80590232011c02491e324e20cdc14c82a902ee063c08e82c882ef3f64a0480aa823b1dbc3bb93630e761e743a7820907ea01b208cc11d1fb21cba05bc1df016e43f2056c4b7086d01ae0ef80b724fd0016001806f000a40b40358f8701a200f48b480e303ba461a035d09d01aa45a2002c003017201bc002806b02ee072c08c815b0159081e285852682ef01ac0bb8f37008a034481a80e320f2077608e872e82ef01140ee815b02ed0776068904c82ef0344022939901c64e749ca811d858e4f82035c06b039602c405980d128ca081c07c8119015a070c8e9811d01aa42ac0bd876f26c6514ca0b879102f20f0c2c981d2823b429c3cb91968233046406a826921ad046613491c2815b4e9406a939880d702c405980d1010201ac80a80f9015a40d4071907910764dcc811805f03861d1c14d8849210241f4836862b0ff61e849be858d02f101ae068803d209a0344059808103be01ac0e1811901c605dc3a388490d6e0aa414b88370f5e1ec49d8938925ca0d140ee83b9070e1d8c08e41dd807a0bf403a41778166440c7f985330bae47c208ed10b0c56440208ccf9321da14cc2eb919680d7077c05780b300b24e64071939d25e6449c035937321c245640bd80f900721dbc9bf873b0ff60f643118629229901ae9b9806a800b000c05c8005023205dc16a811d0397403c06a903482ef046400280b903be000c059817720be40d41c4829d09961ec20bbc04501a20474826937302b6450208ec1df01660e249fd829d0f621fac0ad911d28ae0f1c97d41198172077c00180b30b56046485390c1039605da08cc06f0172000c0598005031e4f5c08e904104b6046208ec1df0166034414a82a9052e1ebc9c890b103be0a5c3d793b10b56063c0ad811d05bd001605c81df000602bc05980d100de00140ee837f09f643f48d280f901c649fc97991e304b600f40ef805900720a6416482a90ede02a49bf873b09221fec1ec92710c464bb41ed927889f7077c1c48857053a03e43d890ed09971fac1e3834925f50dfe10380f910ae0b5686080d52349081e87680d52125078e0ef80b683bb417c3fa9014800b063c002946527ae07740c8920e83bb096c878411d83be077408e81df27ae4ef415482970f5e4e443b893e922ad0476860811d212907760ef905f204604761c493e910da0a72002c1df016e001208cc1df20be02de1c483490ec20a72056d015032240d2035d11d03224382002d0fd03224692001c0b900de00148b980ad0006099c05b806b216a00ac033874f0ea61d6c3ca808f233e06a43b2406b816e099c8b98fc7010203a48cf806b2816019c8ec80310f5648fa035c1a900f601643a68753275a4e2c3ca947f03a244dc02f81c309c2128403582e5249e1d1c97b92470bb2492a05bd173031e02dc26590b4816f099c8b98fc701d2047488380a4800702b40029173017201bc91e82e304ce0d240d98003216a00ac033874d0e9e514c9bf875b0476001c265877880070b8c1338349016e47649eb818f233e0f1c3d981cf00061e4c9d8823a816f076ca059367047502b600280b900de415c08c81e320ae03b402e917305aa42d405b837f06220c6434984cb05a201040ee815b02c2081c8cf8845226e492407d947f27c6) (q (ReplayFast.packedGroup 6 0x47b634e862ca3471a741d390d288cf468c23351e9889a116483151e3a3c64a442329292a3c7116c22e92aea3b31114228844f2541474e227844b08a24aea2e4c7190b91474683a844120d54716349872ea3833cec2268f34a37f006400586f50de610628ded079090640428afc44b22bd46ce8d9846108c64aba8d9d2a908ca4aaa8d7c44320cd46b62fa861aa3571ba4371855a84b3096482951a588d6468e400885a8c9b17bc30646498c9a1b8c32447af8a161eba8cfc6fb0e65466e34c80a3093d11be1ee846ea32f080c309519588fa106a8c7c44b0892422a460c8c104610a561ed8294a307252c513823911a9451e8a3872a89ef032c05f84fd0d2213da8a3c58710ee460c06480cb0b02173482e85870e4e1c3c8a3918f084645b28c7c58722dd4176031806100be45441a7921c84b3096482e518d8016005c34a86990465462e15e8310a313018402f832106cd461e03180610cc6108c90f5183929646062cd893ea2fb018c03091798bea192a8bbc3fd242945be4cd859b134545b6513859b13c5451e4fb89d38b36274a8a1c2c905a144ce008824ca22f1ba437681f6a1471abc2fe86448b1f06b41e3937082f303e40cb817883e307c4126417d8b1e05f20e5c1b701ee072a53ac0bf017a0f840268026948b1bdc9704a33834628be0d280ff2685287e1bc8cbc94071bf439149f58a161c6437749d98a1a105a4b2c3fb0cd618324b0c6fb0e4525760d181a1008a02a23fbc61b0c32013c3fb49578d32028c1674955801e513a474c087010a29d20bac88502e9238e17486be91831a5c397488591d21c9a0bac37f21d6255c460837f010e02040428175110a02dc346868311ae0b3c16886810bda0ba40fc869b0d7e236c3074885910a0dd44aa488591820dfc1ba8885010e020404280b70d1a254c16782d105d207e435f8f8711b7207c4204885810e021434d88da82eb230400e824d110a020c524895d11c608e48b8836d1256287c0ba88b111bb04b488048db8d1a1a02460c8c106fe43ac46d88dd148a198c4d848db9182258446d865b1199258633a865d135923061bf90eb12ca1c3c4ab88c112c125961bf90eb0e4e25944abca4f12ae0dd446e496586fe2594460c6650ce6235c4a788c092cb1c9c1bf896192ba238c3348a3f129e0db4495494f8102021434b822505a10b2e040808505fa085c165437f86fe22168828965110925261a591d0927b203c2a1488ba28e0d24899437f86fe222c84f88e9818e021c04286e30e1e45aa445c88b116b287c882859911610dfe445837f113328bc2c98a1e8faf24ac08a88b08e5307fc309437fa20a24f43eb88b506fe44b44a4872911d222624a4c94922da22924a4c93d0fae22d41bf912d264e23a606380c5010627d42e388e8927b1f5c4a493271279252699389f49287166c4ec493d93f216b450147d7a20a1f5a3c6c1a90f1922d600e931b04a91f5e297837f225a031c062801d0106171c393870f04aa0f0449e87d712860ea485181751169250e8a1834f242124f649e8a090b62288a49ec5a90b6e28ca474c1750faf445c1a7916e86ff0dfc474894880131f5c00448e98b26253a1bfc88b12ba44b406380c5003e020c8828883129205d42be894311d2160c98e870f087a25842e785b706fe465429c918291d315f48828883127a23a284fc589263915f62be87e0927b25840ba80c7018a020404189430b9e16dc84f808b22ae24f28b9d2d50e69455e0438085016e020400f800d0d16455a8b6c59b112945ae34186850d0e1ac28b4c69b0e69456e10f91598dd60cf28a6c6912299455e20c849c938b16942cc89c48f9f209c3e750eb8102021418290eaa2ab15dc3ca508fa1d2064c847514d810e0204276849aa28319a430751378056019a896c88b220a006c0628159264e22c42cc8a1ea1d71a4c16750a394460ea44a4509b8cda199446e5091842e0b4247ec0810106424484d48c1a14623f41bd88c0a1470dbc1ba88baa123424487581972145426e84d9166a24f0d0c88ed2f307ad222e06283c1111544562cc88a492fb13f424d488b87a625f4882888b0b32220a445c599111525f64a4837312f9222e1b9888aa21745e48d3819321854426015806927d620e2882c0812207020c0d151018102020c0cf50e5906221a24b2c59912c9426e872819b213542460c88193212143fe0f6824ea1fb117413b860b170d43eea01936926bd43e60f28281049d43d602480a8a1e32e8c5c883fb16fd17260a9850b0a4e15642ad84c30b9143b60f981f50ddd439e0988342a1af011486b50e1a1c217542ee91aea1c34a7c2ec91aca1af03a415f80a8a1ab06fc1ca8184a1a71c0c39a50cd898a10ea863c3150d0e19f2860c2bd2177079c153427984f24174133920a84f309ec130827920a542d633586651c8542c632c865f0ca638f2431c86310a142ae3a58858811b4fac04650a78d1619fa84ec10b268542560278026a12717fc840c7170ddd41ee181869901360b3a82fc0c3049e41360088074a08306f408281588a93152481ac4c30875215e25e8856a0470e54153501587620ca41cc4ff5814606927f9cff31fea2d243348cdc9feb19cc3328b429fe733945a3866d19b53f1e7e383d69fb316243954fc7853617aa7c9c03f00e93e1e2f7860e9ef718bc79bc81b1041284e2f793a693cb) (ReplayFast.packedGroup 6 0x537e2d08e6aa9bb0df459f54db8b2a16842cd8e62a9b316542cd8eeaa9af165477e54d58b2a3332a69c37d1695517e194839f28be061aa68c37916e5533e36d86dd0c8953362d28c1ca99716845714b3184022cc2536c5a314d953262d88732a98f2164416862c8edf188430d840f0edd53161d894c386160f42a60c59f195152fe2ba8c84a97b0ca4a5dc71706cd52e62cd8b12a96f166c54254b58e32054c2ac54b386161b32a58c4ed0bcd52be98b83d6a95b0e841cc54ab89da1b22a54c30d019d529e2d28e52a94b169464b54a38b422b72a50c5a11561527e1bc8abaa93b1b9c393549ba2d21b22a4cc32907620e6aa4bc71712390fbe1f783e10c31525620a861ea9275244a498ad70b3a2ba2a49c59f0b4a3942a48c5a10b36168c56d548f95e2169472c546d9b4e1694559541786f2325aa02d405196251b46e05405a82e5012a46c36b1a9d522e3298a0296e30dec5b8546986f251a2a44c3792731521e10d82cca90b19ac6364dd18dfe3742a41c4c90bc5348e1b58d22a60f4c1c53c548186ea2cd2104c29104120b4aa3dc377173536be1bc8daea8f30dec5b4547786fa2ce29c6c4b5271951c61d083d09b5b0de46d6546f8e2a1912a36c36b1a6151a61bb8bc4a8cf0dac6a2546596920dc4631545f86520edc1cc545d86ee29aa9b1d36312fd516e33b865f179151661b7837b16b9515e39189610dfe1c0469d54558cca19ac648544f8cca19ac5685447a62a4de275ec5b11d791d662068758a86f0dbc6aa53899b3a0dcc68852e9a5d24e24a18c98f06de24baa12c37d167550861bd8b6ea83f0de41bd8b7aa837004c118541786f20dbc67a531586f24c52a0ac36f19f1504e1bc8dd4a81f1444013540d86f237b2a04c37318f55016638837318a94dd69ba8c78a7db4fb463b540186e631629fec25b0c5d4f1e9e38ca6a7f7196450153f98ce21c8a9fbc69d0cb24d229fac36527e706f40828186a7e30de46de53ed86e6316a9f4c6650d7d4f8e2c98ccaa7c30de46f453dd8e061a7439953c78b2632a29d9c0f106314ebe1db8364a74f0a3c15e828c9d1316b42d88e88a74b15ac2ba8e06a747144c37751b3829a157a419d1b310654e865a0939f86ea316a9cec5b71d914e6e0278418a7330df4529539594a60dd453b538d89821b3293fd27f02d54e261bc938586d6256292fd25f11fd4e0e4b087230dfe33029c0c4c9093d4df60a08542a6f337ac1b58d56a6ef0de46e4536ba6d637b29bac37318b94dce113861ea6e30de478a536b86f23c629b3c37d168d434e34e90d2a6c70de4515535d86f2377a9acc629246d4d56569866515a14d4e2b7857115a54c561b78cfca61701d40b1530786e629da982c56f0ae2158c710530390aa1c8a97fcc7d18c20dcc6724ffd9f36400c2ec8ffa9f3327ac1b7893e8bab3ff42ea85dd1f314bee37d870118c94ba647f892724bf0dcc47c51ed86e631927fecf970bb23ff28f1c56f0ae2324a8eccc5106e6324a0bbc0d502ed04760e2811c9ef719447bd47a181aa1e828a1c72d228546be38191ec8b9315ec2e442e38992497a08dc08105c503e607c811a8e7f016439f50b588a246ba0dad1d923c505f60da817c93eb1bd44fa47c58ca642d216ac03305a9108628387c481b3036421044ad81c612b2121c2e1048510ae02d842a909f00ac42752d78382061a901c03324054b0e3288f86a573071c1df414380ae050a41cc0d310711dde3448776821b07040865217807a485a95bc5930b3a270a492c6910d66249295ac04704654a9e03d807d071d4a9617483d4a283080c15c49258d0e273248ec32906c5241e100914091cb1a1c4928907123a2404179868d11c92476483890b85d20f5a483c9070d0e2492483c68d11ca01e403e82b70d16242c344891d0f7a211c95289290cca1b0c26a8906a54b1ee440f868b12161a2448e931b0d6e17bc328860d07f6241a94cc65703fe3e1a94bc021001e08c2128c1e504a14a56375864aa50f17dc344861aa50b1bb41b3528185024d3a93fc86502d949e62639271838e172a933c04b027d49962ca85a30b422b6278ec7090dfe1c1478e524d8cce4932931c6670cb619c4789526181d20b0c18b525f8896484292dc7170bea191292cd2590cb219cc5c45259971a197472251b3a3664c2a92ac0ed063120ce8d99085106642228e9cc8d1c1a045456651b3a3a646ca927d24d1c7e19cc5c3524d8cea19c45e6524b88020ff45be52498ca2199c3328e44a16338fc8588e3aa48f432c835808d80560232920c61311b61afa171c05d01ce4bda11dc1db05c608ea104c0e7041148fe37787bf247b180401352378df64b5c399522987be4b4a046c0d3011a019a086c10d2685489e06d8066a44b1a2c30184770cf94526188869306310d7e324864506be1c540ac4f7b8bde3e1c34e8f7aa03f017c80f8445089645223e3c6df0db6157a3d0c0330f8d08f63d0823ca447108c513521983360fd606a83f4a42b017c0318557019603242e541b9837214fc0a25211a422115c22e92aaa4234a3c2319292a41f018c8df8fef240f11747ee52038336480a39fc07d03be1cfa901c0d5011d046e019819702351e263b987888f8f066c3e351f78c321ba429551f580c6018438a864aa03f017c02e901f087e40928d7c449235d47ce00a800b0b0a04fa8f8c5f50c31))))) (q (q (q (ReplayFast.packedGroup 6 0x3a742cb8e56ac53583419e45058a0a140c6e24401880258a2b19cccb2c631654658562f9896080c672524187fa4902a84c5951bb553bea7785952a1153bea778ea0abbb577415d54d7a9ae3ae2b16c90b0d7d53f606185cea9bf537c2ca94fca9bf537c74f562ba6c24b0ab14c3fd1c051ca61fe866f0e51589e28285071d25589627784e7019d4dd669f836f19894c5698a9374ac4757e469556218eca2cdab0fc6671925587638a86ef247b17fc91e561b8c02091c3255619996e15b46455617880a14aab0ac04f082e009411745439026150ab09c14106c14d5e16c80e526ad58463b28b3c927b24f4428560f8dfe1c0469a560d841a0874013560b96de0dcc5ab4b6b96d60dcc5a94d6399ce0dbc6b1560996960dbc5b0560786f232528f6d1ed06de0de4682560586f232cab01cce91bea0dac6b24d239a4636c2b00c719266d57fe348849eabfb1444849535da6ba333aafdc379195552362cd8eb0a82b523466a5401a82a0de4a005415a82a31d2691cd231945519ea338ccaabf3165469e55f785260acaafac80f10a12cc61018b30a9b31004a6c55f38b2a3b8aaf8c377177d45ce8b9883ca9b30ff46fe4eaba9b23aaa615cc370b2a30aaaf7cb950b2e2ed2af6c09f034957ae37695e0940b1654502552b840254aaaf4c59b19652cc65988beaabcf164c77752418cce4902760c5ad0b623b02af2c5931df5578e2c9859b1851578609785870a51577e2c98c3c8573080c8cb82b92bbb1ef4415558d8b365632aeac59b2ba9576e2cd85931c1157662c98cc8abaf236c36155d38b36574aaeac5931d313a6e2c98e9aaba7164c65355d18406573e32a8f86ab9b15642ad84c30b95572e06185ccab93144497355c786fa2d42ae2c21f0f75570e85586c2ab830c8c4f255bf85e60bc45b755bd85e21afaaddc5110ddd56e6654859519852cae17b8b2aab6f0dac6ee55b58b26166c75055b3877e0e6aad8c7031c3956be17986be9ceb39d42cd859d1cb139d675485a11ce956b6ab090ab27f556ae42c882d0c5d56a61b58dcea9b71a3c8d64e51a9b63942ad3d4e5278d5696008802508293946728859d0b26393a728ce510b2e3a5a840c6f30bea4202ad1cdf70b3a382aa40c05f00c20d9a599cb3306e65202599cb3306fa313aad0c5fb041e187aacfc37b170956766a7856f1a2d566e698836d174d56661bd836f16a5565e1b78b58ab2b56546dc54bf8b262e828f1d1e3192633542b78cb0a3c7565c8f194beab2f322c2b98ca8ab2b15d46ca55939a5615cc687558f8b3616546e95589969a55c6ab8836b06da2de25a6c37906f60dbc5a6558586f20dec5b5497d8102021c05e80c712f94e9602e805f02d54c16ac49305274a5612ac6c5931d390cc61988398ab13563cac69588ab2306848208166ab1f3a2c754856d1c1556362b385731c31562e02f805d02d1562671b85651d99561e1b7894aab0b3a4c2b48e129abf1bec38086fd1abd560e097954d8b0e553429455818ad6321aabfc32302760cfaabcd579199a16a466055798b6216b465a5465a8ca31faa9ed5792a7955f60748314aaf7322c3388cd2a9a7534c64055798b3a164c64c557787360e740428330aaeb020c042839c86630cbc1988026aae71364967557196be0ddc681538181124e02ab7c36f12bd55b62c3872aaad7135c2698e2aaad304bc0d255678e2e09242fa8646a79f1c5c9e7491d87622472ab2c713267d558e2db919eaac31a7432c86bcaabf52341b7837919f5557632586472ab7131421a555986de351aaabc69508161862aaac36f1aa1554e34a840b0c4148fe013832f247d554621191ae8a6b17bc9618821104e4b5440d885927ba46bc29a93faaa9f0ec41e9554d8dca4cfaaa5c16f08413af62d68ebc9ccb16742c98e64965b080c1008b2caa9355242cb85931ce95526774859d1cd51b5e36b8338aa8f1c5c30086eeaa8b3bc42c98f02a91b52346f255438b6e16b47665467a8ce376aaa0d53f1dd21664589553f8b26167c584553d9936165c66155278dd21b94a93553b86fa2cf2a2fc32928be03fc1cf5539833a14aaa9bccc50b26333a8f6d1ed190154d61b98c509cef39dc5428599198539de2c9859f150539b673b85930b3a39b2a99c36f06f62d6aa98c12f0a5539de73b85971dd554bea978dab0b2e374aa97c5930b3a36a2a96d2e30e4554ae1018b2aaa532adc2c98ab893eb0ca44fa55278496193aa92c6f520b5548e22f8459089a4a3aa90c3f30a5521162c28844aa3f167c456551d9bca167c55f551b8bf6083c30d51f18d1e47c2a8cc133004d545e1f981110a55545666a859f15195446a888ae30b3a2c4aa88c5a50b3e39d256ed5110b3a167c56e5513aa2636ac2d28ab8aa2716742cf8ab0aa2339bc2d28b0caa1f543c64d85a51509543e2ce859f14f90fbe34783eeaa1b0c2c145550b9d4254262cb8e5aaa0f1bc419487130ddd541669485931a55540ea8185930b322ba2a81ce970b3e2b9aa80cdb70b2636e2a7fc5971b4d53f62cb8e58a9f73a7c2c98ea8a9f30c0416954f7994e165c64b54f58a063b0aa79c20304022c92a78c5a329e135661b78d58a9e316542cd8b00a9df16542d08e6ca9cb1654a7254ed87c24e6aa75c5951de153a61d894978492525aa73cb4306ea3172a72c5a11931538e2cd85951dd153866ed83771775) (ReplayFast.packedGroup 6 0x21dc4a5488b869e461c8c188d510ee252c030805d051e032c06480bf00c6017c1a4901f09fa0c2c36283bf0c92222c8a28625144d407e4d1806300ba00640058833203e161c2c0841913ee59e49115187a306235443b894b00c2017414780c900c6017c8a98349227e0efc98d830b1346289c32d8a28a3075d2451582572e964c9c4d189f72e9a1c3c5139183230d5d36ba4872714555d2eba4887714555d261bd83751232252c1909331139622828c4c717231159e62fa806300c259e2ba3c9e51143276c2d188a0ae8b4c9c4fb47258d1a1c92ba1c7170c9d5d069d68068ae7f190412756e1a65a08c27bdc7031ef5540e34396e083bb028c0ee54f1a9e2540a3c3c6950f0d046e0e3811a85ab035416a566f8d2e59bab9ec713213d0ebe17383aeae7706ac0a2573988ae00c403441e9808207a2b9bc303019d5cd610d91acae67208c3095731842e0cf2b97c0f107ad5cb634d86bcae5704440b157298b0a14a2b93c2f307995c962c285e490c7218c4b057238cfe4a0c32757218102021c24e5071836a41a48389088ae3f215c056849682ab05542ad8d910ab15aaeb4b96aaae3b052c1b354b582a652d437687a2ae370a0c1b3546f88661ab4a3757198e2e0924aae40e781ce02a2b8bc5f908121862a7fd4ff1b5216846db555faabe4fb2b8ac6210c3617e420a5707ae0e162ab89c6eb0dc60d92b88c24503ed5c3e2bf91aaae1b053c1de564b8df6592a31fc63f0ddd5c2e0b0828ea92b1a3c2fb87f729295c2634791ad0bea0924b82822128d55c1e0a98162ab47568c2cd85a11bf95c1638b864a81e701cc079559d82a205aaac9d5932b395c0e2879342ae030ef40df81a2adff093c1b056fd825e4402b37c5fb0426186aaa1c32d268537d6aa1966f1dd135966b28df4adf7009c0c19576adf30ca4b0055bb8e3256ea76dcf1d1db55bdeb7b837d06f2167459c56f78b3a51e2b56c2292d595af6b7b837d2d795bde636837b16cd5bd6b4696f50b4251eea3d8ca2adeb16846d85479a8f231bab79d4e119955086a108c74ade3166c5b856efad6a2dc2b2bd6570ace15cc6cb54ff8b2a53fab72c4090a1a14aab70c6a90cfd4e8e38a93a2ad934a0cb725495ad92525291cc083010a0e7a8efc12b00a1476e04396e0a17b071c1cd50b78b362ea2856d0ad247242f415791dea15b42b415582b1216d42b685682ad23b55bb61d2838cadd7301c2cd8c0aadd312e42e656e7817e0c42b72c6492caa1eb2b71c1bf26855b861f08026adbf0dec5bf54958d1e17dcb538011004a52520a2c0f702895b76262855eadb70ed4ae643ed87da11eab6cc13b2daf14acb6ac6ed067d5b4e09796c78b0a14b2ac9d5930aea5b1aae4c6f32d565722a7ec0c129f9592e78e964aada313b43fd56cf82ae0d9ab66c24f2c01364626184369acb36441d18d64ad974d0c0d056c98bee1a3c34181e72d4d589e09681a096c30df41b98b60a0e3110c83854f5ac4e53d474f56c79a12343c2b88d16a79b1c5c9e656ada5ce5a8cb564d038e2e5a5c3774cef99de340ab62c3a519d55b0eb5189e4ad775aec6e056c186ee2e32b5fcb672d7b0de459b56bb8b36379208ec11d02c55ae634796a6ad6f2ec41bb8dcead6b166ca12553baa7631ccb59c37b16d95096ac2942518e15ac66e083a51af53aaeada8eaa82130d9c08486eead5f03041de56ad824a0cfa8c7d2b1231e4af2b55c71927455aa65918379164945668ac861aad4f0a9c34156a5824a009ab51c325064e009ab4bc32b2d2d5a86030966aa6130124984569f838a05aab4ec71902a657342ad80cd086d5a6e0a58164ad3305340b155f5abea4cbab4bc32d004d5a560ce816caa770de4a9d4d039ad20ea4681566f8b623b0a74bce891d2d2dc65b8966ea9a704140b14a01946228842d48a00a83f534ca0f8bd906ee37d2b49c7190a260cb437756918a0e16dc9975595a3c60de4aca568f82a652d42ab8511086d5a36b3e8dc0ad17028c24d568982a60d82b43c12d06855a163768362ad071eac2c55681a3c656541bc836b2b3b56746985595ab2a368c6e0856f1bc95656aca85730ae2366ab3fcd5f0e450e2e1d2838a9d2f3a2c2db8e96acfb2e9c1bb8cb099df0e9c1d28ceeacf716546c3427984f209fc13d82692089040608081030ddd59e6387864aacef19d46d15675974e16845cd54d3a9a633a29e6c363279a0ef2721d2591716390c3308e48ace7422442790de98cb31941ba8b4aace303fc0d1546986f62dda5b8d46916e23792b37ccd516820df463b566d874a434aab8c4d32ae159ae02f80c9077a0d8276dc6fd1db559a633a8c92a8cb2ccca32566789b255ac6fd557187f215bc94d5465aae25192b02cc7f19ca0bdc5a44b4dac0a370a599cb4d1665599637985aeabcb57947609236acc7025c18182ce97bb0de45ee5637ac6e36fab30c3fd1c91597e27685eaac0f581c6d2565d8ae6596e2ca8e2aacb3342c1b78c86acaf36542b68db4acab1c54323565392c21c8c1bc8dd09dbf1bec37f8edeac9b0de4b265651a0820682b27c6530cca3382b26c66b0cca3682b25c7031db1592606083beac8f080c1008b2eac8b1b9c98e564387be10e2b0fd61f19c9590632a8f1aac7f19ac3368665171558f61b78bdea54b0e84952549b8df6219ca4d563b8b2a3322b1cc7170c8d58de1bc8caeac6b)) (q (ReplayFast.packedGroup 6 0x18d698d8b0f061654343658727046e1a6c38886351596108c57b49d3843e0d4a4cfc671159525e632a866b161e4c6c589495f8bee186a4a2d0d327524b0a496c04f23b5041602f9577020a009a491cd5d1bde0dac671492187361b841d649199a1a164c68748d981de01740e39440884f12ac1ee842683eb0a9c0fa867c8287480c16f814291ab17dc33f48b38b2625e244bc05f00ba28a2445c59b00a514f6030805f0a790e3e471889712324e9406580c90b9a0e3c029806100be22cc49685b11116236447f88d506e60d9c47c48d9925a15842d8886311b2268c47c837511721d9448286711245222e030805f111523660318061279221a442a864b12424cd448248d580c223fc1b988f9065259aa459c06100be0de41b788b3125e14f629e966a9167014c46a8a01025e167c45948d586de0dec46c9181025e235246cc5b10ac2018c030805f06c2268c1d093c910c621a442a864b128a236499a8a2a91b3018452188d906165c2a4a2c5610ce228aa44bc919112e4e92493c5fd0e49225e02f805d02c61c742c58053025e167c44b4919923227f402993a50b0e274a48cc05311c624648a3859b13d604bca8f4919a74a014c2d889190b0e27c2471c05f00ba058a29ec32906cd0e3e1c7856127490e3e1c7853d228e014c2c98a1a871f0e3c29e887900a6251449387130e22238c1b58912924f0e3c43c892713fa1c649c249458a7a014c297891900a616c41c7853d10f21c4c496836b12bd21e6029898f228e1c444cf453d871e21e447f853d00a61c744a2899f92ea16c44ca49458e3250c243cc3790a7a014c1c7925f0e32276c489453d871e018402f853d06f20dcc47c871706c2248449683a110c6197c482453d80c2017c47f836f125e1c5c1b08989132a0e84431865f12d90e3e4cf8879144a14f41c7805313e628441bd836f1289284651089b92ade141c38b8a4b2bea4cd24a2c0531422164c4a24a118e2e289c1d088631456197c2c98a109457018402e89ab11964fdc147830b135d27ce2c989f2933f014c1c788790ad615d44cf4a29825e058a513c06100be0d82449c59b0b3e224a512c87909ed280602989f18b3627c24fbc5030a8114f602988791226032c06485cd125a16c429e806100c6487402e907300be45441e18017069e099c47c88b927b60d8492183b1274e0a9a29ec05310f2244c49685b1019603242e6838f0ad6018402f805d0a7a4144513886311170e84445836111f114f637c805f00ba2804490871711f227dc29e9027144a289e2288904944b23e44458862940318ac9ac49f791164ccc1a78542871f21e4029838f124e244c8a389db8b6224b24b3c34b2419252e222929c89ef252c029438f90f2014c05784f7071e252e50085b10b5a27ca48cca510b6227f21c7c0cb01921734029806100ba451c52889fd13660e3c2118a470e2e256448c834f245a414248cc05f00ba457c813438f8b620f0c031806100be017482e915120e648744ac826706c20e0c1d083b10fa24f244b4938b26fe219c96d92e50fba0e3a471c9410b62257a445c06100be0d2c1a4912e90f3014c388888b10f24c84a8f487991161c6443c805306de4c8446ac59f10fd21e602993210b3e21e2445c71100a6222c2cd89ea9117222c450c0530b36243a445c0530e320dbc8c04053911628ac02989f71142246446a87192b0d23564458a2b11aa228448c86ed00c2017c1b3958691ab014c4fb806300be238a450c05313ee018c02f88d511421bb4471c55b0af6276a46ac6e71143272cba345398b4e218a29bc74b11c5014e02988a11231014e0298a2700c6018429b894b13465c12029c53900a6252c8c188d500c201744b3828c8a73222c515918311aa018402e8653144a14e448c821f051914e6029894b0a6f222c1b78a2a80a714e4030805f06c20e848c188d500ba0a340fc8053111628ac5148a250bde194c3078821104e28c496a8859266614dca454a299116460c46a821f26c624624d1c06100be25fe37586e306cd14e6030805f06c20e8402e918311aa0a3c029852f111628ac06580c9061628c42e68a290c46032c03186b30d3a4fdc35885370a724aca4b3c1f900a6222c51586ff230623541a7836f1232087c51285ef0c1e2084413881b10b218c429c948a8a773cdc31840539346222c515918311aa018402f805d0016005c02988a112320dbc1bc894b12fe0d841d883a11462259c18e853b0c520a3c1468a2705fa1c5c8be82328a774e942b089a3111628ac37f806300c21c8c431934910a214ec34d862b0db2289c2f69742940b214c1f9973291434e94445852f10e3017c02e87f382c604d42c54053911628ac02f805d00a60dbc48c87f302c5014e02f805d02c6018402f894b06c2222c51580632236014c1bc89190fe704b409a88a080a7018c02f805d2042036c4a589a30a5e460c43880cb0192014c4bf83b1146217348a881af0b7607543c9878f275a4ec43f9940b25ca0b5c8929135218244e24d1c05f00c60184895805d203645dc4d1488b9346222c80f974493b728144ed488b9116018c030805f00ba406c895917788a244c280fc9a31116451c8c188d50192018c030805d0a7e14dc90d858710ee252c1a5920d203e59e4513828f243e0efc32d830b1451407e4ed89a300c6018400c800b144a10648bb488b9116) (q (ReplayFast.packedGroup 6 0x19bc78a4b298cea4962521c5e50bd612e489692390dc21cbc3458a429603033c00e824c95d31a243974a51a1da0a9a525c27f00cd291e0d6911294873eec518c0f109f128a606080cd09f10e360078a28863f0c7c1c64a2b86b60f3a11ec2dd047928a60118416944b03b41eb4a11835650d49af4a01869244824b3c34f12cd0f2602483c9015127ce020823104561a5c30c48f18d1a518a25ac0ef09fa485c27a84b5093907b60f6824c887b12f41f3843c91db0c84025833e91ab03c41428074908f1a3c3ce46a38d12235211ec73f047916ce35185b30e6520d641a8cf306f2314a41ac37306de31ba413c15302d516ee41a8c27108e23b441a8c27104e16ec5ef8c130cd6197c6108c230d1e47c42fa836f17e25c64b8b970891db20d461385bb17be0dec5944827906a309c413871917e216ecb1e4827904e2ca441a8c270b762f7c47688f1182619ac32f86711842308c61294db04420dbc5f8824913b718d4b4b9600933f128c26f4979809e08ca413c835104d242e3568646906b1cac41a8587183920d6395859b0b12307a2ddc8350b76309c46d8c210e4e1c3c61186551825236e10f889fa93a0cf22ddc8350b76308c32986591842309410f868f22b6186a2ddc89f0b75228eb51802702420cfa44fc835043e536c423cc250ce2304a41ac83517e22ca44238375184d211e98d8b291846198c6094835906a21dc6134835906a0c849a285ba906b2ca43308c230e2e2ca43938827984e19dc60946358bfe10c432545bb984219ac6094537a1ca1cda234c6ed0dce15620f9c6bd11b618320ddca63157206ec2348765162207cc3458ada83e72c3c1eb82e90d3a1a2458685ef0ca21afc41f882303e6183229ac135068511a65318ab90eca06ec3448ab903762b2c98d868b15b61a345398b1316222c3433286fb07f6135423484f192161b0a234c665107e21044118855232e1c8c2348a8485671b9c19e41f387f62b2a0ddcab903e606ec5428a6305660f5a1d5c66507fa15cc30992e327f10ace159821f161a07e4452805305d20c2c1408b1107562c4c2438b0f0c9217f414e867f07ce4304b0681210f61121e34e92c311b64fa21d5d31b10ee2c3c54e8f7b06922512159c69b043e2c340fc8acb12f20eac587931b16261bec3b28b1105661cd41d0931b162625e434d846927f20f3c29b885888d315842b9856d15d22bdc09a87948757209c4bc8f87104620fcb1641bb83e62ae453181bb15560c741d58b11061611a4589931b161e1c9c36886cb0e061b8c388869b15ee55b45658ae90846140c2438b0d0436083c253c6192d4e1224a4a44878bde25e4a1c446983f20dbc54e8053114a0c7437d830b10021e74368869b09760f3c1d08735019e219c07787cb051e0ce41ad972a87572aac18e81f914c6518c589836f153a0eac2348b0d041e088424383a1094e0a041e744a796260dbc54e88a500a60d840a580270bf25c5c30c8ae9080e5242243c6fb0e6a219c3e5899f06724d2428d81110ac218d4574879515ed11a61d586fb03f2199423483a10e6a0acc565446983f2121c1d58acb0cca1bec15984690e65121e11b82491ef62c3a234d68915ee16dc58043ab8d361a7458782490e2e0bae2fe86468567219c434886b104621543a586130e46114c35e41bb8376518c58941bb95720e1c0fc836f153a0ec480a83290526530c5889497161e1a7432c878515ee0a6458681bb05650a6632c85348377196434e88a3113e086c53982eb05ea0eacab0863527ee48dc0dd84a705310eae54e88a3113e210441e885525aa4fec86993dd0ac2169c0dd94b507562bdc3f585bb0ed10ace0fc86bf107e208c3db92c3161a086c1598a7283e72ae4531846916261bec4af8b0d09e21d945888665106a0ba417e830914e6276c54e8353150a080c0f9901505260acc3dc87bd10aa207c4238723232e1b0c2298aca83e729cc5888487107e1afc34d869d161e092438b867f053a5c8c15381f32c021eb2243c20310461edc8cb82bb07e602242438adb093e13f423a849c93b711a4589836f150a25961a1813529e120d61eb8ab88d574e34355867c8a631aac33f44f19572257c5868a6308d22c4c37586e3067a2a141b78a9d09e20d8c1d88aab063a14c4413c765162114c6375960115ee1b8c1b183a10bda199429885fd161d18d62b68aca8a631bec86993f710ce21a442588250a6246ba278ca63157211a44af8b130dd60cf4542836f153a17b458686fb1146227c11b8249161e194c2788b111ef61a74101862f105a2094435884127ba434cab086bf094e06ec9ab44f1961a09245878653046e1bac2f686e90df62294029830b1596209c3018635086e25844298859104620b44b286310c5e2b6c211869b15ee1b340a987ab0f4613c49da48278c062b2c5868b0f0ca617b4374863512c21aac42986cd104613a44b28ada90030ed41e747f5905a21aa31acacb0ac215b4b4e8af688cf119c391446988d22c343fa872688d34c6c58787030bde209c588830b0da218d4393872b0522132441a87110ac20194565880115ee25e42118468904f4c6c58785ef0e06194434e882705d20bf435f8a73107e210441e8823104a4b54961862f21a6080c1a48a8506a62a72413d31b161e209c435947121a5209e34e86510bde209c416874b0c1a46bc35e843f1595) (ReplayFast.packedGroup 6 0x166465a41e3838e0e842d3851b02221bdc82083b103c633040d2886301d2244aa45c1c707421bdc2d380ed122624564318cc092271bdc48989150e5a4be49bf54718bce5a0a7c6c3c7078a3e32797cf2907963cbaa20c6f52d754fae9f58838a873167c754473f88ba118c2288fe10e7e3faaa1ac4d918ed502e37b86f5276b4ed463853fb98e2166c63b53b58b2a31d29cfc19927a14e3623a867ca70b032c36d86df0b7e5b729bfc6f30dee32e43328cbca6f3112c7f7536386d6345a9b0d64f19b2196466d53598de61bdc9ac8c8d0ca6323a9acc6f30dee19ac32f8cd8a3031bcc37b918116854d4e65c866b190d3ed637886f50b153ddeb5b83792d653dd67ba8fb5069e3dda9a7c04909353dd61a583491ee94d1637886f50dee4d14acd8cb0a68b1bd4acc86f50dee2cee62a837516754cce1bd939ea5cb1b8400e8085001a020491c914306fd30fe37886f728c9146e2b081110a3605b25f2cb41199e07fc5f24b2d965a30fc0fe8bbe8aa70b0c116451d8dea1bdc652815318a9146e28d81110a3a154a959c6f10dea1bdc5ce8e9306f632923a0c37b16a5154e2b081670de21bd437b92b30e824c148f181532b260db41b78ba68a3b146c2a985610222147490b81a525ca17ac9a38fe6a5cb1bc437a86f723c604549a98b130ae64d3a901c6f70de6010411881e7045a1cb490b92f3059d27fe9b0860c837706ec58a473f809e461a28dc51b0aa6158408886f10dea1bdc39f83d702ce4bcc3a093331f611cfe2b0811102d9146e2a986f30dea1bdc9a2807126b2104c8c3841908fa00941ec83e113fe3fbc7fb84270ff21cfc1418fb1066e146c642473f8eb6154c37986f71f7e4d8c97292b3066e3e6c08b81131f62480c39f82331eba0b047e552e58dc21bc437b92e493ff4d140389359230e27fc28d85610db61bc437a86df2566156c74949ff8ac21b6c36f89ff0ae64acc2ad53639f7e158436d86e10de21b7c7bf855b06ce0d3c4ff8d38a6b3154c2b081111fce14749598166a5cb4b946498c6d2c0254d29abcc8506f236529a7ce0b022a2b2a9a2c561022205a428d92b2a6670cdc8f152e58de21bdc4ff8cbea5671bc437a86f7280a054c4ff8e92a4bf045465152598eb6023a921c6f30de21bdc66e8115163548b637986f10dee4de466e522381be5ce2390c6f10dee1c8257cc6f30dee2be465c521d8b86179290dc6f10dea1bdc7098c93022a2b4a8f8c0e702d927fe37a96570dee27fc1bc8573194945461bc891493ff1bd437b965706f2321a390ccbf0de21bd4749811515f9154e2a989ff0e4245428c1c6dd0e5a02140438682a2ef1cb43648edd0db61b7c97c80cf098a15528a8d1512306117c232856122ee47c2906c6f30dea3f8479c8feb0086217a8f8c56102221d940b386f10dea1bdc0a99680a30f1bcc37a885ea2ef45dc03984f31e7145de3eb8edd0e5a461c8bb85e2a30f1f5c76e85e50b8616d28c1c6f10dea146c709515f819a1cb425c92f8a2b716547165151a2a2146c4f7c6f30de21bd44f751518de61bd428d91510cd619c475751518de61bd4896ce0d0cca38424f7ceb11d6e199c709416582a205923ebc1110de21bd437b91010fae27ba580c6e116013b7636d86df00be018c2ad4b01a47244b24ffc1110de21bd437b8721197e3a4c08a8afd0de227f43798ed513fe158437a93051c42199c2f285eb03423b740e085b495f3045457c45538aa614748ad45538de2154c5809151176215cc5c051518de61bc48a88ed50cde38828a8c6f30ae619b470d4b018de21bd48a88e928aa715848ad855322be15cc580915b0dee45f28c0c653168945f659b811514b1457e2a986f10ac2456c37b8b49022a29ac580c1111601154e2b0915b0aa619b433781110de21bdc649811515a62c060d2856fa42e05b22a9c56122b6044437986f10dea1bdc2a985730ade11949268cdd1e063c5408a8b1b034a17ac90b84ed08263cca2a9c6f30de238fc2b0915b02221bcc37a86f70ae21984580915f0aa6474c0d2921702c945de2e192f8a2bf158437985e51c612c062b081110de61b7436d86f50dee1b7c2ad855500be07147188e3b23a6054c2e0864b034a2c0407585eaa2b71bcc37886f522b6457c75886771c19457e37886f50cda19bc709515b8de61bc437a8ba3174e19ac5bf51518de61bd4746866d1739171e06385c6956b1bd437b8db518e6045455a513985460a941175135a69e09340f7833c899b0044266512f8436449634b861aa243102c29350bdad56009a137d5d70c25098e26384bf053909760e090bc84b3097412c904284bb09bc131825d23c109be8eb826f2415015e02a805700b6408288dc1b103524062889c50b21db1c64872c1530ab5150e38285430e6d41ce2818705279216c42b1854281cf00f4073505d808e1fea3b8c50b0ee1409e8aa8577009a149a80fc6972e693d1e2fe950298df13b424b4c278d520a72612c6e52d09120e15784830b75308e25b843a984309241454c1f983e3e040cd8f46983f065c0c88f488e831d042f285eb0972054c0e285ce8e831d041eb4b2980460562521ca43165130765e68b4904062cba5f8c1fd03fe3372521cbf1183a2f2c32c8bc88e83017c2f585e514861d0260ec6530cca2f425f8c6610cda19cc7884b2996522e345e6866717a92ca65948e4917bf)))) (q (q (ReplayFast.packedGroup 6 0x29545428b588d7750ac37a88f70b36588a28ec1e306220dec1bc81110dea0f5c28e958516da04543a281a514ad147608883d703c60c441bc851b066e0dbc28e8ab5034a1bd46da81130de637246cb866b07fa1aec7f381a5008e1bcc37a86f7082610647fa802525691aee37886f51f423e2c7d68fab1f4a03942c58049230e17447d38a1108963dcc0af8f2a8a3b0f5c37986e10e5a50ac28e9601160209243688fb11f423eac35d87c51bd1147637886f50dee50142cd8cfa86231bc4188851d07ae373ca1594408e8b1bc437b891328c9147618881e3066e1bc437a851d1d2637043a2891582864d123a2c6f50de250ac75487651c263adc4f7872189b23fea28ec2e90622078c19b81110db61bc408a89150a3a0a0414381630e8a1c846e781a503420f4c17e808902de41041d08c35123a360c05dc2bb01764f423a2c111050e058c0b682810de61b7436d86e10de21bd437b942b266e15342a5864b0e8a06941618047256a009420c89fd1ffa2a0471b49fd8de61bc44fe922d1c7e1d949318f1493fb1bc492489fd1b461d9472449fd87fa1cfc85a90628e8b1bc49218b1315a62c7432a8ffc8a3b078c19b851b1f5a245412b8115022e0c4408889fd03421c8428e874493fb3eac7c580e304ae27f41a283830faa1e4c2cd81d693fb1bc43a28d39208227f23a2cf8b04ae50ac3a289fd02be152c7958faf035e1eca4fec1631ee60a141a78f9c8e8b1bc43a2491583c6045419b851b02221bc448a89fd28562cf41b68aa1150a353a59ed42b0de229ac5e28a85834a154c7c58fad1f5617647d79217189d154e37986f70aa527f65d8836d1a7124560f1833702861bc43ebc5951d85050e1a2811102a6058c076920300ea485c7c58fab1ee6010c7a58fa5090a050a188c1e302221bc41bb891506222a1408a851d034a1f5c5d8891382a6485c0b147d78222078c1bb891506222a1408a851d03422cf419b8f8b078e3e8c0df851b034a03a43eb86f111ee27f4a1e86f113fa3eb436e86f50e5a162c48985e6967b0c4408881e306ee245454281150a3a069407483c30fae1bc437a872d16024bcc4fe816d02c6162c0a785e725f24982542c6f10dea1bdc74988f72cf9147608886f10e4223dc5354311922a078c1bb833706222a1428d851d02221bcc37886f516023a4c76a8721176238840d283fd008e2cf4797844b196a0f2c7c7885f1f2132d637986f51f9a217c7e74b3d8db61b840af971a96031b6c370933702a6058c1419202950b3e841e58f8a922b078c1b583c30de21bd437b8d39280a50ac3a2c59b1a9d078e37886f703c632fc37b86f128561d1247bc6db0dc24cdc0a9828502c51d1666a86f50de21bdc2a4c59b196114767e983cb1f2d078e28d81e30a3a1bdc1eb8c731f1a1bcc65c86f50de2321c3358745079615247cb47458dea1bdc3798cb9190e19ac1eb8c731f1a1bc47e985498b16179c2d389148a3b078c1eb81110de61cb437b851d18f20dcc1888c5d02a632340b386d10afe336c26c8cce8a3b078c28d872d0dee147433586650da2324228ec3d70e5a1bdc3688fd51f363fec7ff83cb0afe31b4a1a8c7c86233e541e58fd083c7044437b81e307860dcc3a2816d02c61474188857f02a6166c9f6431183c60dcc37b8c570de632e4088874502da0f0c1be83110db61b8437886f5190e162c33585e711ee0d8c1248549150123de2d386f70a360e8448a474587860df41b983110a361bcc36d86e10dee01c414282870e8a4cdc1b38cb91602321a3a2c3730786146c37986f10dea1bdca028c5d11f623dc628866b07fa3ffc7df8f9b1f623f9c0af81db007210647bf83d901ee1d14b9d431182221bcc37886f50dee2cf4a3294251686054c0b180ed242e01d459b831100860ff41548f791f1e0bec7a841e38a36078c65a8f75150a179c37b8c770de631e4636866b1ff92a16076805d0db61b7c1e98ff300e21d9417e9379150a020c067937f02be15547ff843326b14dfe2f386f30db61bd439686f70dbe157c8c38433085a5c7c9ac93c71ffa3f9ca6c8cce950b179c08886f30dee06849de8c1f150e2a14a278ffca6f3044436d86f50e5a1bdc36f8151037e157c0d09187277a127c60f918194fa168453f4ff387a6044437b8ff3076a06fc0d09217183e4e527f9c0ed1fe6017437086df0f5601d4008800d2d9a10cc0674ff387a603b402e85e70de61bc439686f707824b949d082351ffa3fcc364917702be4e127bac5e70dee31cc65b83d31eea0e84660957910c532d60f185e702221bc437a816d02c632d42c54f758de61bdc65c937f0cda584265ac6f30dee1534a058cb51eea3234336962128a93dd637986f70cd619dc3388b430eca336a65ac5e70dee2a047fe8c8a95033cfc9bc8ffa83c7146c08881e3150205b4627c54b02c52a0637986e10de21bdc54083d30f0a31e4a328c4f050a31b47ba8b018cd6057c7ff4a8181da01742d386f30dba1b6c37086f70742071c5408c79120616fc06784c319020efc43193370cda0a143229180950303b402e86dd0e5a2a040a98b0112261382540c0ed02221b6c370872d0dee059c2bf8a81266e0a1490b8075034a010c24f950e9503071c076805d0dba1b8439683c1247208d4489c5bf097e19f20f1c51b02221bdc63983d303c6522c0b141e38dee04440f181a11502) (q (ReplayFast.packedGroup 6 0x4c043a980d30056292a05ac6dd0db60c04183869305523d447ab8f5925e2461c3628647009e0b7c1684037834e14bc17d8091028e00dc7ae845d1e410246792845d1efd00de01b82fb0de61bc437a86f706020c14154877b0eb602441fc83fb1d6256146554091812220e406a8f2881671e043ec877b0eb61a4c15486b308fa127c24e809110721b1442b80b3016a3d0431186a485bf07b41a281a72e561dcc297857f28e611f45069187009a3c8c7a182df1ebd28367a88f331ef20b7e41c82df028d1dce36e811485f7269436e86db06020c1c34982a92406485c03a803f05a2003400980430ee63f847a88f670d8a212405692d302a2191c7bc81ed068a0bec7c7477385520c044d2830700ea00fc349921724060b440068013137e004436d86e10de21bdc18284590ee61b247fc973f02be27761b394648ee701d4009800d007e485c36e86db0d8a212405692d3034e054432381ed068a02547ac8f6b1efa0bec7cb409580ea004c969852f0052003c01f921724061bcc36d86e10afe0d940d2947321aa11f404a8f651e863d8c7b082750c16064c53240958dee307c3b9875d012a3d2c13a833714a51dce3b99391028a3dcc0bd8f6e937f485c36e86db1ff63d747b686c5109202b496981510c8e3dfc0f6834505f63e6a4d2c301060e1a4c26486c9134a115421f84571fde3cfc03a803f00263db405d852f2ab5269618089a5242e26fc4e28fe708c63cca4e2c049230d26fe26489ad950211242318f34934b1a4c26486c90de61bd41808307135a104c4d289b1893619ec16849ad8dee3f9c7a884631e66480c03a8fa5007e3e3c13a81a51ece0cdc0cd8a52934b1bcc37a8413009e2442175c6a905d526864d091d704fe40ea4d0c27304ea414a132c39f037e0e6212fcc5b17f2080c6a44259979e19545c741858b36167c52e410b821606120b9c25904be05cc132825904be05cc81e4999874e5b124c3cd331afa0e8c6e14973966a53cc5b94271832605da12fc25904e209dc12f904484cb099481d49538e0a56c24a1c44b087e41aa488c41907c2126a46bc455255116062c485810b8922ee2d185a51ca922761bc88ba86ff26b43cd837e910b25cc488437f910a0dfc33589ad13322272339c13b22010dfe442837f123e19cc1bc89868ce719cc1bf891f135a2214006801d21d60c2c119894318422772339c37f123e22141bd88d686ff26b4339837f026a26c2339c89d110a261c4a993310ce5254e1b9895291a70fcc4f7489d934a221450689a111a6227410f89be9343221433b89a09363237444849ad8e4226c2475c8e706f223aa4d4c3791211250e44289ad1352197c51a489d913a020c040800d0036250c0d1813e913b250c097889c937f2214a6d89be913b28544e2889c93030de44c040dd810e021406e49b1936222143358671147526c644289b10cca26a24eec36f12a5250e4d289dd229a28244a18a15910a2294506ca0d0cd626824eec9c5220222724d2c9a5110926fe50a865f134125ce1bc8972934b286433889a0914b1a5457c437fa65a0dfa44ac081010a4242448c8910b4616942cf89bf229a2772448c8950b42166c448914d114926662cb8593133245344d24af988165c8255ec00d003a2af411849ad910a19ac32989ac91532834339c59911510dfe215888506fe0b2c875894f15f2235c3398a3a95f3426c4424abd860208ca55ac68d11d10b2e21582cb06fd2aae37386eb0c892aa6124828e949f1144908427da11e438a0cbd0a122ca065c874417384d609f413b91ce82e305c40b9937a910b1c84442495f8d1e257a524c42b06fd27f617e837e910b221451f89fd149226dc3338a4f010a3d1a553c6e725292a163958161111e1c9a367c6cf22921b2252fc3292471284622190488f93031c043808522d5149629284188857021404187c882fb10aca1d817c93fb19544db476f8d2a1dba4f7c6950c31247610b9686920f29e455e890714ad24566dc859f1565244ea5c8af091ef167c2cd8aea90ab21542cc8595154d215655485a31af11f8e3f18d850b3e2aa23f1c5990b262aaa2edcb0b0b3e3baa2e9c5d30bb64c423efd5290b3e16646e94745825e3fd2390c085010e02da38fc69708224dca35dc2d10d6b03a4053451d8bf6084c3c343118f761ec4025913883c715ac28d40bb8a36044437886f50dee078c19b831106de0de428e80bb0d6a245447b86bb1a5e1d94a0246bb8dea1bcc47b8d2d0cca50ac37a88f71a121c8469546b58de61b7436d86f50e5a36d49598e8d1a4e0f4c3b283a11d223a54332894526923a3c34d82490287193c08ac7ad0cf902ee28e81e306220dec1bc836f066e146c08a81430176154e2ca8dc48177146c0f1833706220dbc1bd851d022a050c05d85951a6902ee28e85530eca146c0f1833706220dbc1bd8115028602ec57d8aff15f21bec1d58ac681770f4c1da83b10a3a154c17e87650742146c0f1833706220dbc1bd811502860ba408881a5034202240b780bb0d761ad47d546bb8db61b84140818d06cd02ee61980bb1b011ad63798fb10e3e1ad43328ed71afe1cd49f393d08aa70f4c1d0851b03c60cdc188836f06f6147408a814302221cb45aa8a5f076206940d08b651766154c0b793d10df63eac3ef87e30fba2154437949b0e461cd435a8bae82870444a1586bb0286) (ReplayFast.packedGroup 6 0xaa4182830101ea07b401883f30d261acc24f806d1eae3d2c22b82bd028a01a43ab8809095a3d6c13584c7017211ec7aa40b988fe267a036c015055200dc01880b900da3eaa05cc0310dea1bdc034884f0e9e063c0cd875b24ce02e47b441ed80623e2c7ca93d908ae3d24036c06d017103d636e86930d8a03d47c582bd0cfd03d607a80370d8a1b7436d8301060a1a4c12186470c8a018425b81650dba04540d382a90a5e07b49ec81e525020b241a281570052012c034874d0e9e4e2c3ad8295028e09dc7bc42959eba0b547b64277a8061d343a7938b0eb6051c7af82d51e8907b629781a71f623e9413581ed068a055c7b9814726d2500a135c6dd0cfd090e01b86c50de61bc4180824321f2093c7d88fb3004a02b47d3862504ed090e07a80370d8a0c04182826b27b20af40a280ad052a3f9c61f90051f7e3f2c7f7834507b612c4121862b0fd10a5637986f105be09de7228b890cda38ea135cfb11f663e74313826b171103d637986f501ea104a0b2c6f30dee0c1c349942d285e02040a4cabd05a103d601b83010d260aa423e849102ca0af48848f4a80db5d043ae401580da008418086db0dc2005407e83050dee1bc4a328367049e188c1a280ff04ee1bcc94b8023001e1bd434986b301ea02440a4802f04e6037c20c829508ae1cfa14acf850efe3de20a4c6f30dea3dcc7c18fab1f4e4b6c252844b052a1e0c7d288092852255207ac06d00420c0436d86e1002a03f418286f70de251941b3824f068a09dc379929701ea008c007801b0dba1bd436280370c8a21240d3841901be3dcc7d890fb1f49037e37b82732d7e1da2036c301002a03f418286f70de251941a280ff04ee1bcc94b80db1ee23e047c592db005e09cc98080370ea601b200ac27700ca00540a4816281235cfc36440158dee0c04378830505f60c0437b86f3252e09dc2ea8015003650b439880df0046003c35980911f56128437986db0de21bd436f84191f4a115cb9c87571012137c271847f0ba23ea42c584bf097a157a048c6df04ee175400a801b285a1cc406f84a10db61bc437a83070d261acc0178767006e02443648069098a1d5c2af88092846162a3b4c6f30de21bdc71f8b8d0402324a3b3c2770602175400a801b285a1cc4011800f0de61bd420c8fe121fa3fea39fc4451fd5037e06f80db1f291cc600a801b0db61bc437a86df1092510c27591b30b15175613b806506020c142ea45dd8de21bd427593048bab1bdc37882fb02d112ce2ee8b7084ef0c04007830700ea09da257c6db0dc21bc437b89dc889f1bc437b8ff90baa2dc21d7c6db0dc20d9a17dc14b28c90b7e16f86270c523fc216fcfc10c4a3ee213bc305060200dc13b40b381663c8213bcf3f0dee1bcc94b8f2b001e008c37886f508323ccc3058d9d1c7e0df45c34091802a006c37086df25f207140e0810e80cf45f45bf403786020c1c4d2803700ce02447fd8fe11fd6114479c8259808601d2048c305060200dc0338c3f0dba1b6c37086930d8a19140488fe71fba11342288fe31e66485c0af80b506cd02460338305060230fc37986f5060e46fc209934709d213b404841658de61bd41688145273502d687f90f905a1024605a8165012247020b2cf3f1fde113c7ff40b58dc21bc437a86df0b165a0c8c1829b0f09024636d86e10de21bd436f837f08ca11440678fed029e5a0c14d836480cf1bc437b8301060a024403394648123024417d8037134a1bcc37a86930d923ce47f0873f082627144d840678dba1a4c362877b01220dfc42486c505f600dc36e86db06020c1c34982a900ce3ccc8c392f12452054c027804d0c8e0b4416f816480cf02441bf8849096e0d1401b8301016a48a43d684351ea23f7c0338259028902d604881a7068a0bec01b852f02ae1dcc05a814680cf02441bf8849096e0bec01b8307055213840df8773016a019c96d8f8484b30af4048846506fe212436282fb006e1b7436d8301060e1a4c15482591fd2400497892290c8e055c16f42598056034c03c805506fe21240d383450de61bd425784b30ece1da43b6847d0fd61fbc20994731fc63e947eb85e104ee3f941d7873104b112ce37082e71fae3f6c914854d0f45024601b89a50de61b7437a86931fce3fec20986c5091219f201bc78108ba26947fd86c5200a11147f78305060230fc907845b1ffe019436d86e10fb202441b2803701020afc161829b1f963ec47cd900300fa0b8413984b310b91f6625b854d029e10d400f8848806f1e0422e8f5d01a60c1418086f7187e0d144d28ffb088a3fbc25b920f0062019437986db0dc20c1c349809106ca1f641688145157a4b4c01b88488fb30af4a178fb1037e09cc3bf8f888f03269436e86db0dc20c0418286930f023fec79f8c3f0d8a480c90b82fb0c8a0b447f790ff08823ffc0af83668f031bc437b8301060a519422c8443134a1b7436d86e106021a4c3c08feb1e6a3fb43629203242e057c322836721fe0b423c0c34506fe269436e869305f63ce436288490f02053c01b81148f031b743bdc2bf0cfd051601280132285019e01580d3034e033437986f508260f7c8c3847d086a013c02688390a5e1d740a293ad1eca09dc03347739ef2461c026972b1ebd1a961a29464816b4c043a982fb134a119435280b5058627147d2802f04ee019c06d8f8e8d4b))) (q (ReplayFast.packedGroup 6 0x1c54372836f0ac632dc23685610ace1d24654446d86de0dd41b9856318ee2d043b28cd30ab21c5438b870f0df21b942368ccf0b8e55ec39188590ffe56442c5852b0bba102c64d45c78e2a32dc088812f1952140cabd86f90dc61c8c42985a11016326c469852088db0dbc1b98c7706ea2d043b28cd30df21b8c37386e50cca1c8c42988590fba205c3ff85c708da326c2ee85a11951177629581a119160fcc82084d502c60194235446d996e246c02981a50342027c0b79041278a059c634868b0306162c66184b3054a11b22ead65102c5171e09795b88ac71b9c4f2455f8cd6184a2acc6e70ab2279466b45598e2e555228dc1c70b99139634682a30d05138ea8f805289bf244c2d194388967009c96896168963538ca7d446d8d060e7c236954a895f1a64b4544ad9bea1cca158c6eb0dc60d8a156c2ad24760abc8f042ad85620ab48ee419f837e067a254c6c5062d129685887c524923922227c6b109821a0a21bc47508531a2c14e441b86de32321c4c48d21e90d7e2b585711b690c1e03180cf003e10da0a2c0ef02890bee2d583ce85bb03c49e042d58c76190c377429787620a9a14ac6390c7d09de19595272a8d09ae142864884870ba414541e38d8a13f20ecc0cd018213f20e8c2bd062905ee0e1815882cb0a141e74145a5da004c03a40f5838e173a06fc05d01da033a05ac7bf2129025e0f28283049d0256142913300e9024604b81a480d34dac66f406799de359201bcfab1f4a12147a5402d82ae1c642ac40298c82433200ac015005a00a479440158de21bdc180830528ca00dc01486f10dee0c04182801500ce03d47b181451f2d019e121801586020d1401b8029002a1b6c370869302be3dc41b3836500ce485c7c58f6305a2069486a8f81183e4b6ca30817a806f0c041838f9280531bc437b8301060a1a9401481e302c60c14180802d03c600a479280371e7230fc06f8061002a1b6c37083070d260d9404a8091016a093c0348025094210da048c24b0121025636d86e100520c14180802d03c630fc1b28f25006e3ce406f8061002a0c1c79a84a500d2037c1828301187e1a4c05a803703b2018404a81c704c60592034c1ab01c61bd437b8081057e01a40ce8f2d031e3c9c03e80fb25b64e3c9c882e10f263d040e885bf0bb23cf20f1c30101be00dc183869300ea004412780b38d521b2204ac6f10dea1b7ca38406780820702014c1d901be00b418083050552057c61f815d06b63c8c79883c7035a019c79593d903823c84014921880cf1bdc19b8b3504ea3cfa01bc1d901be00b436e86db06020c14362803700ce191487c825302be0d6c79f8f411e6a3cac798862504ea0f1c5ba40678fb230fa01bc1d901be078c03084b702ca0c0418380370f4e02cc0e0403780c212dc0b281a7018a00dc264802d06020c1c34982a904d60044009824d01664d1c01e8161034a0b444df809500ce3d9a059c01325a614bc01481a7005a0c1c79281630afe051c022804d016651ca135c6f311aa461c79f8f2b1e66182c13a8b8683c700dc36280df00c200b436e86db0dc21b7c18083070d26191405a824f04a6020400883650536157c03a8f3f1e823c9479a8f3d0c4a14fc70e41d981be0c0418381d904d6078c07a82950d8a018400a86dd06020c1461f8fff029e0dfc0b2884906be417a135c5eb01be01841358277052b1bc437a959302a64c1213bc5eb06020c1c1828c3f089e053c0a981650b8e457a135c1d904870c0418381e39f26059a0ecc1d902d5070637986f703ca08c20a2c14516e1037e1808307060a037c02f81c1187e053c0a98165018e07647da84eb22be179a0ecc05f060a0c040168c3f029e05940a986f10dee3cec07a85dd09663ce20e0c0df060a0c040af80f502821b6c37086f10dee51945b8815306c60e840e08f77006e321a0e0c6f10dea1bdc0e081d92849070637886f703820766839941e83831bc437a86f72d19051637886f50dee146c0f185632d1903d602f85eb0bca13ac0e2816481bf0c0418284ae817353445a1402d806e00b4180830501bd01b6027841a80d3011409f40678de61bd437b921b23a619b4033402d86020c1401680db01a63e2c9ec8f48805b00dc03680f50de61bd41808305055200b47d58fe127b20af40278f57028a4654884402d80da005437a86f7055202e4121802d1f1e3d44427818f0336499c7b3402d86020af40a286f30dea0aa4027841b08fa00b48848f48805b1bcc37b8301009e08c40f281d9002e1bd415e8145083611f400a82a90382499c8848f4f1e9a3d0c16e802d00d21d349db829683831bcc37a8301028a106c23e82a9031e068c4278f4d0382201c9d682672865070635984ad09be3d6c25081c102c9090e37a86f71f163e947a5884f031e066c7b281ed809a04fa05cc06d0de61bd41618fa50092206403682c31f4a012400a86f30dea1bdc3598fa9017201a40168f65027e028c20940b989461bcc37a87571012137c23e841280db03d4180830505521acc1f9803103da01b41618fab08ae01a49d68757100e090c05c8fa884870c0416180690e9a514c7d582bf1f3e005437a86f70d661ff440484ad1f5e12fc121847d2336028427284df027e4b5c2e884a91eca3e0c7d9876324f20e247d142439f6211ec2ae802507b23e9c7a3824f094a10a43148f9c80db) (q (ReplayFast.packedGroup 6 0x1bac373857b087203e40f7955c8723141c2db854081f315ec3d68435018e10e4aad85870b0a158437586e70dda1bd420f806318d203e433e8c1f0d1a10a4342877714a214ac191832907e655241cb861d0f4659641c886a51da51e8e38086fb1a751a961c887731866080c65e461d9a6e0dbc65b43978dfe141c1cb85930c3a214440785410b6e1f1230ec72327f2119e3358f00872f164c645836f1a1d03e635280630af610d40638c690f5a130c06184392ab64b4c2c283971c4a307c07c43978af61eb421c955b0b0e16142b0841f072e3ba430e8c1f08521ddc7738c6f0ce231dc23343978af61eb421c8435018e018c63486a5183e0e5a28ac6910d910e5e3d684350986030c21c955b25a603e21c8c67109b2119a07cc6eb0dce1bb437a85150cfa1a3421486850f462944295910d07220e5c87a92892326436c0d980f88d4b018c2bd8435018e31a43d684392ab6161c2c28561083e10a459e86a5193532d637f86fb1d891a9637586e70dda1bd433e8c1f0d1a1a143528a510a560ca41f98c772c1e19c42334c9b9bea3bf263bc4d909aa398a637cee307f6398a634c1232a311fd632887f492871c14a6446ab8892250a255c6870d5511be255846e83c703c40f14c5b857e55f23a7c7150e9d02560768094895303c42544c4f8d2231ba621c57f243930fe2bd91128c6b1c5431a4b6d8e3a2db2613c6892441307e3438c2697f3142c813418d837a06320f4c05d03d10426196810897931a1cb534bb181fe534a598c33316612db637d8eda96cb0cacaa34b598cd6516a5aac3df07d214aa59ece171c5e16c471247898f5a48a424d4179a802519a07cc1790f1203e2246c04907c2123420b4b358dca4a12350c2ed0d421afa589c2e916031324361470d8cde1c3421185ef047218c257fc30907ad2bee34e930e95f314049be863e957b092c0fb4a538bda1832525cfc707a528ee097816c927b24f439147498b0a1d22360c7ad154913fe39a84ff0d8128d621c92ae944716142f547ed8bde1fb2510c6630472487a50cc69705fa521a50ac413269e1062506d5df188527761018f868f9f183c3e7823c937f4bfc4df8d0106f235824dfc36b06de37c211dd1ed2c05078e25d81e28397096c1a781cb26da08ea3a6c74d114526c60d781ad10c51fd62f793dd0fea46ba4d2c6b10cf907ce34e81f2933f01f49dd4525809a1492121c2370485255634e90d30fea18ba11ec31d0671077e0ef823c9227591419e48ed81ce058a46ac3a10b4e52d2469c3b106521e1242ec6890c41210e9968353026251223c1cbf510ee30d236bc20310461f2c36b860e8eff17b436991690cfd153e3c1877e87db153c42e83ed038e53f49df972f28551ce633386651c99157642187388a9f071c9df806300be071c26385cf0a9e5c3c8fa855c87db071c26392b9077a0ca42e7871929020fb22aec8610d3d153e2bf8edc87db071c0d19279098e173c04183ed11a61a7a1f6c1c70346020c95c83bd0306069426385cf07da0ca439695fd0e5a04ac013923d1a06092c2a7970487db071c0d183bd24f24ae426385cf034a0e540c180830bfa1a0c1f69625093e01348ed824b2df10fb638c83ed0aba15fc87248d38b6a50aa42ed1030b7d213e0d587b2902f419c24090649013202440b8b969073001421a481980420094ad2876f0831205e878880907f22e1a0f0c04d03c1202692590f0900f0a1412747ff87460ea46d24045834601140d040d9a1be4aec95080d921111ff6081940e82cb05941b045578b8217a425b85568c47054c38c86228fdf15b421194c726690d0609a85290dda1434287960d06811fae07f8186814f011405347e9971e19b472047d9aabe50523e2cd5119ae0dbc78747a3acce55ac73447959bea3c3a3bdc77b0ca2196c5c3478384d226823bdcb890cce2f22252c4a524c61dec335865f1e211dee931877b1e291e066d18d1706d6324a3bfc9a104ce096c821477b8c0e498cb2047738abe19aca96476d804a0a9a3b4d5dd0c1d1d9e349821929f11d8e285850d2e311d760a78329275d0c1634983050da11d5e206852a8e9b23b41a946f9864204c41a0461d8dfe1bf438086fb0df228847758ec51a8e3bdc511861d199a054c2bf837b177a188e12492df0ab65804218969700e205aa30ec6fb0df2288437f8ec50e02351c37e8ef7144618740a9857f0e7e092412583530c461444218855a8c471d34311474f8bfe10c4322474d809601040b44623804e0484b70461d8df6288c37e8ef70e02351c37f8ec514421be42fa861d199a054c2bf874d08620d4c11486228e9b0c842ad95c906a51cfe19096008c3b1bec1bd8bbd0df61bf477b87011a8e092451186ff1d8a288437c85f50c6a1cfcb4b8221051a010c30e473f8df61bfc76287012c02351a399c69905a50ab62d18ac885570ab485f90af055642e2398cebf0b623b92352cee71d823bea321c3292a8518fe37286ed06c9189e21186328c4b1a4c34c84f883e719442f781f28c47085445145dd8a1644822acc57b0f2911b608f8ff488d71b9c4f287170e2a11b469b870f0df21b9462d955f06f62d643b28d4d0ab217740978d0f034214ac33893f920820fcc429885902c6208c3ff806508d61354690840b0e8a35248cb8bf88bbb1c5c23696228b8f0bf41eb45598ac2159c3a48d2a88db) (ReplayFast.packedGroup 6 0xddc2a7827911f20894b7348c391b61cac9938589071d221e10d8937134e0dac1b8890511b6232a10dc21b0e56161c2c4916e84371cac393870f0e22086c2c3858922d9086e031865504360f1c54c8941084646e210dc06310f249f421189408393032405f806100ba07244c5896d1186347414783170436260c333888710ee24bc1df8a9910f1221e4c7896d110e23fca18897112ea15b402f806106c20e840e4898b132a5a849fb94bd131125c603096f92d4122ce064806100be0d8459a89a32a0e0ef2443c8c31db6087c4c181f9110e562c4b888b300a525c64b681c9131615fc2c4858512ea263c4b886ff0755221e09a812d110d3b6eb438535110d230e0e480bf00c20174461831904f13476030805d051a153c4614a9980c2017c502c34b069244c24b1c5ef2b5521e6030805f0a7b3b6c90941c990f21c74064805f12da07244c4865f0a7a24bca1888ff140a258c1dc89950752451443c896d0392262438e853d286223fc4978a0512c626541d480c90772197c030834f24252816191931f13ca221e4b885a3110d14f6502853c83932814031806103911fce02f805d0fe605aa502c6db10c121e6064806300c2017c4c7896d10f215f44ba8a050e1e1c4c1df8989125e108c4b3913f069244aa502c98f213e21e64c788790e4d07be2f786510c1907a6549836f14f503e637a89cb06863d5407c932d0dda1b9c375832703f215842c285870af62814b0681e903de225c02984e300c22a647a187231dd234727a1c6ff0e022502774c853104654843094d1d8b3e229a54cc28f0c960c2c2524a059eaa16144e586ed1a6e585c7a18a050eca2a64556866515b92a667aa85870b0a272c37696171a6e3d2a502cd3713961bb4b0b8f431eaa161c2c295111a6e272c37696171e863d542bd932d140a1bfc3808d1d0b4a2a62502c343043a34dc4e586ed2c2e3d0c00c8f550b0a15840fc80f91dd22b743918a051e4d05d60ba80f913960c9c3768ee9026a0d0c295804f004e5b9408c494b92963d64789866f1c893d6633186571c7d252e5c68bcd0caa2f4a0f8c2e3210a252c9554175826a0d0c1eb82c5267903e67aa89cb0dce1bac3768135265a3ba498f86f5003e0b2c07c81f10c9605d27aac1351e9f272c7a6c6ed0a51294652886828d570fec3b942e385c61aac83a4f4baa223d0e09a932d1e834c84476c1a1034a41044764ee9864a272a752c695081647da74dc5fb03ca186a5f2cb3706fa31b2596c57f0bd109f65968be4832f065c13e4e298e5a1b2267ecc9119870dbc68a4197832e066c0c8909897bf55e47748cc297970ed41e94b7982a6059a4f9c6f5260a3ffa3f2c7e52c7e493c71e867717951f963f28e4917be2f523f2d24d249e19a45c6463b8b363a6a31ccee50b2a3a92141cf0b0b263be20e0ce330b2638a2081ce2d0b2638da04bc05d0082079414181c100ea093405e80c3012e040c31d863907be5a5c79284348c731c5c05e805d13e60c84002874c820707940208283049a01d404b8717018202f40e0805d16f218e47a1832126621bbc3f28f41223a33f41cf81031e95235e22188d69e97309c89c4cfd808201d4b578cfc9e934a84957843f25753d060f28283049a3d047a14f459e8a31b45b3837b1b453d167a283792d813d16649837d166d3d0e0f282830082025c11889f30c2e07043974f4182b64cb25bcc1e500820a0c1268075012e02f402e8b789e63031421583bc9e5f1c642ad91ab0dda3c92625c2ef05ee312a3d1c6ff0f45395e72b8aee9e4f4b442954f25ab7642f267ec71706cb0c841b24b738a0e36da5adcb731aae2d6c1be8cfc96e72dcc5e683711bd52dce1ba837316e5295652a8f2515220dd455f4f2586e20df45504a5594aa29ac1b98a5693e7010411885f513e5395e93285a51cad39e66d68a8c9ce751ec6d84bab8ace15c45d54b798e2e079492d8645046217fc3a64b2f97aa2cbc1798b789cab09cc9134725a4ce07b430f44e589ca13043924a478b3a16940dd46059b4239240dbc379192106ce88d902b0356405a0d8c68d0c0a0a8433f41a9835206c40d581b722cd06a652381a903664462523ca47222138062f084f486a30a8c1a84d37842e0d0a556cd3715c2167c7394393810a4bda085c1bf0726042a551ce011caa0ff473c4a8f951e2a8c5564ee999ae16dc65b4edd8b5a16a47114949869e2522682cd0525e93b6e1a791449d83443c8b0922f23f6072c9454ebf83fe08045f54ea98b4a16845624e8f84062512712c7b1265a0eea6f4d48f0b46532a6e9c1c307a64fba081c6ef067e040c05a4dc38dce1bac3234dada8ba2afa6c2c2a10c0a5c423c3d1210dd21e1a6c0c5991c4935fe28585590af630fc63483df0a4d35c64cc8d70896b4d1c25a402d8b8600b26bed347104d23f647e88b09af319b433b8d9c9acb2dcc3358b669a9b36643358dd49a0b36448d54b7b9a0a0dd45bd4a8f95462a3a560c20b0432009a551caa315820ea454840d381a644da69dc667163d34de2ce85a516212ae6a2a961e95470e941d18aa2922b24542d1859b157134d66d68c9c9a672f346f5837719b934bea3c8d2d86f251da691c5f7225d33be41a8d2298ef0de46f14c6f9bd24dc466d4c339b3a32341bc8e3e8f8b336ca1b8f148d4b0e949e8461da86e336a1cbd44f1631041e083817a83df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c962cc8e2c9bfb2a4c2cf8d0e95972a4c2cc8d0c95872b0c2d2859f1bf92b0e565859d15853ba617f80ce9db72abc2cc8d9892a314d419f822304221bb4b0b88a28f0325443c0448580de1a1202ec05d237a11fc242900e9d5314a4296850d082e387602481a49c1704bc2c281a50bd64c242964e0982761d442968529009e2762589cb13233525464a88cf106de31b23acc759096537de2c98e2c9aff380c2ce8e369adb364c2ce8d9a9a3b2d545534d03ab02322a675cc8b0b3a320a560c327158131a6719856b1c3904660278118958304ecb43821d09662b040608c6781520692568c13b2da92b069a193228ec71ba43b148cf837e233c2f3849303452a660df81a0821b1d2409785850bca04340d04a4b8cda194c5c44a3795a6159c5634a279d5237da005c00b1e4d0e4e00583929437002c7974a1780163c920bac00b02e928060058d7e93e3002c56049eb801631a23a6c00b0e99279e0058a4a93c7002ca54434180160d02311c00b0c45206600588188ffb002c3fe49df801648f24edc00b2c39273e00589da9377002c98c49b9801644ea4d9c00b272502d600580b4925b002c49642dd80160b72259c00b096526be0058d028eab002c3aa49ab8016457a198c00b0661269e00597369347002cb6148a38016228a4cdc00b2df5265600591da931f002cb564235801608d24c5c00b2d45262600596249307002cb4b4975801652ba4b8c00b2c1925b6005923e8edf002c3b748458016211227dc00b09f516d600585b48b7f002c2df429b80160a6a4b4c00b262d259e00592e6819f002c06740278016009a4acc00b25a125461bc91d892934e2471f41b7836e36824a0c5950b4237ea49fc5a3159924de2cf8e0a925f168c2d08ac284574cc411549178dee2182487c5a30b362b2a482c59b1b3523fe2cd8e1891f317bc384962a91c7147c36b48df8016179c16e83d6919f28a42f348cb8b3638d2460c5a315a122f6b6f8c849173567c64548b38b42380a456c59b1c61229e37b8321107121e643c8d6691430e849e840cb819633aa44bcac511271664704488d8bfa5c8a366c6cd002a416a445c22b1b390ab62ca82ac910f1894332965a90ff1a6405182d090f30dcc675487386f23222438cd150cca345a40bcda10cca368a3f9c379191d18962ca8e268a4b0dbc64244f78b2a35b2271c5971c1103ae07584f888031bd443043af81d20c5a1c7ce13080238fa115c379191901be005806e843704840ebc00b2c5107261b78c8881970dbc63340c9880a149a05fc3950311018e00581372d490186125963880bf017c6d18cf106de04b4636405f80be04b48ec405f86660de43c0405d902e4032005c00b264e21fc27b914680331b0c8558722802f252450091228017017c02e816b03ae006446f806100ba0a34005821f0de6005c44b89eb0b4222844e7401783ae006446f806100ba0a34005821f09c647cc471400b8032224c0e481d711be0bf4030805d051a002c00b82330fe622b402f805d02c604d4459401980324e92029c2250d2e456200cc0530fe600642bf857b045500662b08053017e07243f9889305d2075c031806100ba006443888e310f221cc185828d043e149406483af10b21d2c065899b13ce0b8c36140cb80c601742ca80cb05c61b0c50b40cb8b462232064c21f019219c433289a68193072418589af0cd60724185821f146d02fe0e487f31126075c99683532312289c09a83a1114e232c4dc89ab06164fdc4d740538196032405f80530afe074e2e785e680a70e3c029856100c601842c58625144e268c0e9821b07425c142d3872f13e2218c443889303ae0724185879b16b2232a443c9f110c6221c34a84a48c4b222c7cc890e817f224c0e480cb017e018402e800b002e189418582fd051a13e4119918d0d8d189644981d7019602fc45c836f117a074c3978fbb0c4a0c52443c59d0b3626ea1c7c887071d22ae345877891434634397489387ae0722115c89300a5075e030805d04f2095c05f806100ba002c00b81d70ef208ac2a741d784ae018402e81d70a9d221e2bd92148ea304ec7a68750875f3d0c39142c987820f4a115c2c5110e0c520ebc00b002e08ac0058017059223020e9c06100be0eba058c1d70162074a443c79b045d21fe2c493a490f316149d247a9a5c61932399c8211f0d0ee605187328437018c030805f166a1ea20e4c1c911560ee41b988a1043624fc3f985a310fd1fce02f805d025a058a10dc21b274a22842c2857b0fe50ee60e4821b1156228406489591366233c1dc89690746221c47c845110f1233e191931f13ca23fa455c1c9043622849d296a111564cc498f88fe91571eec8c4856106fa4cc498f88a7120a2232453c8a713c6168c45548a7a66a214c41188a710e721cc2d188ce914f07e410f95cf13be168c45349058b46266a47fc8ad1167168c4f548a1a74a086c9748063116623fc1c78c3f114123fe2c2890f0b2a245a459c1c904360de4459858513d6165450d48b3843607241bc8063071e30fc258421b9166086a461c5030e1217bc1fe89fe910f018c030805f11fd086e06483bf0392018c030805f110e086c461887911f2114447fc967227d23e6030805f00ba411c1a7901c9187018c030805f00ba2a641a5834920361144895421b839203241df821b00c201744a888c3117a) (ReplayFast.packedGroup 6 0x17b458c85991ddd2c0618483ce95ab19c42f68f4c8a8716dc283836306ce0e840a0854295a3168c2ca8b02865b0cb4b8e45ed8bda24fa312cde726620c7a2f6c71d0fca189478b8ed30dfe0dfc124933119b62b44a7483d307ae36241d083b506120c740678eef0a0e16dc29b85ed2e3210bcb824ad18c4a4cc4562d3e119b51896312871d0fc91896338858d0c4a38343b187488c4b19c4312458d958a1632565c59b1d5d2b1656295e6958f166c7564ac58ce2164c7134ac18b3a166c7294a93a6ee32e253dd49f150d289ea068cde927f1c7425248c1ae0a0014b8c489386fe1c5c1248aa90c8e0c243578893076a033a449c37f051e0d84184814f019d1be610e86f890e3260c50b458d9c6219c4780452591ee168c58643a99bce0c7e1bc8cd8855b0ab4678837516cd0ab61b9837d169d07a627683b9095e53b48cd40cb819621c42c6804500be24fc33280f92b82230489640cb819633f406588930752017c022831f055a07a4292859f1eb637f2292c6f5108a161439780bd018e17ac34584f8855b0ab40979321220a06940d090410392060c0b18167007a039c2b084b310c60cbc15294ac863f032c18f81e90b4614924edd1e306de564a18fc0cb0752017c156831f06de2526642859b191524de2cd8d08855b1bec4f383d707a6158417483a10e46218c42c85a70e962c042f340cb80be032c156492f8a22276a487cc850b2a3222482c92f144d224e022805f112624141b783750b8e2cda482cc5106f60f5c17e8b4e91271eec37b87e707ad205e13287ea8b1b344402f804506de323419180f913ca221a1d4cd191126017c0658ad501f21632065d5c10089017e3c0805f008a032c557931f102d032e1b9804500be0ea498f878080bf01143c0805f0f6101160278f25009e040c43c8045019521e602788791c6e3d0c3c0804f10f238dc6d18d17136e0dc402f968713ca2e3410e86ed131616742cd8e032c2e384a43cc781009e368c68b89b706e22e341a08d668837106c2d189368b1b168c70a441b921e2b12027c04f083616341b78a7b055b03e4156479d8d521e722c6c04f1595106e027841b0b1a106c0278dfc88371e04027841b06e60dd44b78b6706822abc40bc5a31b29106e3c0893b19e20df45a7841b068316141a0441b809e0ea654985a31a11067e3489426823b15dc103404f8196013c08e819f06de0dd43b280f9166d067e08e804f01961d9407c8b4f06f6314208ec0cb009e0ea41b783750eca2cdc39d83d3025a27941a183c1023a067a1d4c0cb009e0c7c022c3d30e760f040e381bf0bce52c40d180450ff504761929324809f032c3c0805f2d0e1bdc4f28327064a04741d496fd2db2013c2598ac106e635b21d4c05f0f025a1c37b89e5064e0474482805f0f025a1c37b89e5064e047418fcd090b36343a08ec1a5238a416c82e80e7023a179a0e4cb3d0b5a16dc70c416f825a059a065c0cb1e4a07240658d6f1a2e39341d489b7063e04bc99088451c42068471b93c902de219c3ee93c4863f1e040e480f9039204ec0658d17136e368c1b896d906860cfc5c6804f041a1bb419384b30e9235fa065c0cb063e072440b841b06de29ea20dcdfd12762112065c31f019621c449f841a8197072418f88170196252456383a906de24249908845190e322c6818878958f224c4a4d3d512912b06683859d1a1d252649d8d19264221146858d0f259221e62d88862902f1e0418fc1c901f20c7a2c6c3731e4d0c7e2c6831f06e63b6a2c6cacb063f07244a48ac1063e0dcc07c8816863f072407c8ac1039221e409d87ff063e15845688528863f1c0439188530fba0c7c1b98da510c616346cc4ac1839203e4678867302760df429a833f169e085c1068ac0929334447a5894890f3072407c8878946f3fd475441c98392359a27bc5951c25072627b81c90a4b1494684493f86de2ae20e4c4f7146e16540e4489386de3252443c93f1c1913de15684f71ace221c89644f79ace224c5638a371a1a258442987dd09ee392c6b544f792c2214c3ee84f71c974f140b796269a1b38542ca8e2e958f15840969687223a05b24f3d105112f279c2f2489391260ab6156889690e321c468848939ede224a39cce410e72392a449c8930ac2017c48cc1a1031a059a449c8930ffe0eec946857f09622464482c373120a365251bcd090b2a3432449c8931ed62b1c51b8f772cae0df47ba8b4e958f224c3f28ac71ed704b47b848939ede3dcc7b587ff0776224c9464f778b46384a449c893146f28dc5624f7586e6595a563c7ff158d3dce7b585610ffe2b1c7b7c9491ede21c2563cac71127168c4494ac988260fc2563cad515a62b2456385b710c535c635780ce8fff35c43ff8cf09ee306947b0c1a1242e3d827b7cd6706e6205a7b5c9e52d0e083410e891d025a44140d288a30342063484e8163019a039c85d868b08ee45d49124d67a2b6384a3ffcd710ffe359a25ec6af214612f414e4d719ae20e8c4cc8d189ed3011c1184f658b4a380a7b1c12f034a06840738f61831a058a566c59f15993d0e2cf8ad294f73d0c53d46618cc238ea7afc5991c553d6e1b78c8a9eb30c2406740f9826a03e40ba4f4d959a16647134f4b86ea2e1c09a80f890e721cc7164f438b323222792cf2515a53c9e7938aae8f1704d43c54f2f826a4cb2793c59f1b35)) (q (ReplayFast.packedGroup 6 0x8ae37586e304550c7e5ee8c0484570d9c74d824e83eb15ec2ee40ab8bf23412024ca4b0c4a08ac0fa804901560dfc1a0893f0e3a0c7c32f8c32959b1bd409785850a5a17ac8e28ac7a6120692525c0ab009207d411586250cd6194c1bf83410fe71fcc6cf48878b422b7a330c3791959189633088870c4a4cc45634625910e02ac02486610c49221e3308a4b0cbe221a563c65f0092222a525c0ab0cc22c5c2d18eac927f379c32f8d9c8cc319ac0558653127e19849988c8e927f19ac05586531c1e168c56746618cd602ac024865306f2367a115c93f158e292c330865f127e08ac330865f127e2b32563c6610cbe38c2525c6610cbe24fc0248d9c8cc324fc05580490cc23cbc1d44661927e02ac33049cb86f232ea49fc0ab0ca619ac719866b0ca602ac0248d9f06f2323c998859f159d213674c859915d51d3600780a88cc32b1c77f404980921d940fa43978b423a8a1adcccf06f62efa13bcbad06f632e20fac0ab032f2d645258b590cc22e1a09ec1f50d0102ae024837f027a02ac0cb84f309d62f2c06741978156012409e837f032e12ec362880112e9065e0cb80490e2e04f405583970e3a0dfc49f83b504ee1924322835b0dd20c144ba84b92d050c160b3816b007e4bba13bc37f096e25d20cbc049027a02ac0cb86c507ad065e09e893f076a01241bf8975072e0dfc055893f0dea1c5c06184b70c92191413b835b0dd217fc4f581888157012409e83970e2e0c1449f83b1076a02ac4e580c30d5a1b24348874d0bd6179c2bf884d06b6065c4ae96e3001e03fc985474d827a24fc02483b513961ab4364869101860ec40558305072e1c743a6895d15ce10cc2c5818d15712b9e061864906b62ae42c596e3001e03fc03a96989573059c0b5812b00e91d36024813d127e0ed44e586ad0d921a441d880ab2925065e38e874c8157288c09e8bcb015506260b182590a5502ae37a8049027a0e5c38b837f127e272c3569525015604cc09189df0c8e01843228355000a27aa055c9cb02ea02ac0d281a1242e2ec4b7140ab81860c140558305045a06240cb859d0b26167c56c49cb86fe25d249fc3d30279224eb8986448f7f166c2d08b948e9b49943ac930c8d9f54ac59f427d8182572a059c6870165065e13e819714c619b458646778dea25644d74641979e0dec66f45ed973a15ac5d045b5829e0d822a0ce97233d0d961db80ce827b224c19089cb027a224c2da87170092190435685410a3617340e283648a830e5c2da813d11260c8432086f700921c5c35688a70d9e092c998871d0b1615042f6837f06fa1d343df8677255a4a7c2218a590b322e0a367c37f2e0a180449f464191260c8437b87170c82092c36785ff000a1912367c37f0e99190619086f70e2e0dfc3248647000a18043a6413d8c821aa40244129827a04a2320c8930b6a012419086f7072e1c5c32086cf157220e43224ab984960dfc49fc5ff0e99101648585290a4e10144f5490b8a1a25644f5840d0a591fa630086e90bfe27ac29446cf818613ac36746778fd2072433b866b1d7a2efa439c2cd1ed20b3a2a0c54110e619b4460ce1b0ace3832439cb810ace2dfa320c6491b86191c36e85ff10724b4c06186ce8b6b16d43208893064221cc93c87848c830dfc44988730e7e092c32087ab0a221d32439c74f11260dfc439824b0e9921ce39f88928fd31fa433b887291270e5c2f6837d06f22f943358b4290e719ac5e745b58afe17942da80488eb316942cb8ae68ccb1a44a5545b58b8616d2103cbf9040d17b66bc8d648b6b0dfc2da85ea8a8319dc335857317450e5e2a08396840f105c103454184921c5c1bf8153139e01c4146804b02c50e5e332804912161d642f693530a8215842b38397127d1506024890b0bda19949a988c10492150463a86650bda23049a9871d0492150443946658092242c3ac83790cca15841cb96568ccb012448583791126199412485411a990e5e1248717065a0dfc1cb490b86162aa4610804104921c5c1bf832d100201cc4ef890b019d213632386490bfe1ae23acc84d049217b4460935318ee2ae4a42875898ef322c3358cce957315ac2a0871d10e733143358872927f32143358caa918332543358cde912737243358d96909b1c741248379109a19943ac866b1b2e15046cc47598e3a21341248dc90a82375239cc12f0eb119966d2866b1bd917b61248717065a0dfc2f646058b4652da2c6c12b1305012638e84a50e3a1f942c6804904921c641bf9601139e1bac03888928b1b1c743f280490b1a199433582490e3a1cfc30240498e3a129438e80490fc917b637b83210df2277c460454381fe062a2a0c5070e2e150c2db86eb0a810126024858d0cca19ac7af43978ec65ca4293813313be5c641ef970480930e5c2c6866b0e3a4d5402494e90b1a1994335810d2cb644b21cbc58d0e3a0e5c99885ed15710e5e2c68665072d17b6b26858c809324fc2c686650cd638d438e87e50e7201242cf8396809338d470f82490bda38443b18717065a0dfc0979531034a01244ef971916aa192a58cc32907624fd4a4c4a1f98ee334a311ca1f1b9917b628185b10ad61c5c2a086eb05620d9c1d0814120e5150637d87172e0a191c20f869b0a82204c8cf458d8e3a12942f6858d0e3a1f941bf857f0c4504a6094802695ab277cb8245ed95aa) (q (ReplayFast.packedGroup 6 0x3a9e1c287990ea6489c0698ea683ab06cc1c287d127163a8c75d80d503a93af60698ebd08ae118c8654ebda1ba11748644ebba00e402ca3f90089d53118c22890ce9d4f42a422590a49d474064818947f20553a760da91d09ce312e42f24e679daa3bc42db8f189b53344c3288d1099b3168c2ca8b089933168c58d4bdd87ae5cf42c4891325e633fa269c4d31d0903e607c853495e70f5c1e98ba507812bbe74e859915dd2b6e5ee963495a3336473385931ce11d663ac8adb15ad2ade57985991d412ac6a668a6e94fb29f42d28c9895072adc6d48599156129fe5688a830b2a29fa568c5a30b32329a52eca610b2a2972559cab30b3236da4ecc12f13b12136568884c961f2c3c2cc8ee494c7298c2cc8bb49d37424c4ef89ae9b971bf437f8dca9d1b0f1435f4af7a6422bda54eca9d0b3234f24a8c13512a10b46042808105a1253e4a78e8c9cb7168c72d4e8d844a3a32729c3f31ca50b3e2bf965e82931a4c042808102920b3a74cc37516d13a562d083fb1b292ade2d28597156d36ae6d58da70b3a36e2748cda70b2a36a26d5c59b0b4236aa746c695067a1bac19383250c3e101c20780269a4b3494aea95f2961b3b8c2cc8b0c9cdf39bc2b9856d194939be64385671909340e748856d1c2132a62ba856d1d9129f653e8597150515c62b88ca50ad632a2460cd0311812a2e54585991991396e2ca8ab69caf02f418b451d914a147448591209cab0c142f54bcf8b0a2f3c2964abb9576168c6dd4b738a0a2dca40bc817073d259e1ab89670ea127660d2809d1fea1d242c289d90a59394e0fc8b1295ef04bc2c295908ce72bdc2cc8eba823319cc08c46378f7618dc0fc95f68ce75b643398409026d04e6204898a824f04e409387549c9f466c4ca84ae8233175c09d81192db125cea79897303fe2f6a589cb130771392e54885a519e52fce5f9859517ed389e26c8e6e95b335fc54a8597153528ee4ac829f222d22ee45d8ad8929716144f3421b8646086a055c5f50155032e38e80ca9033161451d4197832e252a1c8c70507211dbe00e88188ea30d5c3b741758ce61d4207cc17501f101863008060817f06fc05f4d2789da57fa596c5c3165932e60178e54931f030c4c743578bf232e2083c357020d273e2869616894f1a3c253417180f605c24d5c719139d1fbe32f87ee930f1a54910481980222062491c98712450416aba8104931f031c4d54331aaea0cc209bc98f026d32662cc8c98809f1c740278f750ae615b46934e1fa5464ac4222908a9ae70ff41fd8d72962b2c5471185671c292c562b685731d29176e2ed85930b322c52581c5930b3e2c0a54bca970b46165454d4a979a52166454b4e19826a5b54b944a9f953e166469f4129825225c41a14d77a4a64f6c9184d2baa0a166cafc4d25abaa3a8a5b9cb731b69075e4c581d698c30dd46304b91adc60f4a123d671034907de12381f68f7f1efc5d0859d17213486668859b19593186a2c8c6083af228c01081d68437086c3d84cff87a632de93f81c302d52bb610e90e683ef0a7c0fb4adb8b32393a45dc59315b5221e57688bb110d2dee8c085a329492b865708e568ae315c42b38cb695d72f0c2b58bae837b06f4577859f1d4d06f62cd85a3162103f60b680fd02d505f60de819d02c503ee07d817c8ecf02743b34ac1857a18da398cb7b15d516b639885ad27390e5e56083971cdd317e6fe837314b52baea538aea95db22ec5764987930e0dbca04498799fe0de462f486d838e0f4a085c10b037e21b419f43a3930e16846928db3074635da68dcd1b1a4216846954063826e087410680629a3716742cd8d1a9a1b3434a024137867a0d0c09b898a80c7262c031833e99ef0de467b4ae59c322bcc2d08ae49c33168c2d28e5a9bfb51b42d194a09bdb2a442d18cf496f7168ca514b6196c22dea6f3c3b30c6d35362d29306975b296c5d68d4d06de29fa6a6c5a506de325a5d6c5a30b420dbc53e4a5b94b6346c2d28a9694b7168c2d08a9491ef2eb42d18a5a8a4b23dc2928ea2830b35340c28ba099b3165c2ce8ee4829b05340554aa387f22a8a60bcd5306de33623a8c13b2dca1d44294850f12cd304e6098597182d3726a7e85e69b8732842d28a8a9b13087cb4348eda64204bc476461d8ce2012430e4a4f949e42d4831845520dd15662bd850b019227ac2ac4d7f8b4a166468f4175843e05d26bcc5852cbd35b62d18595160d2b1e56385ea9ad7169ca414d658afe279a570c5a30b422b826a6c5a30b36298a686c59b0fb1341637091c49a0715b42b98e8c99fb2e8c2d18a648f031c743c04cdf93be191a30ac37b1919177637986150bb932ee07381a49857578c6154cb9880e27ba148c2ff00e60a42023c04700960692302c5f522f20f7caae45138c0a530453f41558a260552644c16502c531de2878be58442083c0134bdd8b2a16847344bcf82da4d1c2f54bb187a6179414d85ea8093012434486c700912eb65c885a514b9296e2d08a5a975715fc4134ba581820c525cec37b19c12e56078831497072f0c5acc59b174917b65d585ec9687256458bc9eb2e512b9e27984eb09c12b7e3548664959f1bcc2fb969294971c74b7743b7829e0edc1b045b5876a16d249fc11f2d350d7e1af8dc70ace36e2080c10102d1055638c81548c4b0de4a8745dd8a461bba1a0c59b16fd) (ReplayFast.packedGroup 6 0x2b2662f8de8825304a4a78487986860cf409886ed0dce1bac43c4a85854e0da21fcc3f907fa39f2527c3fb07fa39620ead2bf03a923f642e8689132a294243cc6f703661a2c528412980060eec09a8535067e0834373832710f24cfc03388fd0252273ca884879826a14d410f81f900061c747a785610af621e43d186f72dae0eb41f9877315b9292604b8aa6942310fc93b498b8892110c93943a39bfa0e8c1d38a5a925b16642cf8e62911b0c8c4c5876d111923a61a688570279233e7a385fd183e1aa4b644187830e56ca453cc991d612236375878d131520e61538f6e8fef2b8c2cc8e6a8fd71cc43e8cae1110e251457247958e062bea3c6c47706d11a1630186848ea71afc75746459bea1e5464d85a91dc103e625f8684800703e4001911d06a5000e0018ea901f1000e07c80030b8e3b72001c0f9223a000a2efd14b087e454a001c3d714921eec19e80f9068600fc4c583250dd61b9c3768003012a0a9c31a816102b611a42ad869f10ae1a12298c68b1edd121626c85de81f303e44f2848506760c8c19380f90006058c0a896ca890b5a1c07cc48501f22eac001448587ae121452783d7149203e4001857f1761081e2bb811d07be081a242c0f900060f4c2bf816b02a20d721c2c8e90709120e345897d00dd11ee5d3859b178903e607c94f088f3104c7b44467897213e2230c0c30629106e8e4844b23710786419946b020f041c0f0846508b2117c83341b5a0e206d48f48e9c87b32c6c2cc8ef0870b17f49d1892f004d041e0f0810708b6114c8424107a0d6118494e40038006449c0834003825a000a1aec3530f760f0216bc1c7119d0b2e04c8d7083c33b6c0f0845508ae42220f0d08308ba4aea0eace491c06135c71b4107800604b408341cf8d522232001c0f9000506e651480fa83171a1c354814282171eb48668776817f14c423d40b79c06381405b886280d74f0c62640038666042c03581b906a60cf43dd834305960c9c192803f02b61d945428161039e000c05f82a7167902fe12b83c30d120f5c5d884a5050a0a9c9828d76800701ac08581b9067a000c3d683d7050a2a9a001c06b039e4ef408581b906861bdc19e86eb0dce058454283530f7628943b2815b064a0c9c37682cb04ae0f0c1998a510d121a2c1eb818b008a104c14282a71762171405f8003260a35dc0ea87f708aa4384338846683ab47e494d90d9090649420e7c5c7021506560ca922a8373447403541b3810e11dc0eb40bf89ea07640f189b3085102de7028dfb0b6e37e2035c10b0eca0f5c0858aed00d60d4c165833d13160c9419387bb06120bf415380b7051a227c67f858b11560f4c0d980be816f21744ca80b6836728a40e385e681fb104c4ca836880d71bdc430806b07ad02fe3018255019e35c421784790c8a48943728ac880d7042c03580fd02d60c2410b820d15da0f4c65b81c32a9e0a9c05f88ab0bd603ee27c84bb1366031c24240bf821601ac0b6833b0dee087c0b583d3196e0d740f0820d15da03f445380bf260a41c420d406b8216087c05f82810612083457682570dee162c45583d3020e104c090833b02ba06cc16581d71ee60f0c03584a501f607c481a85e681f701bc9eb84f91846380451484bb08f2387c3f586851d4e43041c381b9142241d4814907f211a40bc31580fa837311148dc91850f1a4342035c06f10721b940dc81f10f5a01ac2178685046a43020dcc4f91452212425d864883670a041848217041a2bb4aa785b506ce2cd4a5d82a70dc61f240eb80cf08f20fc48668684817f2f7420d8bdd02162bb443b82cb03ae0b5c39587270dce0cfc0ae83d307b2008c371931b0e3a0a049eb8309042e083410f825707860ccc0d98413125a590c23e868b244a0da44d285bf017e12840dc83850fa61f443ea880327161e4c2388ea303aa41f42ec9078836707c43d6843b219a0e1434284a10fa61f443ea87992046200c9c587930ea63af4751805d1d7606cc06a8471039e064c81642d789ea078c912410b9dba042a0cad26922ba464416b81948fef4afc7428eb72ae23c2a188d08b04ce48ca085c6f710c20c441a983c3067a0d0c3dd832502621fdc94387e507ae09342a788ab07a6104c35a880902163a9a3fbc31106a61eec4788af2873f1a3433d84770d750c4679387f70f620c8c1888de7073d3dce0658f659eca2b4a1cfc7eb073d3dbe227867e9e4f1a243bc4b3d9ee21ac4227860325f91fde45583d721822cf42fb86890fee02da59ec107009622ac37b84131ede16bc1178b3d004a10e47934f718cfe1a04043806e9edf041c02585fd0ed65124117802515e61c5caae4f6983e2011276dd2a12536118c8344ec9809a1062754d11d1db53a9e8d8917f21961e348354107820e0f4a0dccec91d4e0e14000802b0fa24e2c754918f212e06e48684a11a0a628448254edb868600fc3b28eda9ebf0b8406a936e9dbb447476e4f5b887207c27a6d2a1211241c422b8c2325753d2e12a828c9e4f07c44824d03acba340a6bbd16324620d3c6bb4f25974e168c53548399072192a772c8b31c253b761a1803f1db7289403a4839800a4bf441c48a786421bdc453800525f924b649683e1042a1062764c27f04ce487c225922e972b099c91a4b3d972a0f5a0e4c1c9167a3b7471c4a4f858a1de2083c33f020e058a0f8ca4f03e1)))) (q (q (ReplayFast.packedGroup 6 0x4961a980030e3a049243cc37506fa392a0e7c687039d0cf672c808b1859049619e8125000a29542d1885d96d60df41ba8cf48eb31d6459748558dfe24f23fbc0050fd718b452d837d04190e163468384828717f40a14759989637c462587588f9311d40674131824204c4013413786ae04da327c64f2bdd1db61b88d5c8233001408c408da112023486f453b8e1608e432b853b25311d865cf859b17691d661788c0e8df30dcc5a846eb86fa1f7a284cbbf0b3e2992201c50908051aee5a985a116a11ad6112833c8d0b19641ba8ad8824b1c84092885c8cbf164c530465994c6193e2c9859d172518b652e85990b462e7a2c1cbc50b3e29aa271cb031619013e2c19328800b001443b804e851f1c24147438f9312126a002c38f000910ae09a8ab2800b001455980051c3255021fcce7d0b3a3c0a1c7d331009d0d7626a8e26851f108c147421d9cfa169458d421b87f20e3a05fc0bf179108363fb85a50b2e2c22002c0050ec2013a002c00513a6013a0e1d2650eb106ce38b824905d504a6006801f08325c82002c917009e3cbc271804f0252000c12487170dee17f4084832106c60e84a5d81c30ac2012438e96011e6206cc4b88005260a2c54681864f0df61a6c6b894fd29064c3a0d9c32106ba0d8a094c6f7009e0c84271862d08561eec106821d03f2000c998821b0c06285c094868b036648944d2821f0976029424d41298cb2296c42683f1087604a44434659aa16159c73085971d8918b6316804f2662000ca78887903f2215452d83a3074a1faa317c71d2609138e0278f2f09c518b61a9804e89c7013c99884e28aa308dc2a1c5ef0c5d138e027804906421bdc37c84e308561ec410d81210a861c5c124949713be00141d0864f0d364d241d145438006013c37c84e30f621eec10681f90856086c02483210dee517c1498603142e2db439188530f6e296c1f892c1087514d626389a489c7013c190800309c609249e644e3800653c442a8a5b08760e8c1d293f710f2221a23cc69d2b5d0e8e55b85a3074510ee6b68aee87e30fc42d18599185110be6aa86591aa50fc6537859514e10fae345933c87cf0fcc0f743a38b2a2c2a1ccc39904ca0efa1cfce5f0b423a4a19dc4b714610c9e26385ce864b03c418b42d58b322c6a10bd0cd18461b22104c85711d20094104418787f2061c32f8aa282735a7c93f4125882204e2053c4670bc9018e51485ce80bf2504271404f80be0c8c4f2804e80bf013c4f2804f00be1bac3e4806300265a1c19d8217064e069444681a1015203049a1405f809e570402f804f123a04b40d281a12082058c47e80e680bf013c37b805f08560c8c3dd87b100c60874092892e80bf017c053804e853b3adc2ca8ef8814f04b42bf891880bf013cae0804f05aa017c91280a6851f17bc3168f370c1d029e012805f0c06029c33e86850d1a0a9a0b7c16f131649bc22a927a82df49f4508928a814f0f84053804e80bf013c02f829d02de237403183df051d05be027816f05ab2374031416f809e017c14e802507d605bc48e8bc882df017c0b784c526364c9c21d416f809e04b4009891d00be06841ef96d902de087c633416f8862162c820816e853b021c1f38062851f1a2cb9081dd00c6075e301876d0f19017e0eb804f00be1de4147849527fd0a3e02789e5025a1bb4375910107e2018a0ebc04f010e018c23b805f80be236c0eb804f15da279409686ed0dd6578420983f12202268a10fc0c30d61017e02789e50dd624740eb83251792013cb43812d123a36244f281d700be3d04209405f8dd61bb41f8805f0f92018a02fd6d900bd08263018bc883af013c043806307c2029eb6c8e5080bf13d45248478809f22ac053804f0856086c19186f703ae0f9c002821f0e56017c1048c1f0e3509c62b28eb0841315442f241878cbe19ac756405f809e571498f80a703ae087c39583230dee10ac10d800507d2008c576800300be061c38d82d5085e09c403984f9041109c60f08a31051d061e0c38a291659087e57980a6841308240c341d7922e075a104c25d0bd1075e02795c5263e104c05387b10006075c7ec805e83af10ac10d80230646000c10f82090353075ca9181a9253a111c949421f82c208240f8405f80be3d92104ca29030d075e7a488d72536112494841a988a61104955412985e6121a053c04f263e524a027c003043e085c29a804f11b6253c564404f843e085c02789650b12244a027c21f148a087c10b804f06021a4c104404f8006087c10b85351a6e0e8c20981290ba25cc419283bb15da1a3444a81d70a86029c0278de8814f0aa425282911e96479c8bd9277014e056c01d90c5235206a4138404f8d1a082434686eb0dda013c14e83e71555013e35a82ff0d1a1aec1d184130ba20aa41dd839f0d5e35c41f884f9034e2cb4966828d02c2013c93a90c323ca442c8d3803b02ed1aee35d82cc87f3293c1fc8eb0843f245c094821f10f3386457681b322ae21e40eb820d0c062a12559ccd91d3e16645784a5b9cb62aca47ecaed036617f443c820d1509087e57686f714b6087c1a1833d02421bb437386eb064a23f252dc1291c32000c59e8afb1bfa0e8c52d87eb06e607e44898de8967b04a470c80030ac2162457d8de915c20e8c57293f7110d2bee0018afb0f823d545644afb82522bce00185890b0a) (q (ReplayFast.packedGroup 6 0x26ec6b8869b1abe59fc3b98859152e0cdc54a483793b62a2441a87c9023e01bc4dd869b02220ba4345819507e620dc1988477065e0a4c0f1849b01122a5c4b087230e024bec15c8c00952f214c42c8a73152b1d2c9f48912906f1a6c1d08836951320d43e481950c0e075c20c4195951220d434597210f92065454a81a5034202640c1818100de0f444dd84e10d612a560ca88350f921a2cb90811f00de26ec34d8a9506620f3c23b81e3092d2a561d08a9193b620de9a48eaa89c31a2c23a84bb092d065641a819507a62a641e0419587a620d43e4868b2e42047cb7181a313b620d408f806f27564d443a082572dc60e84088868b0c0e3aac4b0934910a61a6c5398f710cfa244c94190bb106e4fdc2708a9105120584065819509b256e2548c2e90c0e032c755896110a62164539874b12264cecadc4a898eca1d06497859b0e8129ce1b786d717e5298e53181a094e31254a9c4a63ae0614aa517c5ab12ad26ee91290a7054a009a4bac4610d610f466b883d08f9304acaf644fb8d5e35c427d8099145d17b62f6837b0ae10f4634587c90cf90e6e345931301ba0e6c1d983d1018625d21e8c3b301ba1a2c11a89b927190e6e43086e107a20e6c18781810d164c4c06e89b9271a26ea272c04d08ee1062123c0a30346091c2728b90948f52c42768691220a0c2ca5983d50b7e02641f6499b804a506a1f3c3e70a4d0cc6198899a8e9b25743a693428f1b1e3459b48ab8e3a2d84002823a906b20d41f58a47106a22ac52aca7f06f618b24edc71d13b5291e00289dd952e0dbc53f49a384c23dea3a0c74106de2cea49ec93d15111b36276868b0d521b324bccbe10b2a2f8a198c2a5066124765fb8bfd2d222fd2272c69922ae1cbc37086dd054618f4272907b046921f654e859f10f9197e531859f0cbd243648685930b322c42486cee70b3e2c1a47bc8f70b26166453948f7986e167c538487d8b262a6a41ac8f7106a001443e890d06e63a62486d5c719e523de38e883510fa001448e487d800620d641a887d06de2a541b78d7e906b21f441a950f10fa180462987010eca328448680a703f2211464b83ab190521f643e837910fa0dcc2d28a7690fb169443e4883899a25e243ec87d06de2eb41bd8a4711062114548487d94ee0dd443e8a7916f6211452346f9848a5802053c6f9014e24b243ccdfd06fa23da37cc3530df1081e1038c3e8f3b367c63689dd063d1be60538879014e1e744d186f916d1268e053879d0e3a24762d28a548f3b029c3ce80a70e3a00146a68cee920b24141b78cf6920b31cc1b98c5691b7558421f91ae8f3b0dbc1bc8e4a8d0b17bc40f882527fa3e1a300c91d06f60dbc5a840a78c02029c3ce8684917758241bd8c648d0b029c30086848f3b0d4c32c442fa6c20dbc024842e8f1b1a1c3ce8c8e8c03095c05383c3148e22ea053c0a70f1a180451197250972236c2e780c51089236e2c28d7d0239180605389a306f623da09fca4907ad029e3e187650f1a04fc30087310f1a1d9409f86011346171caa7804907a60e8446d856107ae0c2405348db91b62b94570890504061bec4b083ab0ee6214c1fd8d730fba1b5c9cf8ad68c03288cb928585097218040b58b39829e173a4d1c78d06a62dea233c5ef2aa104fe1a987190afe268c41383d7007e0a14233832d027d1fbe34e87ee965f15fc4d1882702aa01c409f4ab186163082518c60102711aee35d8a3094db54cca7346bb86f60dbc35d4a319676168448ec91d1671236e55885a114d91e3600188da8c0303bc27c453b8bde14ea0fbc60103ed055601181548c071804518432f8c061e32064c50d019108ae2fa822a83ef0cbc0fb414d8bea05320bac1751c11237e88288de93e71bc44f94b159a5e39ca3f7c6ff0fdd098e3468ab504c6269a163c2c7161b068c0d280ff2dc52c2e37a85ae82e743fc0b94a878b3e2a1a031c4b900c52c26a6d8c2104922c0e14680ed062d2beea9783792a792bce38e96f716e12bc6a72837929fd2bbe9f88cac95db50942d08d2d29fd2b266d583792b4d2af60a08854956f02748ef410f8652060c08f814b25b2043a555c12b1c392a0e73885ea92072dd41bd8c7a8c4b1894a8948c7a5960de446b489d918e0df444e48c792060dec463492d95060de453e48bb925a22ea551d46918f9272e37f86fd1396372a542c71d2b2929be6fe837916f505a60a9857f02d129961bd8bda8acf50942b3953a824f1ba4093852a94c35a249a0824e94bb0a140b544098812149a053c0a70bd5293e09791f12ad1262e4c5856b0aea388a4c5c98b1c711d363a68a3288cf5c9451180f108cd29260a989a30afe4f7c0b54971ae0e05b23dfc9710f7d291647b837b16f528c61958abc8cb3543c1bd865894575c94a0e8a229433142c2bd871902a6573250bc161197528460a9857f0155274e1448a2b02c5268e2bf8b78931715b4767410587620a94082836092e30decad349658ac2209c982494fa02a526487f93f306c10bee50c82fd05f64c8a4a0c59b18a91d063a08c54927b167c668491798c2245a497d3332b2e2d0248ec37518a5245e5ae836f168d03d62f280f5079d244eb1d8cae91fb32bc2cd8cd291d3169c99748dd92c2358a46dcad906de29f246bd6190aea560244ad3eb01a52236b2b83791cdd0496b438124910f092ca5d970d1849) (ReplayFast.packedGroup 6 0x509439183fd0f51023600d81b7031e272c15480490c0e095c4ec888d016e1a640518ff50f92047c21a885310b2208c416874b053207e41dc82ff06be02340b792470ede10644ca8e4f07ca139c4d2408d8f92095c882818f254202343b78285132a0edc1c740b7803606dc30389d9111a012405b843510a6208c32685130b422bba0dbc9cb003601240db953b2d7a15b4391885310460be41e285ef08460d4420685a3284910362c280c914690f16481837906fa2d1217cc0a703f214d20dbc9cb00360aa4024860704ae24b423e869905f2020404381292e42126c2c283f309920e4c1e281b72c0e07cc3f943c58ada437c391889523490e4e8a8897685f324b417c832686bf18241fe8b4d15de236cb1b42ff836e581c3f9869d0a86090c9f4429985fe0a641fe855e85332d34b1b92c30cc20a6217fc1b725861fca079c3f30ee5026e277809b05fe03ca17cc2f900a3086402842f98036035e2c280c91686260c1058d8480371c7400d80d726425bbc12b801b01ae4c84154804905f211f40518a8525c23ffc7ae816f112a3cfa17cc01b01ae4c8472842b7ac021034146429387fa3f9a0a4d6070fe61bec4b1896081af006c2e482b681271dc461f84c30af649c4b448097104d006e02486071396024c00e8085001a006c06b96fd02920a4c56487231c9e255c42c839309920ba43a586c28127024c525871d01262dc4a9d856b0092272c3918851101e4b5417c8af281af024c06b4351a912241a17cd41f12864f242d8869b074206c49128af913d61d5c013814b2dfd0b66196802681af1bac32f409380922c2c29c835f0b720c04051847d031e0a4c12b82a90e3a0d44b80858b24d6437c94680d7078a0b6417c9397012516e6585829300921c7430385718b16104c05b92a086bf14e4585804906be2b2229ccb0b056d14d6391885310463e1c355851280a301c402845139b5e327a272c6cd09c3168458a4367a69a0d9a255c5fd0362489433b89eb0ead123639d8af2830b06141bd8512890700740068230805b09242bf81532d125be496f802d077910ce61f87710866172a1dbc3b7029e5c041b042898092092438b8823000a12340fc828900e6120a246c613016f02dc1fe83fb282e0d8a05bc0b706f23a546c940b799061684642405f8092001438e860713b2223421a88590e960edc0a78a2906c20e8416b8a99038e5c042f48161091a0a24174805f15b61b0c26a8e9115e2505a02fc05f016d1236446843510a24b54429882303f20b04307877f29dd0d8e1fe83fb1b4d074e12481d3025e28dc0af94bb0c864c8a0e9c12f029e2a641b04091825e0242037c7670c0e00140a483010d2602bc196886100de1b84255836706c6053c57381d289071a3455a8d7102850f4634c81430d5e0f4221ad65327050f464c480cf1dd2026c07941f78b0a03241248717065a1bd43f489f107a210d419481f712161bba21ac3bd029e10d2235d32b0bc910d612494bb02d61036038898287a309249e78c2506562c5a099c7df06f239da028c0a102661034028439b800a24b21c9c39306f223f21c9cde30b3636fa1afc9cb05261c8c429885910461d2c1af8d2107263e1c326859b03f20fcc5898cd286bf214c411885106f20d7c2cd8de11b8e17bc7c38503066a1b621afc8590e96214c4118dbd06be36fa1c9ccaf195a0d7e7c38e530c990a666de82991b690c9e53f837914b50ade48a83790a250a4e1af83790ae109762f38acd229a1a2c39788370f92076437086dd1376026412e89b8848f35c421b41d98d16126c24f84e503490656345849b0cfa0da404c839282ff14d433e40ff81461a2c43f83b91fea068c15093b301fe0c6424d8a75093d05be0b08ff481f7000c07cc0f90cd6194c33680fb0f1a0dbc3b28b4e81f703e43358607019503e641a80f901f644141eb82fd108a091c35d40fb81f220d407d812f264255a49918091208202740b185c700e903ee07d95a702fe03ee07c88350e8a1d0405181a305fa28bc2dc40f982de20d447680f90eca1aea07cc835032a05bc4f38a170afe0f4c1eb910511da1aec57f85d512ba047c09581bf1eb216ac07d806f0bce16fc07c4195906a05bc476816f2b4e05fe1b78d1a82df20d40ca95251296065441a812f2ad21f244e7910103420264345816f106e0cc40c0806f13760e541e8844e82df1a2c0ca883526421e8c09781a12082059c2b0872310a2203c42c874b10a61edc411956902c6485c0448607019644044e787c90dea1c7419380cd153205fc0ec8435079e12cc03782e925e60a140b7848d0a46269433e8a510d3611ac9f495e482df04bc76093212a6205bc2ef86e5222e0d2caae8293056e247460043278d1602640d086f50c0e298cb8183f3091a294c33e8a511ae21c6a0cac835032a0f4c4f383a10ac20c9c52394b10a7222ea193c195106a279c1e991050f9215fc1cd8837076601bc4dd832711bd0e6e0ca883513ce15fc2b083d705d20f4c1648a99038e04442f384c9073623744298a7312250e6eae19456827b1a2c23a84e10279065641a8607032a120c1cd83d30592075c7648a9893b7574cadc4483906a1d045448483106f060c08f81a089072a2424183cf074220d488287c900de26ec34d8a90890720d48828a890f9206541f9860705d20c2441b81a1030606044ed80cb0906))) (q (ReplayFast.packedGroup 6 0x154c6da42cd9b72378c6058d9b04060eaa160c049279216c41d0961310a90ade37d8dd08283050430642b196060a2a152c42323dd073e60f87ad039d0a26303897284e70de41be8b472ae62c8a0f2c12f0b0a1d2440c84050a5a1ba40398919034a0e24152836881b30fac020c0d903ca4cc402041e581b206c20a0c6d5028106c6a7f8af106f253da0a0c37904060cdc2908c0681b3006c30380d90b0a0504002878b026a5854296414181b2006c30380ef014e03bc2c288830a4e14b4376850d13d607940f38c25166a205cb8640ef825e32ec40c40d99e5e2bea036c59d12863a1a00dc76b003501861be862c80831c743fb401b8036012430380410b8e0f5caa783d3076a018438b806d01b20f5c34c82d1036101b600d80410b8e0f4c1da83d72a9e181c4cd8483058a0b0c422804d14662912030c01b0082171c1e983b507ae553c024860700c201b406cc0a713b20b1c050c4131466485c3978fe71f623cfc139880880db018400d80410e760f4c1da83d70d320b444d389890bce1a7c25f849b057e1a02030c01b00820f4c1da83a107ae553c2e3873b0c0e07e44cd8483058a0b0c422804d14661f42026c9892736127a020c01b01de01041eb88d3009a0b1c1e9404d8036013407783d307ae441438b83b5036101060208141003603bc02680490e3a181c02585ed0b161efc02fc69900bd012e88286f50e8a55a40978091013a0f5c15f860312b2002c0c4838d082e3a6c5aa8359154d0106077804d0282006c38e8607053201840368041009625c2036c483051208c2030c6070036050402680ef0532120c4cd85ed01420c0c15e82c3202a01b43e4823100c2092c2da84fa80db181c14c818f0e76012438e806d09ea1e9c2c580d885331bd4ab4812f2646027416182c12dc2200480a970316c90a2612589aa81df05040778184836312f44d3416f819205ba077c6f525c203ba0b7c71702dd03be0a08658809b050400d804d01de0ac453083b10f7e05ce0518b0c81df01340a0801b0e76012438e93050b160a6415880ef02e62db4391830303621efc42c8851157217bc43f8ff5105a4b54407815b051243fc2a742b1809a05040c242998e3a01342c5930502820aa4024860713364e6c0c2818f01424bcc1618f4d2ce505ce07782e90282012400d8b6d009a17b439188590e961b0c26487bf10fe028c7fa87c9162612bc0d190ff023e26542da829f268503be0a0804d07721efa050c3d7003501362e486f500360134ab4910707ad0136077814100361cec02480a70d320b445b6817305d20134050872310b2214441692d5101e06c42f7828906f6324465e8ce72d223322144cbd7175e2e2c5e18423279216c431883a10a8e08de11b961283632e745e840a191ae0dec575404d96da1a64026872310a62164411874b27d21b0c34d84c9051207bc1f9849f036248944f580a100150a2649e837b056101365b6856111ae262c026869d090e17bc9f48335107e212c411850107cd05ce0778141014e1a641699217059a05cc32f40ef8dea1f9c30381411336006c40080ef0e8a0f5499180470762105cb81953081df05045b681f90092196434c82890e46214c411861307e603bc024865916da1c8c42988230d32181c0fc8f87053103be90b87a701de127a14cc29903ca09e4158ca670b3e2f0214cc87321fe09e432f42898282235c1bd865e8433054c38c81552b9a144401341d387622c320a0c5c7003502d60a99601166a11a48768d91085a0c1a02fcfff0e5d01366548c6880370124303801b00be22740a08153016a15fcb5e8149284a15cc1fe8fff2542059c764804d004a10c450d414997f226ac1258a008283017c00d871d0292050420084e52849050602f871d113a052400d941f2a761bfc0248b710ad616c4391923710c6214434d83a1101e2be40a09425095612320a0c0490dfe1c8c428880f0e2e140c4fb8855083e0504449414980be54ec37f889d0036012405a96bd0ada1c8c429880b029206dca1283fd0a0614842d1877303f20cdc07f939914f106de38b8585019205be3f4955d049610120a4d6bd0ada1bfc38e8607162a1684355942503f2276405340b580be1c745b896b500be1c745b896f70e8a04ca02fc01b0366017a046c073019e053c68294ba80bf006c38b8249065a017c31a96892df2023406283bc811b27c415b405f80361c5c124832d0c0e023405a910513b2017c3e489df2e0a1eb442f81dc80bf02d4303808d13b2104c02f821900e22ada02fc01b011a02d4882860713b2223438b8249065a01244ef8cdf2e0a131402f84351dd20a2442940b5811a006c193839b0492161406481f72e32031452f83bd0561023600d871704920cb4024871d0266023434c80a312fa02d42c589f325c102d638b87632a621ce43c4961a811b1c7409988c700360124303857100df1c5c124832d0ec65bf40979531099a01bc0e9828c80df1bd44f88d1d0169006e00d806f02a615fc72a801b00de054c2bf9339011a441405bc5572d1e170c067408d80de1724193406f80920234349806f2a760f14b5e821708463fbc430406f8036023434980490c0e0c040cf86cb0d3602dc56691c5111a01bc2098f9b1fce3f5411b83cb06c6052205bc01b011a0c040cf8a6f080202364e5801b0092181c0db808d2a760f14b5e89d90ada) (q (ReplayFast.packedGroup 6 0x284a00dc3eb0035010678785931df9007e1228c252e1a2cd200dc00d2b065522006c041017a02040068085003a006c0248607003e08bc062835301064414053914d062a0aaa062c60700360104006801d003e08bc1a980c5030a441402040c5803e010404095690c0e006c020800d003a08bc1a981ba810722dc1bd88e6803f007c00d80410c0e003400e80050466441405391570c0e003400e800504664414053914d018e021c0428a230106054c08e85c9091e09248ba897f2ca9020e0628a2a803f020c020801b000a181c006801d0466031c05e80870102007c88280a70832126444884fc8107010400d80d9018a0204ab48a190106043c0cc89f8821f15ac88a8a088107020ca4c80812ad20f0c0028e77021e176a06cc60700360104006801d000a08cc06c82b70c0e003400e8233220a455c05342b7856e00b42e442b78102161400288eb010a4414053914d1cae42b41c9856d135225ba06cc041000a036415b859b11090ade02096fd026503664c0891a813f0be41834047998e56b466440418082000c023809f0c0e03640e1ca5514465c94030858509722ce4182409f8082036404f856101eb17942f584b901ea054c41388d902c9027e02080d90c0e006c02382b700920b444b0885310b20fc453f88230e96465c1f981c3059e10ec18f82e90d16027a18fc04907aa20041d08989060f4d2c431409f8d864e0404f42d18c0e010402380d9056e0e8a167c2cf061613b4a58869129fa0f542df94b2856f288cb9280610b0a12e407ac0f50b9e16d40a78a5c81b3011c06c81bb8cbe0dec73b40d981b2011ca7840d98c0e0184020804701b2095c1e181990ce606ec2b68d808333167c2c9856b15e90366303801b00c2011c02080d91cee01244b088530786043c1d8949927e618fc15b88f6821f01244b088530fba208c12b88f70fc6080c15b86d71f0e1404376810f03762c3c0cc88a1279d043e024896110a24b542cf859315ea043c58240d98bb6011e020801b0092011c06c884507ae279c1e98a490ac20e841da82f90bce169c43182d085f303c406784eb06290b461688cb319822d2c64a83fd0dfe3afc3b942d186f62cc45c78ba917660ff417c40d9808e03642b082d105ce0dec4ed42e78ec2164c2ca8ba085a304bc2b7956881b3011c00d804905a203644b088531856276c411837b232e1b5c3b0851f297d0366168804701b20dec85b8bc685a3011c020801b031b55a40398f6308020ec480a813d98b60f3a039c12f034255a43e489cf242e058c0c683b10661011e020801b0092011c03983d713ce0f4c57f954f05d215841d083b514661d3404489890bce169c43180e1013e30f42ca8c2e813f080c04f40e1a9aa32ca04fc2bb0ed21ee4369930280e7011c02080730ac218bc38c81530126209c0b3807102ca1ff4b6d4073813e0104023801b0092258442980e111a6054c4ed8e511856208c38e80490dae465c08883f312e2322403983b5027a033a070c09f009201043b28047031e006c615871d0b160384adc896110a6208c10186d7232e183c088851f0daa059c74b8abd1d1503864b0885b103a214496a88590e961bec2cd958d0b26576c74485410b6627544eb84d910c6121417386c301c2163a087c2490581027e7558047803601040108561008d0086527840500420412023c765108a0b4409781a12ad201244b0885310a2208c96a8047013e0c1c08280210296143c087800b191229c41f983a1054e1dfc306409faad24c840098071013e2aac6098f6309ea53a47ad4047908a0b44024896110a61edcab4812f2642011c18381050296143c64482b707422f7c4314307aad23d8c05483b11601011e0448071013e011c4e9953d05d24f2a168c12f264239b43e481050042002c1f98a0d13160b442c98cd71d9e38e410182f98dfe1dca168ccb5199a38bc1018772820b04bc4e787c9034212cc12285b52686041480a42b790461b5ca8b91968083010400d8607056e1cfc0028842856f0adc020860700c25094168859528410b4615b80410c0e0184a12837906fa165459f42cd94ca2c9215bc041056e02de0a9857f005a4ce405b42b78082181c030828985a2092eac7950081b357a466b409386561be2030c0610b921564195824b2c01018699082070126029a020c04101b24cc452d80d900824cc4002806081b33cbc020c0d9008254ec2b380490036509437f872310a6208c15b82890c260ff4b5e42b78036012437f837d0e46214c41194252d7a0ff42ca86cf0abd05061bc8aef169a2f8423c96368083036400d8049111a01044e5872310a6208c40582b70f3a050417c8c7a82830b341fe8140856f22341bc890f06f2272c3918851101e214c41182b707fa16543268cc6856f2bbc6528b4d2d22329a020c2b701b201041248307276a006c024888d086a214c405882302820d441fe88e3063d0d46024888d086a214496a8717169a36d434581430d36558c6db41418282184a183c24915be0124446843510b21d2c1bc801b0e2e012434581430d3625e4ad7891285ff1a6c169c68b02850ade06c801b00920adc16942f98fda31c2169c88d13961c8c429882305a21e749fd8823059a0ff48cb96ea85a30de44ed42cd95de574460342b78e2e092417582490092223421a885125aa006c4ed837916e60adc75582cd0582) (ReplayFast.packedGroup 6 0x34b9e88b4803721dc004800d113100260ea801b001a00240cf81430eca02d20a1c0050afe279c59740b5801a006c0ea8009033e553c2e3973d001a095c1a283c307061f543c987d3100600140a18607094a0f0c2e885a30b2a168405880b5179626242f39035237211bc8e184bf1eb20f5a05ac607043602d20a1c607094a3ae47598eb71c261a740a141b38b8e2bfc3a6419f849216d4b9e94df07ae3d644c485e7098e12fc21441439d6632c4616828f1d25045e410882325aa20fc0c2408d8d260ca436884eb09e60d9431e40838d320ca4151863d04ca0cbc1b2898908ea2854552400980120754b9e801b001a020c30394df09da097455940838106075400d80b7001a5cf404685950c0e1294a6b8ef5053a38b476182cf1bb5023630384a51b823ae47598eb71c260b3c74940838012020c38b82490eba0754016973d003600341e894de810706cc006800500360754b9e8717005a092400494970742020c196875d0c0e168ca6f8989011a045c3e485fd03b20b2c4dd41179a762b4a046c3a129be1654a6b8ab3053a30ec7618ddb0e0a1f2418f85fd0d3626ea041c6071b823ae475b8e13196230b41958e928013002404181d500360034180973d0c0e0234a6f40b58b420e7c7408ca31aea140c78e819e811b07a45594083810600240ea973d000a003404680b51b46324c6b78e4d1c8a392418e87030bde59b443388231096145c0f740b58012020c046800d03aa5cf400d83fd0b2a0a74a6b8ef51bb6361c0f5966c811b0754b9e8607094a006c0068dc11d723acc75b8e131af60e94381869d059e59b44a2930f1d2621a40fc84c90afe20941488b2d0aa202d2041c0090492020c34983010d962aa4356808c81071c5c124832d03aa00b4004801b001a020c08b81dd2e7a168c2d08ad30286380a0eed73d0cce16842d18e85163e050e34c80a30f9208bc56a4117801a006c0ea80090106045c016973d04921c5c2d185a115a6050c7014117801a006c0ea800901065cf4124802d0e2e001408b85a11946168c0a18a8c822f003400d81d50012020c12481d5005a1c5cb9e801b001a168c08b839f15fa050e1e880a3076d045e2d0859503aa00b438b868d0492050c34d83fd2e7a006c00685030aca045c43394d70e0a1cd41d083611bb6053c1d283d11ae9045e411880b0c260cdc2904083ae7a092401687170c0e370475c8eb71af65ac404183f304365cf401682490e2e0f440a794bb03ba2aca041ce930e0a0014658831d1c26199c4f482a90d1a050c34d930f0e6a135426d84cf10ce21ac72c88230fba1d2c1e8860d07161afc0d385f305da267a004c1d52e7a006c002800d2c66003400d81d50012233c08b973d068a02dc04182ab1b4635bc7268e211c8a254c18e83a50a0617bc29b85a10b4e52c470142ab8caa075e2ca8ef48107020c6b78e4d1c42391460c8953063a140c1018a12810700140418d831dc21e0c76c831d2c96080c2f78a130a321f3a041c3fd0a063c740418c491806067e2f7831d13fd045eb9e8eb91d66384c6168d7b0caa1c0c101831d142602dca7a4113849219940cf86ad13c6053c1b081c72961020e2ca808280130754b9e801b000a00340048c7f192633946588be919d231ac1d286670226338c34e8703063d044e002973d1926199c63f8717005a092465f8705063e168434d82d31945002600681d52e7a181c00d800504ae0d1408984a5022e075c05b85d129ae00246c68d6f1ad20b3c6c14009ac960aec0048dcf186a0aac76c42bb9b46391460c82ab874a1a7418f40098a060c741fe856513fe16842f885f30bde002462441d78c0e12941558f1f1e3658bc6c785ef0e060c743e7851913fd045e6e08eb91d663adc6168d7b074a3a3a089c00d03aa5cf400d8717005a09241988351022638846e78c3505e6080c92082ff073d044e006801b03aa00b41a8973d0e2e0924198967b001a0754b9e802d04921c5c08981d71165044e18e800d00360754b9e850329ae1c142e8800504ae0d141fe86670aca27fc2d085950be217cc61d80098e0a140c1019197104220a441592d50fb620343f887bd254e148408b811300120e941798737079a0aec2de87a080130e0c4c6800886a35cf414e43318c0e370475c8eb71d26384c61696b106571c14333820305e60c7c34d81430d16086c72c826f89aa09ba18fd1732b5d031e18580050e2e1cec1248ab115520cb4063428f84060a3a183c0a3045e4aba0ccc877033107760ee84770b1a3fd2168cc1b04063252167c467105a2094435884103090ade2d887f4843f27c410f42abacc23ada14fc6510cce38ca145c50311d108be3d687890939087e145828d00e2277c66f955d0c96078c1ef86c083af17f40eb955c830b1a740c241eba75207ba0f2c6510cce383a0eac8770036066600684b0830b3a34869410f843e0c5a06bc7a50f320e0a00dc01b0b0a03d400d858501ae597c006801b01ae5cf4566820c81af006c087818500a2035a0c2c00d0036043cb9e860713b20832087c01b021e06142c28405048a0ac40f381eb0a6106162c28405012606da087c00d00365cf410681e501dd036614f9014818f01c411989df004a5c62062c1d51e16134c724401f8416091451d801e8037003400d95652a81021678485931de9020e6c38ccb1d863bd418e82030e12))))) (q (q (q (ReplayFast.packedGroup 6 0x2564b72800b0a52260c2ee42978bea0d5cb8c42918d2a102cad095530442002c1ab89ea824f0a440208575009216742cd84d90d6610d442c874b0d7a1a6cab382970a2656b409395731b650a5e0998141049504ce34a840b2b42554c11089592a6204ca148c0410b2600240ec428fabf636ea0ecd4132a6d010643b80090b3e166c020826503b239d4990951084cb2c6c9908eb0808321dc02041d98d2a12c4a9f840b2aa604bcad082210015010611e804103b21c5c2fa82490c0a5c14b8c89ef07d239d4a989510847b0024aa2412798220de45f5404784ca136443b81570b26049c9f18575199a1acc02341278b3a166c0ab8877024e08f4148828f1d6a07d4741428f8aea0a3c99a42918aea01245b68723051f012426c88590e961b0c17486bd0d3608f4ada8e6d0d2a102c1ea828f0d4508f62ba80490b3e164c26c89612b5a21643a586bd0d860b6c11e863b03ea2b4211ec6fb0aea258442892d50b66216c40e86b70b5a30e45078863090a0bd42c741278b263bf42c9815703b23bd426c865b0d3a1af441f87cb0b3a164c258953f1cd61ebc20581270d2a044430f89f503f208f46c341d98b261364b25864503b23bd20abc7170bea559c1249705098a0a447ac81570c0a309a148c2490bea1c5c37981092e0a30845f283df184d0a3ead0829684db03243c38c7722410996004826504da09240ab84332ba909b613280090b925752132c8770012099438b8249065a575427181051cc9099626c82651da23b5c76a85752b59099635984a50b26136478e8ef30b624c4434e8eec84bb32ac1bb8dba83d307a41734237999e57c46ef4207801234920ecc69d288906662ce8b96818b0024292400d932a126a004c009266221dc006842b0189052603a854e81ff098493640c5a65a002643b800d116a0022026ca4323c1002643b800d009a00240628607040e05244ec8cb1046e06646498cb107fa2d243378ce52c0a138430380a303b220fc411861303f203fa0ecc6c30992076211bc04d001a21dc6498207018a05240c78009169219bc2e8834507860e043ea879301623e6c2d74149801a21dc0268a8d046e052443b800d00120314026825d151a35e4100414990ee003400480c5009a33a45468b4919ca07ac67185a51946052411b425d951a211411b4207801a21dc004804d16920314303822d17d207fc103826518fe0bbc12e8acd2c650996062818f001a21dc0048b4917d207fc303822d0ba20d141e183d713ce0e045e585850faa03443c980b11f162182103c00d10ee00240268b4917d207fc303822d018a2a341038c7f05de1694651825d1af208da12ec31301bd081e0068877009a2a3400480c50c0e081c0be82378b4632c2103c877009a0034062800916922fa40ff8607045a063467282f10b4a037c6518a491312372418a417d9af2081c0be419989c205be3498acd014613b43e489111a4d0136062804d001221dc0b7800d03322b3411b4199801a002443b804d02de181c062819913b208deb46859529c105be006800910ee01346d6859929c105262c2814902dd08062d28b148333591c303822d06261d6406f410d8b465a3206fc7e523c10136062887700120034303954f01be1cec42283d707a60ed402687e5021a06641618a32821b08045d385951775013606280df07a60ed443b800d00120f5c422873b0c0e1f94086819913364f5c162804d1bd106667d892e101b104361008f2481bf0314aa783c30ba221dc004800d0c0e08b4b23819907ae0f4c5e5810d05f2179c068830f0b7e14543a640d1831e1f9423083152332036406f80d1013202c423e9043215e1e44015925883330314004813f0012003443b80c502fa2aca0c6cba5100105f62c28a23060a053c51540d98436104c8f540c590ee002400680c501b209745a440d9801221dc06c954f10ee03140048607031a0024062819904ca195c337817d027a003443b826d046e3c22136c59b1c2505f643b800902f90996006800910ee05f409e847a83330314006800910ee06642c1866f1e8506665e2866f1c6d063639d87e482fb181c3f240c5818a21dc0be800916e200349f1417d818a21dc00480d996e2003406c40c5818a21dc004800d04ca12c409ec73b0319031609e80c502fa003443b8cd50a923354097859d1fea328a025c299009505f643b800d018a545206cc59329c1031643b80c500122dc4006817d001221dc0628b71027a0994097859d1fea2c52062c13d04ca0664ab493230e8a0274062895901b209b2062c12f10ee002400686070a56133406284f52dc2443c19b91fa84db4b74b81417dad76166cb3e413d8332003443b8009027a2d245f481ff19ca33541788607045a33a4a8a9321025e55a465f81a10b62485c8ff91e102fa11842e6413d90ee00343038009045a591c09e83130eb2478209ec00904da40541d8828f027a55a2147c3b1129e1c5c58c426d801209940978f612ad1099600688772a8109763378c92846f1c5c7a3928305d505ce0b98e5082bb08dc0ae931c846f0c841b341eb8cd21c0c34e868510821afc13689a283d3092c1bb89da83bb045c7c341d58b3636520cfc59f14d106561d0823682af0ed40ab836082871a2c1eb8bcb26263d644c48475032a179a05acb0b2a9e0fac1e98aff076a1d3200dc83f10ce0612004c01b0012) (ReplayFast.packedGroup 6 0x2fc03980b510ee0a7443b806b01eb075c759406b90ee01ac3eb8e9280d721dca6f88771ace01ac43b869501ea049c78e84230cb6535c179869d063e0f1c8dd810f2341049ea848dc080d721dc60c8c2d0aca108c6268c3b00d60e4440993dc81eb10f46119643092d02fe010804f00e6161413680ef041901ce05a8021016e01cc0698009017e3ac2063c5a11cf902fe00494ea80e700847058009017e21dc58d8073001221dc58d80211af2031a05fc009017e229c069d73d004102fe0048021009e2c6c05f81b7018d02fe0108009009e02d42c28f15188e37ac1798e3f16363b5478984a5084602fc063c5a51cf902fe12b83450192101421c824524ba487c158828727ae079c83a90d1248a501c06940b5804221dc05880b50286537a058c02110ee211455940738b463ac2030c5a11d0101062c280f48043008443b80411e8a010401080611172018402080210b26166c2ce88bd008200840dd80731bf501b630a8b8680c3010443b8021171a38dc2cd80b11c250086010806100da01040048e3119160de405f8d9a8043031c030806d008221dc71a8c8b06f2366c0ab8021012617240b2402182ae38cc71a8e39024e1584982826d00422b0a093c69d0092072491b40c780c201040048e3080c301843cd80c700c201b4020859b02664d5a063c12700c2010406381c10b36172470a41c1824e0184063806d0082166c0e085c91c2107062cd85c90382383a093c06100da010409341c18df6012434e85d30595049e093859b1c2a16741488e04824f055c2c981c11c2e01242b585b1246e1a74715410597ce3032030c06d0082002464683791b3a1d94004804100da32341bc8d9d1c82012471e859b1c1a018470d856b0b6248dc2ce869d1bfe041471d406d808221dc0368e36818f055c15d406d808221dc6fb404180120104141806d018e049c3cd835a824f2f0c1bd8cd2818f031c141800900da4d74020879b143d031e14c80bf05060b3c036800905320a0c7828049018e3b1c77f856d12c221444078126853301b4141804100123c040ab82ab11a60a62155cf0d02ae3c1c0248ecb0ada280c428880f2d223b9a0decaa306f24d9a09ec2cd06fa5aa2036c283037a04f4036879b001201842cd827397460dec65541bd827a0a0c2ba8049008206f44b088590e960aac1398aa285570a0c020813d00da063450c82da837b2f5c1bd8ce6827b04f43cd81bc85130d5c01341bd850601b414480410126166c0de93212c6d06f6020806d155a15640de429981261a242fb8838851304f403682d3027a055c03680410b925632103c5f71edd04f60368283027a166c15541d99baa0de4662413d8eca01b4141804100120184565406d80da1e6c103800903b20a0c09e80b981720df41bd8c78827b01b409e850906f62a1a0ecc06d0f36076205fc68f2a360c2ca62841d053253143479717108e546c14480470bee02fa0ecc28300120b042c981d885831d94036c283008201b416082db8b362e0c1bd8cae85830104141806d009215d476f872310b21d2c1398aa30b3a0b04650837b17310b06039890c843308642fd955680db0a0c024857500823b7c391885125aa0b6c38b8249058217d4ab381570c0a1a6c31189ef00d90b0612480490aea3b7c391885125aa002478b8ed30582141c77742db80820a0c16d80490aea3b7c3918851101e167417582912b190bae73f8e5d1d0e5a4473442db809215d476f872310a2203c0048f171e223b4cb488eee85a71c64379868f298a257c16983ef0a2217e452842d3959e2f92141c00910ee0104141879b2a890a662fb84a6851319e433d96b884330d5c4f58ea4808f102c4c3404190ee010412b804706f608645b881bb13b601cca9e42198082011c1bd837d04ae164c0dd89db2a7a01cca1040478082095c43b804716e212c4058c25710ee55040399548808f21dc25880410b26095c43b953f2a92332c03994e0808321dc02080b1008e2dc2058c041001202c414c821926ba0aec2e48288843301040588299059e055c43b82d3012605960a98eab29e239443e48639059615844b28219076a0592165c04912c242ac16542d381620a6416781570b910b3e00480611a490a66004804101620a649ae81330ebe2b22099c13315f50b2e024869d27ee4a9435f42998f8602c402080091d8e0a6469294e9001204147b18adc820b092438b832d00120414271429980123c1437f856d27f221444078eff024f5a4477140b1808221dc0048f030162049c15d82ca824f002478181270e2e17d45849719041e08841ab8e7505325442093cf0f1bca31040048f031e12196c34e95af107a4b5409340b1808221dc0048f030162055c165c5c9096102c6020887700123c0c0ab8f091d9a108c43b80091e06055c78483c3068a3c3c34e83830faa1e4c0588561260a09b401095108163055c1e182cb0b16137c0c780b1236e43348e642cbaa82552409787c90d2a102cad0800a85772c2412482211355049e7668f0f0e0a191425693dd0d36559c78440418d6621dc00480410b26166c2ce8bbb009215d40939425162a02e40fa953b0dfe1c8c42c874b04e62dba093c041008f0b9c32780730cbd010626c80470b3601042ba81270556012415d8b4d12c256b442c8aef0e965cb4ab342bb83ea4c8431242ab801201841474299825e)) (q (ReplayFast.packedGroup 6 0x9c113875080d701aca78409b804e093c19640938d2e089c2088620811b1a5c2fd82130c3d01be374871f12b101ae00f956503765502034c35b1e0501461ad93271e0501263208f18808309cc758402d84ba2e8a00fc021003e00b4180869300821d943ba857f0f0a0234235402d803e00840208051005a0084020801f009201462bf8153015644ba024c0410092063c00f857d001253ac13240498082008400f806f00d600b60248069003e01042be8009158a15fc0168093075228040288a2718661a742b993f711aa48da035c01f00820084035806fa03e1a5c2bf8093021101ae00f80410afa00241ec40698b8e0082020c7c30012007c020932100d20e5a020c04100d3007c049855900d21c74010800900de026c035935c8137028c17e88d3161a0f52037c01f01261564062406980425994034406b8b360142034c00900d20fe400f8009265215e41cb4069803e4c9c0048f03291a024c2ac401f8f86008400f806b009221dc004806f016e01a4619856d0d260c044b0885125aa0764ab1869b0d9501be00f873b004101ae00f879b00d6007c43b8021001201bc73e85a10b4a3ac45668b1a80df21dc004816f07b101ae035879b003d01ae43b823c803f1f0c00f404d8e06255200fc021009a171cb9e806b003e002402880c70b4234d2035c04d0042007cb9e85c713b2002406c80090439013600f8009009a0e5a028c28f1d61013600f8009009a3c042ce8e7a809b007c010805109ea559400485c7186601ac1ae806f00990146004801f15b9013605b8c33094a043421192ab206a4af42d480ee803f007c010804d1fea047c34c80a3045e1f24004973d0b8e30cc05b89d90106026c12b80510e2e09244ef864a803f008402685c72e7a007c00480b5013e29ea05ac009114d020e460827080a300240348c6f021a02dc6198021010600241a28051051e140c05a405199ba37ac7588d8b0a0602fa00fc021009a171c0fb8021009a1614202820b048a014400485c72e7a02dc6198c6f051a01a400f972902b60d841d083d9075215b49fb404d804201340708699014608bc43b81050b16044c38b82490c960cb42ff821e8227002405b806b186615a434c84a5060e108c086c3a91e2504163a2802081df076477840e181460bf41ea8ff503460ec408f96e2817f108c34e865b0e0a59b41d2886710d21f7440888250d4a51f42a288050c4d02de5498ed480d74d74781404d8012138a020c00915b90086004804d008200843e180b8804300840358041016d01ae020804d004201ac07080bf01de2b3457640ef8082013405f892c81c30134020806b027a06f4a9d86ff00921c740108f450ada4fe442c874b017e34bc26a85a10d864b3ca1282f101de169452b40bf8082013403580090172008405f8105284a1654069d42106f2537205fc041009a01ac00480b904322952035c7c300d6010402680210012222c0698d3501c22b3405f40e18012013402080d99a6a169453d40d3809a0104004806b0042044c1d484ed152615b4024843510a2203c0698acd0bce0a2c14740d380120104035804d004229ec6bc809e80d701ac02680d30082008406c81050361034e020804d004201ac06c8105052e034c2ca888d009210d442892d510b21d2c086837901c233240c28cc6821b37746ec85051bae371405a8d98820b034407740d980d60104026802101b2029c110820f14de037e2c28b4312b2102206cc06b0082013401080b1064d034e4468049086a21643a5963702822d346de8d951b6a1fbc36a80b481631614136406b816201aa05fc5a1051d02c6026804101620024147859503b102d637f856d27f221444078859105a012421193f70d3a15140ca86328163382c010406b801201340208a93111615b453d806b0b4a34d2035c009009a010453d806b013f168c147406b809a0124004804115261bfc562872310b21d2c08280210b0a06dc20280c9075210e412292af246218ac21195af1b3901063e1804100420134024800900d6190405889e707ae0f4c5e585610742027a058c22d014e35e452a406b8082013402480210012063403589e707ae0f4c2b083a1013e1902035c041009a070c01040418f86002401080412a9e01ac3988bcb036501ae010814300420024020884c809b02d4058806b00425cf402680ef2de9013603580212e7a02c402680b5017e0346097840b2d8d02feb4685952de502d603580b100420134b9e8e79040239e410c810c81630134035802101620f5c5e5954f05f2179c05a879b08c2173a05ac5c1146603a4067407381da0962026c06b004201cc09f804d0e2e00840358073045a00240698cdd2a9e073c0048bcd188e07f41e185d11e2a063417880df05f2288c75880d1193101ce004973d1a650136010806b009a08b4004807301a633746238bcd032e07f40be80d880e701ac026822d00121a440698cdd188e3b545e68f13032e38fc0fe8217054901360048877045a33746238bcd0fca3c4c78c8f1503fa0bc434e804d12ea4802035c0b500e601ac15d80be821328440aa8108817f0084039887700d6024c2bf8a0102aa02fca6f41099402054c2bf86f30e4a05a4038802714360f7c30c40bf812615fc4138071051101ae039879b017e01cc43b80b50de601ac38b8249161217d4110820f0212009c1ab94de80d7) (q (ReplayFast.packedGroup 6 0x4c6c025c8ad0a0600242cd8d0f053e38cc18d85ef0135008604b802100a6012c04f8fd91b36167c557859b2b063652029c04b013e00241b58fd91a1e014c2ce8d111276341c2cd82191a11014e004804b06d6027c7ec8d0f1a3224e449a860700a602746898da90fc21c0c2f781dd022e006c048859b066a07ec10281ef1096167415b84250805027e004809f06f24d8a04fc00919e20dbc6d1404d8d3a1c1c96a881b009a434a04dc69d0e0e20c426588690692434a026c3490a85012e636804b191a00246288371166e0dcc6498c95074e3f64645804d0b0e166c642404d992a1f043f08c8f01221a742f78651128a16c42ae804d03f2090a025cc6d001231441b98c9300963f64645404b921217442cd8ceb04323212010c009004234640048021000a0ab468b8b4f0136343c04b804b1a2207ac050409d80120272029c009013d012e00480210136343c0028b4f012e0ab468b805300961974050404b8012008404d8d0f19e2025c0028b4f05ee0ab468b8bef00960286689809f8f8202762c389368097002434e87030095026e0048021000a0ab47ec8d1680970c7c00d83a100962662010c009000a0ab404d8371171a00847ec8b848043001404d8371171e026c1b88005013a2e2438588cd012e0e9c34e91a310de1fc40108053164e0bccb9384ff039a135c52c813716f9008604d8371000a02745c48097234621ac3a58869104a219c3ee88230d3a0e9c38588c900122e1c010877b0bde19340fc87950a861afc35091af07b600ec3dd968709a203941a381db16c629640b896ec813b001400482ad01360dc45c6870f263a00142c383408137002400282ad012e2d9c6d1809b1b3a36940f58d9f0e1e427c6cd809f2639026e04b809b00a6301204dc09b1b36002400282ad1b46027404fc58703a902760048005055a368c5b38da50e0e1f046cf869d0cba36940028b6705e20024ade883f107a1edc96a8735074218dc3ff409b801200141568da30b124c7437389e5155e168c6ca8135179d025e004809b1a2a324404b80031b41026e04d8e490012330a04dd56d0e5638442c488ca812f025c1b58c90812f00140018b8b1b4200241b88d148127089409240918126024464340938012342c1b78e210e5655b42c488ff1c0d024600480051702000c6cb83711a150236b248318810731441018bee80e70024628406f80122cca036c00928c901ae134827f208d01a61a680ad0d91017e08380ad03690146004892280971edc31b404180823512024c20303fe318c0028b5e8083164c6a785950b3234c457b8aa0805b128c23f86a6804f030418c4021970e2e2c5a78b6717122e3c1d38944803f12ec3584009803e1c8400f9105001222a200fc0270e2e007c1908041004200b4840804902624cc409a80050e4e0d5c3f54049864208543dd8886805b007c0208009266204d44264027803e4cc400f802d000a000c0248879009200b40138de88093007c09a8040805b00b4020801f0242259a020d32d003d00b600f802700420014004932d026a33f4016837d157500b600f932d026a02d2013c01f0e260014996815d06a50086001801f804e5cf400f802d0042031c2ca80c480430024013973d003e00b402080210b0a147406285971629010605c8d32805b0084b328009003e0084013973d0092553c422813f00960f4c1eb806d010600b434c82c70e6100b639d87e5001201041e983b5074200b451980a305860282016c02d0b6e017a016c8631931009e0378027005a008434b801f02a608ac035805100e6007c013806b264201440344073a24a089c4d580972cde4c84379897110e21ff421887ab17960e14131835507a901be0138021005a59bc00f806b26421a5c0a9822b0c321c6404d8e5080d35bc40634051a64e009e00f8051004e034c5b840518e264c74013801f0b0e07a2013c051004200b434b86f300d6007c01387170bea01a42c5806f235a18643cb8227082a18141ef809724b605ac1ac829480df1e6c34b80bf0f9201bc03a84b52cc60a84727406f814605ac0a7806f03a60f52037c303048e269a034c02d004e17d403580210de6007c049812f2ad24c8cb7292172d2a26bc33b85230119009e016806b00a200843cd801f2cde009c2c5930500d213d412783d7016e01cc3cd869700d21e5c05597150de6063c154893f02d607843aa8e4307ee59cc16183d480d30d5c236809e804f59bc05586972e2e01bc0138123029602440c44051804201acac183d32a9e05ca016c02d00d6007c0048051264e0024990859b0081017e7788cc506f62eda025c2771da900b600f8009005a007c01080090096017c020859b00d1017e00486f125c20e5a025c05f00d6007c025802080bf007c004805f005b02e411b8d332aca166c016405f80d6063c00f8021055200241e188770092065c036809d0b164c1402091cb00be3d34950921707fe437c1fa89b1035606b476a90731e05017e02f8412813b002400f802100d621dc036873b0e8a55a404e84f5242e00942668f5a80db01b471f409d8012007c03580212ad2027404887450462093c0a48199177d034e2c980c4818f5094b4640c581a65bca05bc6970c3217e405b409b880e103c04d40bf8bea1c5c34b86f302960cb40808097235902de34b86190c421b8c11382d88157089c943409facde) (ReplayFast.packedGroup 6 0x2aa04bc689012d02c645280b0827b002411d40a18012511a037c0a100dd04e600488aa826f0024ac440b981723392099c00902f103f6a2680fc82631a1c1044121801e2f540908b77024f002496241218242003e99385892e7a17ac2f2813925de0c1400781c502b1048600180bf17a901ae035906104ce484a08dc79b0041043608d810d1919046e0048d11000a000c5c383711b3904360048d1100420dac1b68d9d0eca2e1a084c1090236335400480fb021a333a084c8f10211046e07a8112822f17bc34e886710d221ac41188250e9607bc8d7843f0d79044e00487d8821b5994084c10901ea3352084ce770e3a00240818ccf0132002c4764105801224ba081c00901f61f62080c00906da358207cc7a70f7503d6072872a81df4c74072c5870131038e79f80e19fde11147f3404980922ffa045c33d0116497a06cc36d1995035e0048cee81a70dc402040d187660f52065c72700d901260248d56818f1bc437b806c818b35c449340c18012093205cc0b9122502fe0048916817302e46e1871d016e027c66d80b90012245c17d88ec817302e466d809f813e1c7405b40b98172576466940b981a22a2a05bc009137d02d60128013046502ae38e80aa815f462c03840ab906a2d6a016d223282200b204ecf6d0e5d026604e80988147002407d40a1801203e4536409d9ca21a2c00189db28c60274258409f801203e204ec36f001234aa04dc009280a001442e409984960264004836b1a5502664ed800505ce00241b88d2a812f11d4a288776810f0024686406180c200244918087000a2f4a043c061012e37ba042c6970546081a030cef500c2166458e4061810e0214030894b1d65025e004876c80830024020408787d603d2041c00916b502063cf8f6e80e30c8c1cc405d8012501202bc009262900e60048905197e56a469c400780121f12000c039013202840009105012e001c8e3805700ba1144224903680bb46d42319032807302640508001220a025c00391b92392106c223903923960a14979815f02c200e48ce9199223e43bc0e591a8800f0c2404083d280030004003809f07a5001e04c80a10002001c17e805d035201c407395690f86104a038c05d13ce0004395830b000e09ac88292f300e2129434a861b0ea205342e2407181320004050800700ba020c043844700e23ffc3be40879ff60eb2038c099000e020c223807081073fbc1d6407181320c2c0508285000e021c97980710352279c39582fd000a3ffc004872f010612541a781a502b6458a043d21f245e111c9184071a3fa47ec22391ee80bb000402bc3d3007302641858309014201c4003910525e60bf4043826b00ae0a1402e8a1701361d440b0815f04ae02741ca8581094a1a2c3978fef1eda3fdc7bf8fb11f7e3f2c80283dd0c5603dc01c81de813b03349a1409b85fa0264038800704d6015c1858309014201740c183d300124eaa047ca050a79017688292f30e8601740b081a080bb059c0d4811f025e1dbc97e895d07c6279c39587510346129424a80af0ab627cc397405787a6071c04e40018002001e882809680030f4c0e3809901420024000809b106500060048309013202840c782fd04ae0f0c05a81ab000e213c000802b00624f941a7805700ba118c0519281243d01768678feb07924a3a02bc44b08a2015c940922e80af112c12b80aa800f0f0c043809906160c2405083d3001244142df81c71eb212840b180b5035604bc095811f00ae05ac17e8007210e41e479c807f00ba07c43b78f4b25fa4c6c3a7858b0ba20f041e481a3072a40447af905880bb41bc843800904ae4a0482790850c9218a41a782e51ab6090433880d6800f0f0c0438099061202841e98009220a16fc05a81ab00ae063c12b80e326b61e4c3c79391276201740478449000e414c1409042800f0d3c0a3935f0846001c11f408fa0ee41b481f853305ca4a04825405d8786063c0438099061202841e98009220a16fc0e38f5902c602d40d5935b0f1e038c097805703f2017483b906d0a660b94170904b20aa1e7c0f89287086e104a02ec3c3010e026405083d302c602d40d5812f02560bf4224808f016e01740d140b7806a404a047c4491e7e0bf418480a90e5e1254171405d831e0674809935b0f221d6c071808f07ea11f4240805d055e56948119056816b02d48129021089240a205ac0b5229e11448b040b58896118c8a940ab8f66114401791fa81474d6c3c993ad08c632e48f740a187a6441414d409f82360fb204ed1051eb102062df808107d9025e26180968137152c43285d481330c2c0104087810e12fc04bc86d1eb1024600482548107097c04884d901063442048cd6101f23552031c22d1f62012e60e804b17e2591c5f4404b979a2fc462340218012018c048804b1c0626dc010859d1c6e21147724091809600243af80cb004226dc8ad8e13108a040a005c1f52aa6229420587c9025e55a400581a10132083c820930a80c71f0c06540539446018cb92404b8042000cab68fd91292012c7ec956d0de21df4ad1404b8042000cab68fd90e4e1c44048931b0012025c029809b0a06012c68c8e471c820c6c16888f88137002470a8e0d1c1e07946848c15009a080c3994053804255b498d809700a638547068e0f03d6171c5bf40539fb2014c2cd8e3880a73f6439387110122)))) (q (q (ReplayFast.packedGroup 6 0x494114821501be37b204bc0030012570498f8dec81273f64005c0f50032095c0208009008a0df40058d010f36020a00cc00301dd002e12b8009012e03d400c800301d6034c020859d0132167c300800b14ed006607a80970cea095c004806d008204e41be80930df633ec5f684d90aea0bc400c409784ae002404b800300de03fc631956d0209025e12b8097010601140204105820a0422085d33f026a223a04bc0090132025c6a88d49267e07ac3878d4a820b00244a040ff829a034a062c0c50781034e12b80d3026d025e2c9809681a70ccc00dc01b01a61cac077836d06ea03fc2cc8a8c81ff03bc069836d13ce040a077c0ef01a600244f3872b003603fc2cc8aa081ff279c004837b0b3229da077c0d30e5603fa072c5950035034e07280d301de0db407fc01b04ae164c07540ef81a60dec1b6801b001203ba069c01b0012040c2c280ff06ea034a07fc01b01fe040e00d8593021103fe2c2963081df16142ca8d3081d700240828d4e81a7165462a40d181a209a412d80ff23fd0346919827504fe09ec8ea905125e6482200dc09706ea006c001814d01a1025e004801b029a35141bd800318b1006e00480eb19f20df4069801b1a7e025c69e810b213d025e00480eb19f20df4069837718b203bc373833f026a025a077c5d101dd025e2cd8d28803700240758cf906fa034c98d80eb001233e41bb8c59020604441128bf700361e6c6a1401b801203ac67c82ef06ee316404b87030cba1a7418f801b07420e943db863719d90446075800919f20ddc62c837d113e034a075c37101d60db463a82b3022103ae1ba83711bb603ac393411186ea0dc43938dda81d70dc41b68c7506ea376c12b80090dce1c443878dc504a2040c0888dd50d6a366421180eb0d1e085c51040eb9b32198c11c82571bb20c4c075920a82230dd41b88ddb1b321c3c08186570bde1c4437381f902160dc41b68dc518ea1c3441788230c220cfc1fe81351b6d042e04b870f020607ac37380090de2350c67c837718b2279454d85a520b6347a072c58901c903fe188923325e603fa081c0091bae0dc46a040bd817a0c62080c00906f60dbc5ab40ebab7e2cac60440979c5e025c5de80091a8e03ac1b68ccc81d7025c5de80030201025e0818efd025a03ac779932702223f647628efb1dd6136498d8ef708461a2469185f7184e042c95584f52612122404b89a481d7040c77e931b01d63bdc0028ccd063604b40818efd0e564c9c2c38ec511863a820a6d56d027f3f6404c412d82063bf40888efb0cb64c6c77b4111800a333443b8d470eca56da081c005199a0024aac410186e23772075c0091a8d02163588085275503660378b5e81a3002406c8d44815b02e408080be80ff02841fe805c80f30c2c02840778766060406881a10346248486b839c809f002403c8077009e0de41be88fb000a22fa03cc04f06e601de03b8009009e03ec03c87c3141501e62ca859700f21f0c4e440798d161b1c1f589e080ef013c0048077126224041ba8005118901de027800906de24c2027c04f00fe01dc081404f822202b4002804f00f20534084407980f20444075836b10ee2532088cfd900f102b6056807f0b322342056c00900fe16641b8894680ff01dc027888900fe013c03b80ad1111040e2cc897a81d7013c2cf8593113502b61b5810280ff21ec002887500120dc444040798222013e027813f00ee013c4c880791252001406988e080f301dc027836b1321013e027807880fb122c3fd407990764adc03c407b80121e7a03cc9c70b2e281a027c8f100ee518c03d804f0b12069424985ea809f1624027946302ea01e403e80eb01ce01fc3e081b50bd65b4400980ac81d701ec0d2407f8bd62a0c075407d8826185c44f407b825a013a03cc99d0b42265a027c1530afa518c378804f00f601fc49283ad00f201f44e489bd11de265c4e683fd0cce0ae203fc5a10b2e275a03dc68928c5013ea3186f1029e1a24027898513f601ec2cb8a0a80f701ec03f807900fa249451c87470f6a282c40a84211481013e378807b00fe01e403e9141075a1ed440a804f1382270c21089d0809f165c4bd836b009e251a0a7c3ad11de165c4794077829e3f6403b415391ca518a03bc077022322bc2cc8a1c80ef01dc58589ed0b2a287203bc8f507a6053c03b807900fa1f0c51e815311c20014004892912b64504101831b0f721ed43e687db06724a9c088896b112e0f5c57f857f0002175411a85e709ce285a0a9c3d70f8628f447a81ff00f201f417482b50f72207c0a98687136a4cf439489ec82a701f403c88f503fe0ba415a87b5102a1ee440f8257029e01dc03d807f149a2e9433482f90c1e179c36a85a70b2228720a7c14f01ea164c50e414f81ea28b209fc00912b5040e004888081e700243c040458132002407d81390df61c7441a86072642040c00285d72afe5b6409f81f901e60112081c0090e3a03ec081871d0b2604ca0a6c59f10f5028602b80a119b9052e61a80fb186105264c485e2828f35ac0f9414393ce02620a0c2fd188904ee030800901f60142093cbfb01f62ffa090c66707f609ba05fc1211786067c05f8121178604bc5ac40bf817e2f54aa68142817f02fc0a0812717aa050c09d95eb067d050e0908098824f049c0018b76828329a42cc8bb8827f002496340ab8012) (q (ReplayFast.packedGroup 6 0x12402786f10dee00240198061003a460c17486dd0db61cb436f804d00be04f405b869d200a1ac434f844f098a020408787c7287e4e9a02fc6f5013201562bf8896809b002c00486f30de21bdc05680d917b2013434e9386809f1bc400e86f309490126378801d0de6129401986f10de6007478a80611e321a7437a90050d3e4f4c04c40338de61bc437b8033001204ec60b4033803a1bcc37b8033085e1b7400e872d1ede012433d900500f63efc31588571fdd012637986f5003a00cc37e86dd0e5a14bc17486db0dbe05fc4d28ff70cfa128434d801f098a1f1c7f7855507ba158402787230ff22164401874b08e616543a940338dba00743968f6f0a5e1b6c36f86530092401400f86b10d3e13142608ffb09421f1c7f785551fee0f7402787f9100611c42408f5d057e00ca027cfef084e057c5404049803a1bc437b8009013e03ec34e813c8067028c1d7401d8dba037436d86f7003a00cc02a804f009101564f1804f931e01543e34033803a00cc07686db0dbe017c4f1804f131e50fa033c9b30cf9017e019815f003a00cc07686db0dee1b7c8bb81450aaa263c024c9690195007601980ed002a00749f78dd3019a0f4c11a81c702621f1a00ec30b003a1bcc37886f70142310c022401d803a00cc02f82870616005437986f10dee01840508151004219547d88fbf1efe0d3c024405f8db61b84b67405590921314714404f8a9a21248bb4033802a1bcc37886f700660c2c025c22d032e3ec4020c06f009500fe36e80dc8067007400a86f30de21bd437b805d00da0284028828d016a00849cd8655052500ae22b8fe6804f118c7f0401d804e00742bf8009004243e436e86f50e5a09543cf80250ede01a40f881e30cfd009e403828501da413200ec01d0012094a00ec091061a1bd400e80252b3a278c8bb84e90042569402f4021829a008408d810d004e1a1c00480fb0ef203ca013c0211c5a1a1c013952509ed009e99e8ee48037165402e400180020f5a00cc04f28e9005e2fe818a801f5c942c28a23097228c2005c00f0016095c0049134801f03fc0818fd904ae0062005c00b002e0d3c12d826906ea03fc12b800f0a9e44a40ad91990686057c395921721e642bc0cd81a51519003e0058017069e0d2411c837101fe095c007801b00da31ec9938fd90f82320463981090b0e41cc638401b801e002c00b834f04c209a412b800900360104712827902b644f200dc00f0016005c1a4826104d2006c12b806b24aa495a00bc01707a6009a00bc027002e019413c89a104fe006c005837101fe095c8ce80330e4e01c4033922f01e20c541548055058642cc015803e80ab013c00b827f0036019413c802700664c6c004825713421c9c07f807100ce48bc00f8b9501e2074490282e1062a0aa42e887110dce467406d805505925ba41c39239046a48cc25081af2771019e388919d00ce1184162946280e33f64001810880cf17442ec851b246500ce0138003002e09fc0328279004e46744d0800b06ea0dc407f800919d224ac01982a906060b0c03990b30056031401fc1a7037e0fd40c991708067005c032827f1f7e268412b8ae90459009e00b806504f2006c12b8009004e0efc00b8065134209e412b801b06260af4005837506e203fc004806b006631fc03880668067005c032800b04fe023c12b8279003650640138313017a26841b880ff264e3f640558c730b9a042464085b12465005e005837101fe095c00b8033007e01b49938fd9190231cc08485b10b8a48ca01fc033002e414c0058257001200fc0428033002e414c00583750012056c82087b1264e0eec0339212810b00cc00b905300160dd40049171010a056c8ce87b121ee0eec0c8921300ce2a3c0af856326390216019801720a6002c12b8009007f023c1dd964901f100ce001801720a6002c1b880ff04ae485c859803f0e56057c0b09131233a43dc0d580f701aa066c0199364807f005c8298a25002e095c82992172166002c07f837500ea00fc8ce81a521ee066c546407380160dd4030801b01fe02e400481eb0d3a33740429234802f006c005837501fe023400b8097002e000c005837500360dc4b3b8df0802f006c005837101fe01cc057807304ea002c00480930f760eec00b815b0685024e039801b00160dc412b93271fb200843d3867504fa37346f98de30b620342046c00b134209e4046806b0696406c049807306fe006c005837101fe095c1898027015602be63e867518d902ae004821104464c9c59488a281270234035825704f2268400d800b06ea0dc407f800901260c4c63f8ac100cd024e001801b00160dd407f8096811b006c005837501fe02340498097acd202e2049c2790012095c07f800b06e20dd44d0808d0006010463f408d84f2006c12b8009011a01ce00d80ff2636008400186630cea338200dc01b000601cc00d8257012604d45e7800b06ea0dc46f289930b3a36c44a881192a39024e039800b06ea0dc40728dc080e7006c085813e80830eecb2480ae8037002c07f879b06ea0dc400d8c7918fe31b4378931b264e31ec63984230a7647145ed4019803601b2007c0030035002e007804106fa002c004801919e1003e03982570216003c04c4073801603fc039400b829a002c12b80ef00d9002e0058257012601041be80971ed6000c00489330156) (ReplayFast.packedGroup 6 0x18ac0378060804f00ac01280210dea00bc87c8285004e3cfc01e80090ede3d2a017c01d0dba1cb408a802b0032008437986f1005e129416f801500c219ac622402f8056006437986f10dee3fbc8028fbf0c56014409d8140805b002404a402b803a1b743968115299d009e39686dd003a0452012c027003a1cb4015822f0f5a009415f8032804b009c00e872d0f5a00ac11789c5092e4b4c04480250de61bdc05a802e80571bcc37a8413003a009c3d6806500421bc402d80310b161744015833b005a118c0348fe08057007401387ad0e5a307c10b4025804e007436e86db005603c49698c23096e009401b84f90d8a03043234037804e007401586f10f5a1bd4010922900b600c42c58c4f0e5a08bc62d80338dba1a0a015c01d004e1eb4396802b009608ba015c02b003a009c3d680650032008437986f10dea104c083858b0ba200b43f280150b7500b67fb8ffb005a3f9a015c01d004e1eb437986f10dea11f4209802b002a1f947fb8ffb08fe3f9a015c6f50de21bcc23e84130dee08b40158089008200da013c00b00ca006401086f30dea009c209847d00662a0424888951eb900ce37986f5082611f400c802108c611447f58491112a3d4a013c065007a038200cc021003a1bcc36e86db0dea1bdc1548019016a08b4979939b0502557421c805880330aa400e8027006600fc00c803b25a648a4009802f1e423cac7998021003a1bcc37886f50dee3cfc30584591e76162c2f096d11e7a1874733402f803a00ec9698013245203c412b80210de21bd4017805b0062162c2f0806708ba3d7480180631f35019e37a801d0de2008402d80310b1617840788f511f1e3f94031c0a52da206bc0c7832507861eca02dc46508b63f9a018cfe308ba3ffa017c031005e3e9201dc019004200ec984805981c600f601e92071e6900f622184511e6500ee7ae8f5308a23c8200cc6f30dba1b6c3788285009a192c00c803b1eba129437886f706161b1416f8050807700f403e40198db61b7432586f30de21cb400c84a50d8a19f200cc021003a1bc437a872d1f623d747df8fef1fee4c2402c81db07ba3f9c220803b0031013614280f12306007436e86db0e5a4b4c3d684b71846009432386c509520f4c8ba8235054d00fe019802705520074396803f00c6016c14280e7009a3ef47fd86f30dba1b6c37886f71fd6192c31480790949016e0318027007e0aa4010805b1e723fac2288ffa80c7009c019803f0552008402489ad00b703a400e872d0f5a271424b80a900261ae4010801d0de21bd42f3858b020d012600e872d277a039c024804d8f5a012e4e2849680930a1401086f30dba1b6c37886f70c9601247f784a50616014432a80a08093008400e86f10dea1cb437b8449088e3ffc2c581610bce027400080bb0087108c028403f8042007437986f50e5a3d5c01f8f51082608bc24d8f5307c2112c20c80431e4100fe01084551eb900ce01380330057008401f8ffb1eba485c5408f3f138a00aa019c2a90de61bc437b804b01e20c54362801d0dba533c3d690c6804f0aa437986f10dee0224013803301e2018c18a86c5299e012a019c2a9004e00fc37986f700de00ca01fc6f30de21f940598196804f012404482a90042007437986f50e5a013402d803f001a08bc209806700d2009c799406988ba115479c40678de61bd400e872d01120aa4024804d00b600fc006822f08261eb401086f100ce116422a821b1ff2029c0b081a480cf0aa437886f50dee3f847ef845f09023f8c50b8161014e2b8c0458f66801b008437986f50e5a3fac22a84631fba003479a403f8042007437986dd0db61bc437a8063007e3f7422e84591e6a3fb4142858b0c961294693818680b70134044805b1fde018e8c1801d0e5a08bc3d688491846307c514405b809a0224010801d0de61bc437a872d1ff63fbc11784131fce115c10d84531e7e029c50b8ffe809b008420f804d00ca11442228a81007e3f9a026c05b0112008400e86f10dea1cb4026805f1f6200d479f803f050a3f9c7df844107b6076c00ccfff0b1605842f0815f013a400c7cd8f7f035e03dc29f801880bf008437986f50e5a3fec79f843f001a3f9a026c08900421bcc37a872d088611240268fe11e720036209944d0ede010c006404d80421134221841f01121bcc36e86db0dee00fc7998fa51fc60a140b0864b1f6e3d9c0d28f8f0c52066c39e403f81e2460c37986dd0dea1cb4209876f09120a9c33e803f095208d41e940498112008400e86f30dba1bd43968049082608bc026805f08a21dbc031804301f9018e79682af1e55013e02e8595026501260448021003a1cb4024804f045e0134221805e809f007436e872d009e01343d6868280bf3ec41578fca809f0084220844505521bcc37886f50436029c02782af1f5a285c795404f9f92285c796404d9f4e0abc7e240499f4a0abc7e1403f819a030c36e872d05ba019a00ec01d00be002400e86e1247227f4972401d803a1b740638049061a51bc01f80cf0dea310c04c404980920c94a1586f10dea1bdc04340498de21bdc37a805d016e1bcc05080c70e5a012401083fd0cce166c7f381130826310c2e081291dd1012637b86f1016e1bc437b86f500ba1bcc050872d00420ff4333859b1fce044c2098c430afe04a40a440338de61bc437b8062803b))) (q (ReplayFast.packedGroup 5 0x5b4c4ec8ac68007000438e8057000a020a000c0fb0002008c1b78a9e8003008c000894b00220dbc07d85931a910006001806f004603ec6ac80fb0eca0084001871d000219c400340018052258442c874b01f61d94001871d01320f5c00082e90bce1324361800680571d944f383d31aca2bfc0008a170bce25742ea85ab0256047c0dc40298ac2050a012c5950021008e0068003004603ec62e87010042336c01293f910b21d2c33883ad193a135427840278b320042012c91f0aea15cc08488451955008e3b2800300dd007e00688608027045c9ee40118022004cac1813f00230044004801f004603ec3e18d3e8047008c002836f001203ec3e18cc48047002c0808003167d007e0058009002204cc002960a803b17942f580772839004600a94df2a920044009894b02650066006905a802700240094017801a4b82009c14d0026083400ac00d0759004e00989dd002e00540098e76802f005c009801918b22b641bd80b116ad006600b801306de1d7c53e4017906a004c9ba401586de21f2008c0050021004e00980050022042c002800b0c59004e0018009000a002cb05401180162eea006c00d0de21bd437b804e801b0f5c379872d0dee00740109183004a0044009801f00320034262955b09ba0054799806910921b14514822f051a0b0c05a4015803e003400a804d05fa0044362801300421bcc37886f7016e199c0504015a5e6003400e8011098a137486687ad083e0064009802500421bcc37886f50e5a1bdc24b8015241a3eac305821b002e187200ac01d0022003407692f3098a137400c80132306008437886f508be11547f18fb71f4a162c0b0815f0bce3d9c7bc85bf03963f5a006c019003e004c00880250de61b7436d86f10c96129400a86c500463cd47f592f300920032011c6f30de2004c252801f0616008a00cc01f0026004401280192306008400e86f30dea1bdc014828505023cd401e8f2b0892104ca268f3908fa124416e81e31e42069c2e88f29006a05dc3d0818f03da3c8a00fc01300221bcc37881970d521f92009c013004a00b479f401380220064010801d0de61bc437b8013003e43347f7800900460bf40a5842302763112011c021003a1bc437b80430071007e0098021003a1bcc36e86db0de21bd437b864b2aba3efc01183df1fce005c00f82fd00fd007e00480251e7e03b400c801d0de61bc418b8127069e0f4c0bd8f7e802f007436d80168027009400e86dd0db6007caae8f3f0026512a00fc011004a00748668fef1e7e485c979805f0d8a007a008c025003a1bcc37886f70056009c0cb8f3f200a03b403a80110026201c21c8fbf1fde) (q (ReplayFast.packedGroup 4 0xd48aa857717f2142c08e8715007603240088599006600340918006801b00e401d8013003a1c54285868b0bfa2c2c006401d807200d408e92eb1445004e009803a8033002c0174017800a005a009c039008e00e4010803d006a007400f8577023a0fcc00885990052006432a8035028e004a00fc01d007a009c0088599003e00442cc80210caa16dc0098018804f009c0144019803200b200bc00b004900060008016803b000400e403d8002018201dc001041900e60008ab2806f0004aa4403580025502019c001116100c60008ca2805f0004535402d80022c7a015c001157d00a60008b20804b00045cd402380022a3200fc00115f9006e55080018012000200bc00b0036007c4a580170b8e59d200fc01b0666007c4ec805c803f0ccc00d80170045006e199801b0b0a007c027801d0012002c01083d7004a005417496471736048405f4025802a00aa00dc333003606940b6801501cd006e00889e7025e006a011c5a101ad00760118deb003a55141ec8009004a0f4c16482d700050076aa2801d004637ac51f8054803b004416a9545004637ac0088595003a1614758402580161d945e640238786020c00280a0801b00345284007801a25b2001c00d0e5d00060068ae90006000438e80250135000e0018835025e000c02288350b0a) (ReplayFast.packedGroup 2 0x100060262000d56d0001000e7ec8001800a1f0c00a803700061a2c00885970002005c01840058012005400285a5001a001c01a80390016009406b8765001d003600a80050b4a005a002c005002a001c01c80530069001600c80050046002400d836b0eca00aa003c0130072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37110 : (runProg 6 (evenMask 217) (s37110,get4 s37110 0) p37110).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h46 h64 h76 h80 h87 h94 h100 h109 h116 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37110 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3658,Z6698,(R u1 Z5 1)⟩,⟨Z879,(R Z4618 u127 127),(R Z7566 u116 116),Z879⟩,⟨Z1729,(R Z5221 u127 127),Z1729,Z1729⟩,⟨(R u121 Z2548 121),(R Z5658 u100 100),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4063,Z6873,(R u71 (R u65 Z221 65) 71)⟩,⟨Z997,Z4943,Z7783,Z997⟩,⟨Z1928,(R Z5351 u127 127),Z1928,Z1928⟩,⟨(R (R u117 Z2769 117) u125 125),Z5745,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z4263,Z7152,(R u65 Z421 65)⟩,⟨Z1221,(R Z5029 u109 109),Z1221,Z1221⟩,⟨Z2083,Z5440,Z2083,Z2083⟩,⟨(R u57 Z3022 57),Z5840,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z628,Z4444,Z7377,Z628⟩,⟨(R u28 (R Z1417 u12 12) 28),(R Z5129 u100 100),(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨(R u76 Z2278 76),Z5556,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3428,(R Z6234 u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3775,Z6757,(R u65 Z31 65)⟩,⟨Z906,(R (R Z4646 u109 109) u127 127),Z7618,Z906⟩,⟨Z1771,Z5262,Z1771,Z1771⟩,⟨(R Z2612 u116 116),(R Z5678 u100 100),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z292,Z4094,(R Z6932 u80 80),Z292⟩,⟨(R u117 Z1056 117),Z4964,(R Z7813 u116 116),(R u117 Z1056 117)⟩,⟨Z1977,Z5370,Z1977,Z1977⟩,⟨Z2832,(R (R Z5767 u109 109) u127 127),Z2832,Z2832⟩⟩,⟨⟨(R u76 Z469 76),Z4294,Z7202,(R u76 Z469 76)⟩,⟨(R u121 Z1265 121),(R Z5056 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2160 u58 58),Z5457,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u28 Z3091 28),Z5954,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R Z4484 u100 100) u109 109),(R Z7437 u80 80),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1553,Z5150,Z1553,Z1553⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5595 u100 100),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3500,Z6358,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3828,Z6800,(R u65 Z64 65)⟩,⟨Z942,(R Z4691 u127 127),Z7667,Z942⟩,⟨Z1820,Z5296,Z1820,Z1820⟩,⟨Z2658,(R (R Z5697 u100 100) u127 127),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z320 71),Z4132,Z7003,(R u71 Z320 71)⟩,⟨Z1108,(R Z4990 u127 127),Z1108,Z1108⟩,⟨(R u71 Z2019 71),(R Z5389 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z5793 u109 109),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z493,Z4334,Z7259,Z493⟩,⟨(R Z1339 u94 94),Z5081,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2210,(R Z5483 u109 109),Z2210,Z2210⟩,⟨Z3320,Z6026,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z746 71),Z4519,(R Z7476 u80 80),(R u71 Z746 71)⟩,⟨(R (R Z1605 u87 87) u127 127),Z5173,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2432,Z5615,Z2432,Z2432⟩,⟨Z3546,Z6446,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3875,(R Z6854 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z975 28),(R Z4913 u109 109),Z7719,(R u28 Z975 28)⟩,⟨Z1836,Z5324,Z1836,Z1836⟩,⟨Z2675,(R Z5724 u127 127),Z2675,Z2675⟩⟩,⟨⟨(R u7 Z342 7),Z4183,Z7047,(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),Z5009,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2054,Z5409,Z2054,Z2054⟩,⟨(R u121 Z2953 121),(R Z5816 u127 127),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4368 u127 127),(R Z7285 u116 116),(R u76 Z587 76)⟩,⟨(R Z1388 u92 92),(R Z5101 u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2242,Z5506,Z2242,Z2242⟩,⟨Z3378,Z6106,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z828 1),Z4567,(R Z7520 u116 116),(R u1 Z828 1)⟩,⟨(R u65 Z1692 65),Z5198,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2485,Z5633,Z2485,Z2485⟩,⟨Z3594,Z6610,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,Z6715,(R u1 Z18 1)⟩,⟨Z888,(R Z4624 u109 109),Z7585,Z888⟩,⟨Z1746,(R Z5239 u109 109),Z1746,Z1746⟩,⟨Z2570,(R (R Z5664 u100 100) u109 109),Z2570,Z2570⟩⟩,⟨⟨Z247,Z4071,(R Z6879 u116 116),Z247⟩,⟨(R Z1017 u92 92),Z4947,Z7788,(R Z1017 u92 92)⟩,⟨Z1951,(R (R Z5355 u100 100) u109 109),Z1951,Z1951⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z5753 u109 109),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4268 u100 100),(R Z7161 u116 116),(R u65 Z428 65)⟩,⟨Z1225,(R Z5034 u109 109),Z1225,Z1225⟩,⟨(R u57 Z2099 57),(R Z5444 u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3032 57),Z5845,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z649 u109 109),Z4450,Z7384,(R Z649 u109 109)⟩,⟨Z1461,(R Z5133 u100 100),Z1461,Z1461⟩,⟨(R u76 Z2287 76),Z5574,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3445,(R Z6286 u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z35,Z3782,(R Z6762 u116 116),Z35⟩,⟨Z910,Z4662,Z7622,Z910⟩,⟨Z1788,(R Z5269 u109 109),Z1788,Z1788⟩,⟨Z2623,(R (R Z5682 u100 100) u109 109),Z2623,Z2623⟩⟩,⟨⟨Z296,Z4100,(R Z6941 u80 80),Z296⟩,⟨Z1076,(R Z4971 u109 109),Z7823,Z1076⟩,⟨(R u7 Z1987 7),Z5375,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2852 117),Z5772,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z476,Z4307,(R Z7213 u116 116),Z476⟩,⟨(R u121 Z1274 121),Z5062,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2185 u110 110),(R Z5465 u109 109),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z5970 u80 80),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4492 u100 100),(R (R Z7459 u80 80) u116 116),(R u7 Z707 7)⟩,⟨Z1566,(R Z5156 u127 127),Z1566,Z1566⟩,⟨Z2402,(R Z5600 u109 109),Z2402,Z2402⟩,⟨Z3506,Z6378,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3833,Z6810,(R u65 Z68 65)⟩,⟨Z952,Z4704,Z7674,Z952⟩,⟨Z1824,Z5305,Z1824,Z1824⟩,⟨(R Z2662 u116 116),(R Z5705 u100 100),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4141 u100 100),Z7011,(R u71 Z327 71)⟩,⟨Z1121,(R (R Z4994 u100 100) u109 109),Z1121,Z1121⟩,⟨Z2030,(R Z5394 u109 109),Z2030,Z2030⟩,⟨(R (R Z2925 u116 116) u128 128),Z5797,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4340 u109 109),Z7267,(R u76 Z520 76)⟩,⟨(R u28 Z1346 28),Z5086,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2220,Z5488,Z2220,Z2220⟩,⟨Z3326,(R Z6042 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z762,Z4531,(R (R Z7481 u80 80) u116 116),Z762⟩,⟨Z1614,Z5178,Z1614,Z1614⟩,⟨(R (R Z2450 u109 109) u127 127),Z5619,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3563,Z6478,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3883,Z6859,(R Z163 u12 12)⟩,⟨(R u28 Z979 28),Z4918,Z7723,(R u28 Z979 28)⟩,⟨Z1843,Z5333,Z1843,Z1843⟩,⟨Z2679,(R Z5729 u109 109),Z2679,Z2679⟩⟩,⟨⟨(R u71 Z363 71),Z4196,(R Z7068 u80 80),(R u71 Z363 71)⟩,⟨Z1182,Z5014,Z1182,Z1182⟩,⟨Z2059,(R Z5417 u127 127),Z2059,Z2059⟩,⟨(R u121 Z2961 121),(R Z5821 u109 109),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4414,(R Z7301 u80 80),(R (R u76 Z596 76) u92 92)⟩,⟨(R Z1392 u92 92),Z5116,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2247,Z5519,Z2247,Z2247⟩,⟨Z3386,Z6150,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z845 65),Z4581,Z7540,(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),Z5206,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2505 u80 80) u128 128),Z5640,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3609,Z6626,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,Z6726,(R u65 Z22 65)⟩,⟨Z895,(R Z4630 u109 109),Z7602,Z895⟩,⟨Z1758,(R Z5246 u127 127),Z1758,Z1758⟩,⟨(R Z2584 u58 58),(R Z5669 u100 100),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z270,Z4080,Z6892,Z270⟩,⟨(R (R Z1022 u92 92) u116 116),Z4953,Z7799,(R (R Z1022 u92 92) u116 116)⟩,⟨Z1963,(R Z5360 u100 100),Z1963,Z1963⟩,⟨(R u126 Z2812 126),Z5758,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z440,Z4276,(R Z7173 u80 80),Z440⟩,⟨(R Z1229 u87 87),Z5039,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R u121 Z2123 121),(R Z5448 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3047 121),Z5854,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z653,Z4463,Z7388,Z653⟩,⟨Z1484,Z5138,Z1484,Z1484⟩,⟨(R Z2321 u61 61),(R Z5586 u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3470,(R Z6322 u80 80),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3787,(R Z6780 u80 80),(R u1 Z39 1)⟩,⟨Z914,(R Z4670 u127 127),(R Z7628 u116 116),Z914⟩,⟨Z1805,Z5279,Z1805,Z1805⟩,⟨Z2637,(R Z5687 u100 100),Z2637,Z2637⟩⟩,⟨⟨(R u7 Z304 7),Z4116,Z6965,(R u7 Z304 7)⟩,⟨Z1088,Z4980,(R Z7830 u116 116),Z1088⟩,⟨(R u7 Z1996 7),Z5380,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2876 u87 87) u127 127),Z5777,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u76 Z480 76),Z4319,(R Z7225 u116 116),(R u76 Z480 76)⟩,⟨(R u121 Z1280 121),(R Z5072 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2191,Z5471,Z2191,Z2191⟩,⟨Z3231,Z5994,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z716 7),(R Z4504 u100 100),(R (R Z7466 u80 80) u116 116),(R u7 Z716 7)⟩,⟨Z1580,Z5163,Z1580,Z1580⟩,⟨Z2407,Z5606,Z2407,Z2407⟩,⟨Z3522,(R Z6394 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z87,Z3858,Z6815,Z87⟩,⟨Z967,(R Z4730 u127 127),Z7678,Z967⟩,⟨Z1828,(R Z5315 u100 100),Z1828,Z1828⟩,⟨Z2667,Z5710,Z2667,Z2667⟩⟩,⟨⟨Z334,(R Z4159 u109 109),(R Z7020 u116 116),Z334⟩,⟨(R Z1127 u94 94),(R Z4999 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2038,Z5398,Z2038,Z2038⟩,⟨(R (R Z2930 u116 116) u128 128),Z5802,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z526 76),Z4346,Z7275,(R u76 Z526 76)⟩,⟨(R u28 Z1351 28),Z5091,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2232,(R Z5493 u127 127),Z2232,Z2232⟩,⟨Z3353,Z6070,Z3353,Z3353⟩⟩,⟨⟨(R Z780 u12 12),(R Z4551 u127 127),Z7492,(R Z780 u12 12)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5184,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2454,(R Z5624 u127 127),Z2454,Z2454⟩,⟨Z3581,Z6514,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3947,Z6865,(R u76 Z181 76)⟩,⟨Z983,(R Z4929 u109 109),Z7770,Z983⟩,⟨(R Z1894 u53 53),Z5342,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2683,Z5733,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z370 71),Z4212,Z7089,(R u71 Z370 71)⟩,⟨Z1195,Z5019,Z1195,Z1195⟩,⟨Z2072,(R Z5431 u100 100),Z2072,Z2072⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z5826 u109 109),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z602,Z4430,(R Z7330 u116 116),Z602⟩,⟨(R u28 Z1399 28),Z5120,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2254,(R (R Z5531 u100 100) u127 127),Z2254,Z2254⟩,⟨Z3413,(R Z6174 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z853 65),(R Z4586 u127 127),Z7552,(R u65 Z853 65)⟩,⟨Z1706,Z5211,Z1706,Z1706⟩,⟨(R u57 Z2515 57),Z5650,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3619,Z6650,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R Z6749 u80 80),(R u65 Z27 65)⟩,⟨Z902,(R Z4640 u109 109),Z7612,Z902⟩,⟨(R Z1762 u100 100),(R Z5256 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2607 u116 116),(R Z5673 u100 100),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z288,Z4088,Z6918,Z288⟩,⟨(R Z1047 u53 53),Z4957,(R Z7806 u116 116),(R Z1047 u53 53)⟩,⟨(R Z1972 u110 110),(R Z5365 u109 109),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 Z2818 126),(R Z5762 u109 109),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z461 u12 12),Z4286,(R Z7193 u80 80),(R Z461 u12 12)⟩,⟨(R Z1233 u87 87),Z5044,(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨(R u46 Z2143 46),(R (R Z5453 u100 100) u127 127),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z3060 121),(R Z5862 u127 127),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u46 Z659 46),(R Z4472 u100 100),(R (R Z7409 u80 80) u116 116),(R u46 Z659 46)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5145,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z5590 u100 100) u109 109),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3489,(R Z6338 u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3824,(R (R Z6791 u80 80) u116 116),(R u1 Z43 1)⟩,⟨Z926,Z4683,Z7639,Z926⟩,⟨(R Z1815 u100 100),(R Z5287 u109 109),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2652,(R (R Z5692 u100 100) u127 127),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z316 7),Z4126,(R Z6980 u116 116),(R u7 Z316 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4984,Z7837,(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),Z5384,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2888,(R Z5788 u127 127),Z2888,Z2888⟩⟩,⟨⟨Z484,(R Z4323 u100 100),Z7241,Z484⟩,⟨(R (R Z1313 u30 30) u58 58),Z5077,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2198,Z5479,Z2198,Z2198⟩,⟨(R (R Z3235 u61 61) u64 64),Z6010,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4510 u100 100) u127 127),(R (R Z7472 u80 80) u116 116),(R u7 Z723 7)⟩,⟨(R Z1600 u87 87),(R Z5169 u109 109),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2415,Z5610,Z2415,Z2415⟩,⟨Z3530,Z6422,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3862,Z6824,(R u7 (R u1 Z100 1) 7)⟩,⟨Z971,(R Z4909 u100 100),Z7706,Z971⟩,⟨Z1832,(R Z5319 u109 109),Z1832,Z1832⟩,⟨Z2671,Z5715,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z338 7),Z4170,Z7027,(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),(R Z5004 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2047,Z5403,Z2047,Z2047⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5809,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z545,Z4362,(R Z7281 u116 116),Z545⟩,⟨Z1381,Z5095,Z1381,Z1381⟩,⟨Z2238,(R Z5498 u127 127),Z2238,Z2238⟩,⟨Z3372,Z6086,Z3372,Z3372⟩⟩,⟨⟨Z811,(R Z4560 u109 109),Z7506,Z811⟩,⟨Z1659,(R Z5192 u127 127),Z1659,Z1659⟩,⟨Z2463,(R Z5629 u109 109),Z2463,Z2463⟩,⟨Z3586,Z6578,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4058,Z6869,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z987 28),Z4939,Z7776,(R u28 Z987 28)⟩,⟨(R u117 Z1909 117),Z5346,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2758 117),Z5738,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4254,Z7112,(R u1 Z392 1)⟩,⟨Z1203,Z5023,Z1203,Z1203⟩,⟨(R Z2079 u100 100),(R Z5435 u109 109),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3018,(R Z5835 u109 109),Z3018,Z3018⟩⟩,⟨⟨Z621,(R Z4438 u109 109),Z7366,Z621⟩,⟨(R u28 Z1407 28),Z5125,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2271,(R Z5543 u109 109),Z2271,Z2271⟩,⟨Z3422,Z6202,Z3422,Z3422⟩⟩,⟨⟨Z864,Z4596,Z7557,Z864⟩,⟨Z1723,Z5215,Z1723,Z1723⟩,⟨(R u121 Z2541 121),(R Z5654 u100 100),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3644,Z6674,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,(R Z6702 u116 116),(R u1 Z6 1)⟩,⟨Z882,(R Z4620 u127 127),Z7572,Z882⟩,⟨Z1734,Z5233,Z1734,Z1734⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5661 u100 100),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4064,Z6874,(R u71 (R u65 Z231 65) 71)⟩,⟨Z999,(R Z4944 u109 109),Z7784,Z999⟩,⟨Z1931,(R Z5352 u100 100),Z1931,Z1931⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z5746 u127 127),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),Z4264,Z7158,(R u65 Z422 65)⟩,⟨Z1222,(R Z5030 u109 109),Z1222,Z1222⟩,⟨(R u57 Z2086 57),Z5441,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3029 57),Z5841,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z631,Z4446,Z7380,Z631⟩,⟨(R u28 (R Z1419 u12 12) 28),(R (R Z5130 u100 100) u109 109),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2280,Z5557,Z2280,Z2280⟩,⟨Z3430,Z6238,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,Z6758,(R u65 Z32 65)⟩,⟨Z907,(R (R Z4648 u109 109) u127 127),Z7619,Z907⟩,⟨Z1773,Z5263,Z1773,Z1773⟩,⟨Z2613,(R (R Z5679 u100 100) u127 127),Z2613,Z2613⟩⟩,⟨⟨Z293,Z4095,(R Z6937 u80 80),Z293⟩,⟨(R u117 Z1058 117),(R Z4965 u127 127),(R Z7815 u116 116),(R u117 Z1058 117)⟩,⟨(R u7 Z1981 7),Z5371,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2833,Z5768,Z2833,Z2833⟩⟩,⟨⟨(R u76 Z470 76),Z4302,Z7206,(R u76 Z470 76)⟩,⟨(R u121 Z1268 121),Z5057,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2164,Z5462,Z2164,Z2164⟩,⟨(R (R Z3092 u58 58) u64 64),Z5958,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z4486 u100 100),(R Z7438 u80 80),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1554,Z5151,Z1554,Z1554⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5596 u100 100),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3501,Z6366,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R Z6804 u116 116),(R u65 Z65 65)⟩,⟨Z943,Z4698,Z7670,Z943⟩,⟨Z1821,(R Z5297 u127 127),Z1821,Z1821⟩,⟨Z2659,(R Z5699 u100 100),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z322 71),Z4138,Z7005,(R u71 Z322 71)⟩,⟨Z1114,(R Z4991 u100 100),Z1114,Z1114⟩,⟨(R u71 Z2021 71),(R Z5390 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z5794 u109 109),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),Z4336,Z7262,(R Z514 u12 12)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5082,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2212,(R Z5485 u109 109),Z2212,Z2212⟩,⟨Z3322,Z6030,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z748 71),(R Z4523 u109 109),(R (R Z7477 u80 80) u116 116),(R u71 Z748 71)⟩,⟨Z1606,Z5175,Z1606,Z1606⟩,⟨Z2434,(R Z5616 u127 127),Z2434,Z2434⟩,⟨Z3547,Z6462,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3880,Z6856,(R u71 (R u65 Z127 65) 71)⟩,⟨Z976,Z4914,Z7720,Z976⟩,⟨Z1837,Z5325,Z1837,Z1837⟩,⟨Z2676,(R Z5725 u109 109),Z2676,Z2676⟩⟩,⟨⟨(R u7 Z343 7),Z4184,Z7054,(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),Z5010,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2055,Z5410,Z2055,Z2055⟩,⟨(R u121 Z2955 121),(R Z5817 u109 109),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),Z4370,(R Z7288 u116 116),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R Z1389 u92 92),(R Z5103 u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2243,(R Z5507 u127 127),Z2243,Z2243⟩,⟨Z3382,(R Z6110 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z830 1),Z4570,Z7533,(R u1 Z830 1)⟩,⟨(R u65 Z1694 65),(R Z5200 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2501 u110 110) u128 128),Z5635,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3596,Z6614,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,Z6718,(R u65 Z19 65)⟩,⟨Z891,(R Z4627 u109 109),(R Z7586 u116 116),Z891⟩,⟨Z1755,Z5240,Z1755,Z1755⟩,⟨Z2576,(R Z5665 u100 100),Z2576,Z2576⟩⟩,⟨⟨Z267,Z4072,(R Z6881 u116 116),Z267⟩,⟨(R (R Z1018 u92 92) u116 116),Z4949,(R Z7789 u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1954,(R Z5356 u100 100),Z1954,Z1954⟩,⟨(R u126 (R u117 Z2806 117) 126),Z5754,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4271,Z7162,(R u65 Z430 65)⟩,⟨Z1226,(R (R Z5035 u109 109) u127 127),Z1226,Z1226⟩,⟨(R u121 Z2112 121),(R Z5445 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3033 57),Z5850,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z650 u109 109),Z4458,Z7385,(R Z650 u109 109)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5135 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2289 u100 100),Z5575,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3446,(R Z6294 u80 80),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3783,(R Z6764 u80 80),(R u1 Z36 1)⟩,⟨Z911,Z4666,Z7623,Z911⟩,⟨Z1791,Z5270,Z1791,Z1791⟩,⟨Z2632,(R (R Z5684 u100 100) u109 109),Z2632,Z2632⟩⟩,⟨⟨Z297,Z4102,Z6953,Z297⟩,⟨Z1077,Z4972,(R Z7825 u116 116),Z1077⟩,⟨(R u7 Z1990 7),Z5376,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2854 117),(R Z5773 u127 127),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u76 Z477 76),Z4308,Z7220,(R u76 Z477 76)⟩,⟨(R u121 Z1276 121),(R Z5065 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2187 u110 110),Z5466,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R (R Z3123 u92 92) u116 116) u128 128),Z5974,(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4494 u100 100),(R Z7462 u80 80),(R u7 Z710 7)⟩,⟨Z1574,Z5158,Z1574,Z1574⟩,⟨Z2403,Z5601,Z2403,Z2403⟩,⟨Z3517,Z6382,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3835,Z6811,(R u65 Z69 65)⟩,⟨Z958,(R Z4706 u127 127),Z7675,Z958⟩,⟨Z1825,Z5310,Z1825,Z1825⟩,⟨(R Z2663 u116 116),(R (R Z5706 u100 100) u127 127),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4142 u100 100),(R Z7014 u116 116),(R u71 Z329 71)⟩,⟨(R Z1123 u94 94),(R Z4995 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2032,(R Z5395 u109 109),Z2032,Z2032⟩,⟨(R (R Z2926 u116 116) u128 128),Z5799,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z522 76),Z4342,(R Z7270 u116 116),(R u76 Z522 76)⟩,⟨(R u28 Z1347 28),(R Z5087 u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2222,Z5489,Z2222,Z2222⟩,⟨Z3335,Z6046,Z3335,Z3335⟩⟩,⟨⟨Z772,Z4535,(R (R Z7484 u80 80) u116 116),Z772⟩,⟨(R u28 Z1623 28),Z5180,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2451 u109 109) u127 127),Z5620,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3564,(R Z6486 u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z164,Z3884,(R Z6861 u116 116),Z164⟩,⟨Z980,Z4919,(R Z7728 u116 116),Z980⟩,⟨Z1844,Z5338,Z1844,Z1844⟩,⟨Z2680,(R Z5730 u109 109),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z364 71),Z4204,(R Z7073 u80 80),(R u71 Z364 71)⟩,⟨Z1186,Z5015,Z1186,Z1186⟩,⟨Z2064,(R Z5419 u100 100),Z2064,Z2064⟩,⟨(R u121 Z2962 121),(R (R Z5822 u109 109) u127 127),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),Z4415,Z7314,(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R u28 Z1395 28),Z5117,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2248,(R Z5522 u100 100),Z2248,Z2248⟩,⟨Z3388,Z6154,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z847 65),Z4582,(R Z7544 u116 116),(R u65 Z847 65)⟩,⟨(R u65 Z1701 65),(R Z5207 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),Z5641,(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,⟨Z3610,Z6634,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R Z6729 u116 116),(R u65 Z23 65)⟩,⟨Z897,(R Z4631 u109 109),(R Z7603 u116 116),Z897⟩,⟨(R Z1759 u100 100),(R Z5247 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5670 u100 100),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z271,Z4082,Z6895,Z271⟩,⟨Z1023,(R Z4954 u100 100),(R Z7801 u116 116),Z1023⟩,⟨Z1966,(R Z5361 u100 100),Z1966,Z1966⟩,⟨(R u126 Z2813 126),Z5759,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z450,Z4278,Z7179,Z450⟩,⟨(R Z1230 u87 87),Z5040,(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨(R u121 Z2125 121),(R Z5449 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3048 121),Z5855,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z654,Z4464,Z7389,Z654⟩,⟨Z1485,(R Z5140 u109 109),Z1485,Z1485⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5587 u100 100),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3471,(R Z6326 u80 80),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3789,(R Z6786 u80 80),(R u1 Z40 1)⟩,⟨Z915,(R Z4672 u127 127),(R Z7630 u116 116),Z915⟩,⟨Z1808,Z5282,Z1808,Z1808⟩,⟨Z2638,(R Z5688 u100 100),Z2638,Z2638⟩⟩,⟨⟨(R u7 Z305 7),(R Z4118 u127 127),(R Z6969 u116 116),(R u7 Z305 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4981,Z7831,(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),(R Z5381 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2878,Z5781,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z481 76),Z4320,Z7226,(R u76 Z481 76)⟩,⟨Z1288,Z5073,Z1288,Z1288⟩,⟨Z2193,(R Z5472 u127 127),Z2193,Z2193⟩,⟨(R (R Z3232 u61 61) u64 64),Z5998,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4506 u100 100),(R Z7468 u80 80),(R u7 Z719 7)⟩,⟨Z1582,(R Z5164 u127 127),Z1582,Z1582⟩,⟨Z2409,(R Z5607 u127 127),Z2409,Z2409⟩,⟨Z3524,Z6398,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z88,Z3859,(R Z6816 u116 116),Z88⟩,⟨(R Z968 u87 87),Z4905,(R Z7683 u116 116),(R Z968 u87 87)⟩,⟨Z1829,Z5316,Z1829,Z1829⟩,⟨Z2668,Z5711,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z335 7),(R Z4160 u109 109),Z7022,(R u7 Z335 7)⟩,⟨(R Z1128 u94 94),(R Z5000 u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2041,Z5400,Z2041,Z2041⟩,⟨(R u57 Z2939 57),Z5804,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z529 76),Z4348,(R Z7276 u116 116),(R u76 Z529 76)⟩,⟨Z1358,Z5092,Z1358,Z1358⟩,⟨Z2233,Z5494,Z2233,Z2233⟩,⟨Z3355,Z6074,Z3355,Z3355⟩⟩,⟨⟨(R Z781 u12 12),Z4554,Z7495,(R Z781 u12 12)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z5185,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u46 Z2455 46),(R Z5625 u109 109),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3582,Z6518,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4050,Z6866,(R u76 Z184 76)⟩,⟨(R u28 Z984 28),Z4930,Z7771,(R u28 Z984 28)⟩,⟨(R Z1897 u53 53),Z5343,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2684,Z5735,Z2684,Z2684⟩⟩,⟨⟨(R Z386 u80 80),(R Z4223 u109 109),(R Z7093 u116 116),(R Z386 u80 80)⟩,⟨Z1197,(R Z5020 u127 127),Z1197,Z1197⟩,⟨Z2076,Z5432,Z2076,Z2076⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z5827 u109 109) u127 127),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z605,Z4432,Z7337,Z605⟩,⟨(R u28 Z1401 28),Z5121,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2256,Z5532,Z2256,Z2256⟩,⟨Z3415,Z6178,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z854 65),(R Z4590 u109 109),Z7553,(R u65 Z854 65)⟩,⟨Z1712,Z5212,Z1712,Z1712⟩,⟨(R u57 Z2516 57),(R Z5651 u127 127),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3620,Z6654,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3757,Z6751,(R u65 Z28 65)⟩,⟨Z903,(R Z4642 u109 109),Z7614,Z903⟩,⟨Z1763,(R (R Z5257 u100 100) u127 127),Z1763,Z1763⟩,⟨(R Z2608 u116 116),(R Z5674 u100 100),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z289,(R Z4091 u109 109),Z6923,Z289⟩,⟨(R Z1048 u53 53),(R Z4958 u109 109),Z7808,(R Z1048 u53 53)⟩,⟨(R Z1974 u110 110),Z5366,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2825,(R Z5763 u109 109),Z2825,Z2825⟩⟩,⟨⟨(R Z462 u12 12),Z4288,(R Z7195 u80 80),(R Z462 u12 12)⟩,⟨(R u57 Z1239 57),Z5045,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2149 46),Z5454,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R Z3069 u127 127),Z5866,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z663,(R Z4474 u100 100),(R Z7417 u80 80),Z663⟩,⟨(R (R Z1496 u94 94) u125 125),Z5146,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5591 u100 100),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3491,(R (R Z6342 u80 80) u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,Z6793,(R u1 Z45 1)⟩,⟨Z938,Z4684,(R Z7641 u116 116),Z938⟩,⟨(R Z1816 u100 100),(R Z5290 u109 109),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2655,(R Z5693 u100 100),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z317 7),Z4128,Z6986,(R u7 Z317 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4985,(R Z7844 u116 116),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),Z5385,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2897,(R Z5789 u109 109),Z2897,Z2897⟩⟩,⟨⟨Z485,(R Z4324 u100 100),Z7242,Z485⟩,⟨Z1322,Z5078,Z1322,Z1322⟩,⟨Z2200,(R Z5480 u127 127),Z2200,Z2200⟩,⟨Z3317,Z6014,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z725 7),Z4514,(R Z7473 u80 80),(R u7 Z725 7)⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z5170 u109 109),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2418,Z5611,Z2418,Z2418⟩,⟨Z3531,Z6426,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3863,Z6833,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z972 28),Z4910,Z7712,(R u28 Z972 28)⟩,⟨Z1833,Z5320,Z1833,Z1833⟩,⟨Z2672,(R Z5716 u127 127),Z2672,Z2672⟩⟩,⟨⟨(R u7 Z339 7),Z4172,Z7028,(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),Z5005,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2049,Z5405,Z2049,Z2049⟩,⟨(R u121 Z2949 121),(R Z5810 u127 127),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4363,Z7282,(R u76 Z574 76)⟩,⟨Z1384,Z5096,Z1384,Z1384⟩,⟨Z2239,Z5500,Z2239,Z2239⟩,⟨Z3373,Z6090,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z814 1),Z4562,Z7508,(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),Z5195,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u46 Z2465 46),(R Z5630 u109 109),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3589,Z6586,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4059,Z6870,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z988 28),(R Z4940 u100 100),Z7777,(R u28 Z988 28)⟩,⟨(R Z1919 u109 109),Z5347,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2761 117),Z5740,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4255,Z7122,(R u1 Z398 1)⟩,⟨Z1207,Z5026,Z1207,Z1207⟩,⟨Z2080,Z5436,Z2080,Z2080⟩,⟨(R u57 Z3019 57),(R (R Z5836 u109 109) u127 127),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z623,(R Z4439 u109 109),(R Z7368 u116 116),Z623⟩,⟨(R u28 Z1409 28),(R Z5126 u127 127),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u76 Z2272 76),Z5549,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3424,Z6210,Z3424,Z3424⟩⟩,⟨⟨Z873,Z4599,(R Z7559 u116 116),Z873⟩,⟨Z1724,Z5216,Z1724,Z1724⟩,⟨(R u121 Z2542 121),(R (R Z5655 u100 100) u109 109),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3649,(R Z6682 u116 116),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3689,(R Z6710 u116 116),(R u1 Z7 1)⟩,⟨Z884,(R Z4622 u109 109),(R Z7576 u116 116),Z884⟩,⟨Z1743,(R Z5235 u100 100),Z1743,Z1743⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5662 u100 100) u127 127),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4068,(R Z6876 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1002,Z4945,(R Z7785 u116 116),Z1002⟩,⟨Z1937,(R Z5353 u100 100),Z1937,Z1937⟩,⟨(R (R u117 Z2771 117) u125 125),Z5750,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4266 u100 100),Z7159,(R u65 Z424 65)⟩,⟨Z1223,(R Z5031 u109 109),Z1223,Z1223⟩,⟨(R u57 Z2089 57),(R Z5442 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3030 57),(R Z5842 u127 127),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z646,Z4447,(R Z7381 u116 116),Z646⟩,⟨(R u28 (R Z1420 u12 12) 28),(R Z5131 u100 100),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u76 Z2281 76),(R Z5559 u109 109),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3441,Z6262,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3778,Z6759,(R u65 Z33 65)⟩,⟨Z908,Z4650,Z7620,Z908⟩,⟨Z1779,Z5265,Z1779,Z1779⟩,⟨Z2619,(R (R Z5680 u100 100) u109 109),Z2619,Z2619⟩⟩,⟨⟨Z294,Z4096,(R Z6939 u80 80),Z294⟩,⟨(R u117 Z1067 117),Z4966,Z7818,(R u117 Z1067 117)⟩,⟨(R u7 Z1984 7),Z5373,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2848 u53 53),Z5769,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z472,Z4303,Z7208,Z472⟩,⟨(R u121 Z1270 121),Z5060,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2177,(R Z5463 u127 127),Z2177,Z2177⟩,⟨(R (R Z3118 u116 116) u128 128),Z5962,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z4488 u100 100),(R Z7455 u80 80),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1557,Z5154,Z1557,Z1557⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z5597 u100 100) u127 127),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3503,Z6370,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,Z6807,(R u65 Z66 65)⟩,⟨Z945,Z4700,(R Z7671 u116 116),Z945⟩,⟨Z1822,Z5298,Z1822,Z1822⟩,⟨(R Z2660 u116 116),(R Z5700 u100 100),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4139,(R Z7007 u116 116),(R u71 Z324 71)⟩,⟨Z1115,(R Z4992 u100 100),Z1115,Z1115⟩,⟨(R u71 Z2022 71),(R Z5391 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2914,(R (R Z5795 u109 109) u127 127),Z2914,Z2914⟩⟩,⟨⟨(R Z515 u12 12),(R Z4338 u109 109),(R Z7263 u116 116),(R Z515 u12 12)⟩,⟨Z1341,Z5083,Z1341,Z1341⟩,⟨Z2213,(R Z5486 u109 109),Z2213,Z2213⟩,⟨Z3323,Z6034,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z749 71),(R Z4524 u109 109),(R Z7478 u80 80),(R u71 Z749 71)⟩,⟨(R u28 Z1611 28),Z5176,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5617 u109 109),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3548,Z6466,Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z141,Z3881,Z6857,Z141⟩,⟨Z977,Z4915,(R Z7721 u116 116),Z977⟩,⟨Z1838,(R Z5326 u127 127),Z1838,Z1838⟩,⟨Z2677,(R Z5726 u109 109),Z2677,Z2677⟩⟩,⟨⟨(R u7 Z344 7),Z4191,Z7059,(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),(R Z5011 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2056,Z5415,Z2056,Z2056⟩,⟨(R u121 Z2956 121),(R Z5818 u109 109),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4392 u109 109),(R Z7293 u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R Z1390 u92 92),Z5106,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2244,(R Z5508 u127 127),Z2244,Z2244⟩,⟨Z3384,Z6114,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z840 65),Z4571,Z7535,(R u65 Z840 65)⟩,⟨(R u65 Z1695 65),Z5201,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z5636,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3606,Z6618,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,Z6723,(R u65 Z20 65)⟩,⟨Z892,(R Z4628 u109 109),Z7598,Z892⟩,⟨Z1756,Z5241,Z1756,Z1756⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5666 u100 100),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z268,(R Z4074 u100 100),(R Z6883 u116 116),Z268⟩,⟨(R (R Z1020 u92 92) u116 116),Z4950,(R Z7792 u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1957,(R Z5357 u100 100),Z1957,Z1957⟩,⟨(R u126 (R u117 Z2807 117) 126),Z5755,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4272,Z7164,(R u65 Z431 65)⟩,⟨Z1227,Z5036,Z1227,Z1227⟩,⟨(R u121 Z2117 121),(R (R Z5446 u100 100) u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3034 57),(R Z5851 u127 127),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z651 u109 109),Z4461,(R Z7386 u116 116),(R Z651 u109 109)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5136 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u46 Z2299 46),Z5579,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3447,(R Z6306 u80 80),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3784,Z6773,(R u1 Z37 1)⟩,⟨Z912,Z4667,Z7624,Z912⟩,⟨Z1802,Z5275,Z1802,Z1802⟩,⟨Z2634,(R (R Z5685 u100 100) u109 109),Z2634,Z2634⟩⟩,⟨⟨Z298,Z4114,Z6955,Z298⟩,⟨Z1079,(R Z4978 u127 127),Z7827,Z1079⟩,⟨(R u7 Z1992 7),Z5377,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2857,Z5774,Z2857,Z2857⟩⟩,⟨⟨(R u76 Z478 76),(R Z4310 u127 127),Z7221,(R u76 Z478 76)⟩,⟨(R u121 Z1277 121),Z5066,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2188 u110 110),Z5467,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u126 Z3204 126),Z5982,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4496 u100 100),(R Z7464 u80 80),(R u7 Z713 7)⟩,⟨Z1577,Z5159,Z1577,Z1577⟩,⟨Z2404,Z5602,Z2404,Z2404⟩,⟨Z3519,Z6386,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3837,Z6812,(R u65 Z70 65)⟩,⟨(R Z964 u87 87),Z4723,(R Z7676 u116 116),(R Z964 u87 87)⟩,⟨Z1826,(R Z5312 u127 127),Z1826,Z1826⟩,⟨(R Z2664 u116 116),(R (R Z5707 u100 100) u127 127),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4144 u100 100),Z7016,(R u71 Z331 71)⟩,⟨(R Z1124 u94 94),(R Z4996 u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2033,(R (R Z5396 u109 109) u127 127),Z2033,Z2033⟩,⟨(R Z2928 u128 128),Z5800,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u76 Z523 76),Z4343,Z7272,(R u76 Z523 76)⟩,⟨(R u28 Z1348 28),Z5089,(R u28 Z1348 28),(R u28 Z1348 28)⟩,⟨Z2224,Z5491,Z2224,Z2224⟩,⟨Z3351,Z6050,Z3351,Z3351⟩⟩,⟨⟨Z774,Z4543,(R Z7485 u80 80),Z774⟩,⟨(R (R Z1630 u30 30) u64 64),Z5181,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2452 u127 127),Z5622,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3566,Z6502,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3885,Z6863,(R Z165 u12 12)⟩,⟨(R u28 Z981 28),Z4926,(R Z7730 u116 116),(R u28 Z981 28)⟩,⟨Z1871,(R Z5340 u100 100),Z1871,Z1871⟩,⟨Z2681,(R (R Z5731 u109 109) u127 127),Z2681,Z2681⟩⟩,⟨⟨(R u71 Z366 71),Z4210,(R Z7076 u80 80),(R u71 Z366 71)⟩,⟨Z1191,Z5016,Z1191,Z1191⟩,⟨Z2070,(R Z5423 u109 109),Z2070,Z2070⟩,⟨(R u121 Z2963 121),(R Z5823 u109 109),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R Z4422 u100 100),Z7326,(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R u28 Z1396 28),Z5118,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2250,(R (R Z5524 u100 100) u109 109),Z2250,Z2250⟩,⟨Z3390,(R Z6162 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z849 65),Z4583,Z7546,(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),Z5209,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,(R Z5642 u127 127),Z2507,Z2507⟩,⟨Z3611,Z6638,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,Z6742,(R u65 Z25 65)⟩,⟨Z899,(R Z4632 u109 109),Z7605,Z899⟩,⟨(R Z1760 u100 100),(R Z5248 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2596,(R (R Z5671 u100 100) u127 127),Z2596,Z2596⟩⟩,⟨⟨Z272,Z4084,Z6911,Z272⟩,⟨Z1025,Z4955,Z7803,Z1025⟩,⟨Z1969,(R (R Z5362 u100 100) u127 127),Z1969,Z1969⟩,⟨(R u126 Z2815 126),(R Z5760 u127 127),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z459,Z4280,Z7182,Z459⟩,⟨(R Z1231 u87 87),(R Z5041 u127 127),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2136,(R Z5451 u100 100),Z2136,Z2136⟩,⟨(R u121 Z3058 121),Z5860,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4466 u127 127),Z7392,(R u46 Z656 46)⟩,⟨Z1487,Z5141,Z1487,Z1487⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5588 u100 100),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3472,(R Z6330 u80 80),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3791,(R Z6787 u80 80),(R u1 Z41 1)⟩,⟨Z916,Z4676,(R Z7632 u116 116),Z916⟩,⟨(R Z1813 u100 100),Z5283,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2639,(R Z5690 u100 100),Z2639,Z2639⟩⟩,⟨⟨(R u7 Z306 7),(R Z4120 u127 127),Z6976,(R u7 Z306 7)⟩,⟨(R Z1099 u54 54),Z4982,Z7833,(R Z1099 u54 54)⟩,⟨(R u71 Z2007 71),(R Z5382 u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2884,(R Z5782 u127 127),Z2884,Z2884⟩⟩,⟨⟨(R u76 Z482 76),(R Z4321 u100 100),Z7231,(R u76 Z482 76)⟩,⟨(R u28 Z1290 28),Z5075,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2194,(R Z5473 u109 109),Z2194,Z2194⟩,⟨(R (R Z3233 u61 61) u64 64),Z6002,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4507 u100 100),(R Z7469 u80 80),(R u7 Z720 7)⟩,⟨Z1585,(R Z5165 u109 109),Z1585,Z1585⟩,⟨Z2412,Z5608,Z2412,Z2412⟩,⟨Z3527,Z6414,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3860,Z6822,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z969 u87 87),Z4906,Z7699,(R Z969 u87 87)⟩,⟨Z1830,Z5317,Z1830,Z1830⟩,⟨Z2669,Z5712,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z336 7),Z4162,Z7023,(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),(R (R Z5001 u100 100) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2042,Z5401,Z2042,Z2042⟩,⟨(R u57 Z2945 57),Z5805,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z535,Z4352,Z7278,Z535⟩,⟨Z1378,Z5093,Z1378,Z1378⟩,⟨Z2236,Z5496,Z2236,Z2236⟩,⟨Z3357,Z6078,Z3357,Z3357⟩⟩,⟨⟨(R Z783 u12 12),(R Z4557 u109 109),Z7498,(R Z783 u12 12)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5190,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2459,(R Z5626 u109 109),Z2459,Z2459⟩,⟨Z3583,(R Z6526 u116 116),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4051,(R Z6867 u116 116),(R Z190 u100 100)⟩,⟨(R u28 Z985 28),Z4932,Z7772,(R u28 Z985 28)⟩,⟨(R u117 Z1900 117),(R Z5344 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2685,Z5736,Z2685,Z2685⟩⟩,⟨⟨Z387,Z4247,Z7101,Z387⟩,⟨Z1198,(R Z5021 u109 109),Z1198,Z1198⟩,⟨(R Z2077 u100 100),Z5433,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z5830 u109 109),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z609,Z4434,Z7347,Z609⟩,⟨(R u28 Z1403 28),Z5122,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2259,Z5540,Z2259,Z2259⟩,⟨Z3417,Z6182,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z856 65),(R Z4592 u109 109),Z7554,(R u65 Z856 65)⟩,⟨Z1715,Z5213,Z1715,Z1715⟩,⟨(R u121 Z2535 121),(R Z5652 u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3632,Z6662,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3762,Z6755,(R u65 Z29 65)⟩,⟨Z904,(R Z4643 u109 109),Z7615,Z904⟩,⟨(R Z1764 u100 100),Z5258,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2610 u116 116),(R Z5675 u100 100),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z290,(R Z4092 u109 109),Z6926,Z290⟩,⟨(R Z1049 u53 53),Z4959,(R Z7810 u116 116),(R Z1049 u53 53)⟩,⟨(R Z1975 u110 110),Z5367,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2830,(R Z5765 u109 109),Z2830,Z2830⟩⟩,⟨⟨(R Z464 u12 12),Z4291,(R Z7196 u80 80),(R Z464 u12 12)⟩,⟨(R u57 Z1242 57),Z5049,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2151,Z5455,Z2151,Z2151⟩,⟨Z3071,(R Z5868 u127 127),Z3071,Z3071⟩⟩,⟨⟨Z683,(R Z4475 u100 100),(R (R Z7421 u80 80) u116 116),Z683⟩,⟨(R (R Z1497 u94 94) u125 125),Z5148,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5592 u100 100),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3495,Z6350,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3826,Z6795,(R u65 Z62 65)⟩,⟨Z940,Z4687,Z7654,Z940⟩,⟨Z1817,(R (R Z5291 u109 109) u127 127),Z1817,Z1817⟩,⟨Z2656,(R Z5695 u100 100),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z318 71),Z4130,Z6988,(R u71 Z318 71)⟩,⟨Z1103,Z4988,(R Z7846 u116 116),Z1103⟩,⟨(R u71 Z2016 71),Z5387,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z5790 u109 109),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z486,Z4328,(R Z7246 u116 116),Z486⟩,⟨(R (R Z1336 u92 92) u94 94),Z5079,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2204,(R Z5481 u109 109),Z2204,Z2204⟩,⟨Z3318,Z6018,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z742 71),Z4515,(R Z7474 u80 80),(R u71 Z742 71)⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R Z5171 u109 109) u127 127),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2420,Z5612,Z2420,Z2420⟩,⟨Z3534,Z6430,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,(R Z6837 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,Z4911,(R Z7716 u116 116),Z973⟩,⟨Z1834,Z5321,Z1834,Z1834⟩,⟨Z2673,Z5722,Z2673,Z2673⟩⟩,⟨⟨(R u7 Z340 7),Z4180,(R Z7029 u116 116),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),Z5006,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2052,Z5406,Z2052,Z2052⟩,⟨(R u121 Z2951 121),Z5814,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z576 76),Z4364,Z7283,(R u76 Z576 76)⟩,⟨Z1386,Z5099,Z1386,Z1386⟩,⟨Z2240,Z5501,Z2240,Z2240⟩,⟨Z3375,(R Z6094 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z817 1),Z4564,(R Z7510 u116 116),(R u1 Z817 1)⟩,⟨(R u1 Z1672 1),(R Z5196 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2472,(R (R Z5631 u109 109) u127 127),Z2472,Z2472⟩,⟨Z3591,Z6602,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4060,Z6871,(R u7 (R u1 Z206 1) 7)⟩,⟨Z989,Z4941,(R Z7780 u116 116),Z989⟩,⟨Z1924,Z5349,Z1924,Z1924⟩,⟨(R (R u117 Z2766 117) u125 125),Z5741,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),Z4256,Z7139,(R u65 Z415 65)⟩,⟨Z1219,Z5027,Z1219,Z1219⟩,⟨(R Z2081 u100 100),Z5437,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3020 57),(R (R Z5837 u109 109) u127 127),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z625,(R Z4440 u109 109),Z7371,Z625⟩,⟨(R u28 Z1412 28),(R Z5127 u100 100),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2274,(R Z5550 u127 127),Z2274,Z2274⟩,⟨Z3425,Z6218,Z3425,Z3425⟩⟩,⟨⟨Z875,Z4614,(R Z7562 u116 116),Z875⟩,⟨Z1726,Z5217,Z1726,Z1726⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5656 u100 100),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3651,Z6690,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3691,Z6714,(R u1 Z15 1)⟩,⟨Z885,(R Z4623 u109 109),Z7582,Z885⟩,⟨Z1744,Z5237,Z1744,Z1744⟩,⟨Z2560,(R Z5663 u100 100),Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4070,Z6877,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1008,Z4946,Z7786,Z1008⟩,⟨(R u46 Z1942 46),(R Z5354 u100 100),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z5751 u127 127),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4267 u100 100),Z7160,(R u65 Z427 65)⟩,⟨Z1224,(R Z5033 u109 109),Z1224,Z1224⟩,⟨(R u57 Z2095 57),(R Z5443 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3031 57),Z5844,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z647 u109 109),Z4448,Z7383,(R Z647 u109 109)⟩,⟨Z1447,(R Z5132 u100 100),Z1447,Z1447⟩,⟨(R u76 Z2284 76),(R Z5564 u109 109),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3443,Z6270,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3780,Z6761,(R u65 Z34 65)⟩,⟨Z909,Z4654,(R Z7621 u116 116),Z909⟩,⟨Z1787,Z5266,Z1787,Z1787⟩,⟨Z2620,(R (R Z5681 u100 100) u109 109),Z2620,Z2620⟩⟩,⟨⟨Z295,Z4098,(R Z6940 u80 80),Z295⟩,⟨(R Z1070 u87 87),Z4969,Z7819,(R Z1070 u87 87)⟩,⟨(R u7 Z1986 7),(R Z5374 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2850,Z5771,Z2850,Z2850⟩⟩,⟨⟨Z473,Z4306,Z7209,Z473⟩,⟨(R u121 Z1271 121),(R Z5061 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2183 u110 110),Z5464,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),Z5966,(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨Z705,(R Z4490 u100 100),(R Z7457 u80 80),Z705⟩,⟨Z1560,Z5155,Z1560,Z1560⟩,⟨Z2401,Z5598,Z2401,Z2401⟩,⟨Z3505,Z6374,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3832,Z6809,(R u65 Z67 65)⟩,⟨Z947,Z4702,Z7673,Z947⟩,⟨Z1823,Z5301,Z1823,Z1823⟩,⟨(R Z2661 u116 116),(R (R Z5701 u100 100) u127 127),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4140,Z7010,(R u71 Z326 71)⟩,⟨Z1118,(R Z4993 u100 100),Z1118,Z1118⟩,⟨(R u71 Z2023 71),(R Z5392 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2920,Z5796,Z2920,Z2920⟩⟩,⟨⟨(R Z518 u12 12),(R Z4339 u109 109),Z7264,(R Z518 u12 12)⟩,⟨(R u28 Z1343 28),Z5085,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2214,(R (R Z5487 u109 109) u127 127),Z2214,Z2214⟩,⟨Z3325,Z6038,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z751 71),Z4527,(R Z7479 u80 80),(R u71 Z751 71)⟩,⟨(R u28 Z1612 28),(R Z5177 u127 127),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R Z2449 u109 109),Z5618,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3550,Z6470,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3882,Z6858,(R Z162 u12 12)⟩,⟨(R u28 Z978 28),Z4916,Z7722,(R u28 Z978 28)⟩,⟨Z1839,(R Z5328 u100 100),Z1839,Z1839⟩,⟨Z2678,(R Z5727 u109 109),Z2678,Z2678⟩⟩,⟨⟨(R u71 Z361 71),Z4192,Z7062,(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),(R Z5013 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2058,(R Z5416 u127 127),Z2058,Z2058⟩,⟨(R u121 Z2957 121),(R Z5820 u109 109),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),Z4394,(R Z7298 u80 80),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R Z1391 u92 92),(R Z5115 u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2245,(R Z5509 u100 100),Z2245,Z2245⟩,⟨Z3385,Z6138,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z843 65),Z4578,(R Z7537 u116 116),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),Z5202,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),Z5638,(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,⟨Z3608,(R Z6622 u116 116),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,Z6725,(R u65 Z21 65)⟩,⟨Z894,(R Z4629 u109 109),Z7599,Z894⟩,⟨Z1757,Z5245,Z1757,Z1757⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5667 u100 100),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z269,(R Z4076 u100 100),Z6887,Z269⟩,⟨(R (R Z1021 u92 92) u116 116),Z4952,Z7798,(R (R Z1021 u92 92) u116 116)⟩,⟨Z1962,(R Z5358 u100 100),Z1962,Z1962⟩,⟨(R u126 Z2809 126),Z5756,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z436,Z4274,(R Z7165 u116 116),Z436⟩,⟨Z1228,Z5037,Z1228,Z1228⟩,⟨(R u121 Z2119 121),(R Z5447 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3046 121),(R Z5852 u127 127),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z652,Z4462,Z7387,Z652⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5137 u100 100) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2310,Z5584,Z2310,Z2310⟩,⟨Z3469,(R Z6318 u80 80),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3786,(R Z6777 u116 116),(R u1 Z38 1)⟩,⟨Z913,Z4668,(R Z7625 u116 116),Z913⟩,⟨Z1803,(R Z5276 u127 127),Z1803,Z1803⟩,⟨Z2635,(R (R (R Z5686 u100 100) u109 109) u127 127),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z302 7),Z4115,(R Z6957 u116 116),(R u7 Z302 7)⟩,⟨Z1082,(R Z4979 u100 100),(R Z7828 u116 116),Z1082⟩,⟨(R u7 Z1993 7),Z5379,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2863 117),Z5776,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u76 Z479 76),Z4318,Z7224,(R u76 Z479 76)⟩,⟨(R u121 Z1279 121),Z5071,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,Z5470,Z2189,Z2189⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z5986,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4502 u100 100),(R Z7465 u80 80),(R u7 Z714 7)⟩,⟨Z1578,Z5162,Z1578,Z1578⟩,⟨Z2406,Z5603,Z2406,Z2406⟩,⟨Z3521,Z6390,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,Z6813,(R u65 Z71 65)⟩,⟨(R Z966 u87 87),Z4724,Z7677,(R Z966 u87 87)⟩,⟨Z1827,Z5314,Z1827,Z1827⟩,⟨Z2665,(R Z5709 u109 109),Z2665,Z2665⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4150,Z7017,(R (R u71 Z333 71) u87 87)⟩,⟨(R Z1126 u94 94),(R Z4997 u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2036,Z5397,Z2036,Z2036⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z5801 u127 127),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z525 76),Z4344,Z7273,(R u76 Z525 76)⟩,⟨(R u28 Z1349 28),(R Z5090 u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2226,Z5492,Z2226,Z2226⟩,⟨Z3352,Z6054,Z3352,Z3352⟩⟩,⟨⟨(R Z779 u12 12),Z4546,Z7490,(R Z779 u12 12)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5182 u127 127),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R (R Z2453 u109 109) u127 127),Z5623,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3568,Z6506,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3886,Z6864,(R Z166 u12 12)⟩,⟨Z982,Z4927,Z7769,Z982⟩,⟨Z1893,Z5341,Z1893,Z1893⟩,⟨Z2682,Z5732,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z367 71),Z4211,(R (R Z7080 u80 80) u116 116),(R u71 Z367 71)⟩,⟨Z1193,Z5018,Z1193,Z1193⟩,⟨Z2071,Z5429,Z2071,Z2071⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z5825 u109 109),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z599,(R Z4424 u100 100),Z7329,Z599⟩,⟨(R u28 Z1398 28),(R Z5119 u109 109),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2253,(R Z5530 u100 100),Z2253,Z2253⟩,⟨Z3412,Z6170,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z851 65),Z4584,(R Z7550 u116 116),(R u65 Z851 65)⟩,⟨(R u65 Z1704 65),(R Z5210 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2509 57),Z5645,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,(R Z6646 u116 116),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,Z6748,(R u65 Z26 65)⟩,⟨Z901,(R Z4638 u109 109),Z7606,Z901⟩,⟨(R Z1761 u100 100),(R (R Z5250 u100 100) u109 109),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2605,(R (R Z5672 u100 100) u109 109),Z2605,Z2605⟩⟩,⟨⟨Z287,Z4086,(R Z6915 u116 116),Z287⟩,⟨(R Z1046 u53 53),Z4956,Z7804,(R Z1046 u53 53)⟩,⟨(R Z1971 u110 110),Z5363,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 Z2816 126),(R Z5761 u109 109),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z460,(R Z4282 u109 109),Z7185,Z460⟩,⟨(R Z1232 u87 87),Z5042,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u46 Z2141 46),(R Z5452 u100 100),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z3059 121),(R Z5861 u127 127),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z657,(R Z4471 u100 100),(R Z7405 u80 80),Z657⟩,⟨Z1490,Z5142,Z1490,Z1490⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5589 u100 100),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3473,(R Z6334 u80 80),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R Z6788 u80 80),(R u1 Z42 1)⟩,⟨Z917,Z4682,Z7637,Z917⟩,⟨(R Z1814 u100 100),(R Z5285 u109 109),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2651,(R Z5691 u100 100),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z315 7),Z4124,Z6978,(R u7 Z315 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4983 u109 109),(R Z7835 u116 116),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),Z5383,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2885,Z5786,Z2885,Z2885⟩⟩,⟨⟨Z483,(R Z4322 u100 100),Z7232,Z483⟩,⟨(R u28 Z1302 28),(R Z5076 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2196,Z5474,Z2196,Z2196⟩,⟨(R (R Z3234 u61 61) u64 64),Z6006,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4508 u100 100),(R Z7470 u80 80),(R u7 Z722 7)⟩,⟨Z1591,(R Z5166 u109 109),Z1591,Z1591⟩,⟨Z2413,(R Z5609 u109 109),Z2413,Z2413⟩,⟨Z3528,Z6418,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3861,Z6823,(R u7 (R u1 Z99 1) 7)⟩,⟨Z970,Z4908,(R Z7703 u116 116),Z970⟩,⟨Z1831,Z5318,Z1831,Z1831⟩,⟨Z2670,Z5714,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z337 7),Z4168,(R Z7025 u116 116),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),Z5002,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2044,(R Z5402 u127 127),Z2044,Z2044⟩,⟨(R u57 Z2946 57),(R Z5806 u127 127),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z538,Z4360,Z7280,Z538⟩,⟨Z1379,(R Z5094 u109 109),Z1379,Z1379⟩,⟨Z2237,Z5497,Z2237,Z2237⟩,⟨Z3359,Z6082,Z3359,Z3359⟩⟩,⟨⟨(R Z784 u12 12),(R Z4559 u109 109),(R Z7499 u116 116),(R Z784 u12 12)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z5191 u127 127),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2461,(R Z5627 u109 109),Z2461,Z2461⟩,⟨Z3585,Z6570,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z194,Z4052,Z6868,Z194⟩,⟨Z986,Z4937,(R Z7774 u116 116),Z986⟩,⟨(R u117 Z1903 117),Z5345,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2686,(R Z5737 u127 127),Z2686,Z2686⟩⟩,⟨⟨(R u1 Z389 1),Z4253,(R Z7105 u116 116),(R u1 Z389 1)⟩,⟨Z1200,Z5022,Z1200,Z1200⟩,⟨(R Z2078 u100 100),Z5434,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z5831 u109 109) u127 127),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z620,Z4436,Z7364,Z620⟩,⟨(R u28 Z1405 28),Z5124,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2269,(R Z5541 u127 127),Z2269,Z2269⟩,⟨Z3418,Z6198,Z3418,Z3418⟩⟩,⟨⟨Z859,Z4594,(R Z7555 u116 116),Z859⟩,⟨Z1720,(R Z5214 u109 109),Z1720,Z1720⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5653 u100 100),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3642,(R Z6666 u116 116),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3763,Z6756,(R u65 Z30 65)⟩,⟨Z905,(R Z4644 u109 109),(R Z7616 u116 116),Z905⟩,⟨Z1765,Z5261,Z1765,Z1765⟩,⟨Z2611,(R Z5677 u100 100),Z2611,Z2611⟩⟩,⟨⟨Z291,Z4093,Z6929,Z291⟩,⟨Z1054,Z4960,Z7812,Z1054⟩,⟨(R Z1976 u110 110),Z5368,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2831,(R Z5766 u109 109),Z2831,Z2831⟩⟩,⟨⟨(R u76 Z467 76),Z4292,(R (R Z7200 u80 80) u116 116),(R u76 Z467 76)⟩,⟨(R u57 Z1248 57),Z5054,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2154 46),(R Z5456 u109 109),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u28 Z3080 28),(R Z5872 u127 127),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4478 u100 100),(R Z7428 u80 80),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5149 u109 109),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5593 u100 100),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3498,Z6354,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3827,Z6799,(R u65 Z63 65)⟩,⟨Z941,Z4688,Z7661,Z941⟩,⟨Z1819,Z5292,Z1819,Z1819⟩,⟨Z2657,(R Z5696 u100 100),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z319 71),Z4131,(R Z6990 u116 116),(R u71 Z319 71)⟩,⟨Z1105,Z4989,Z1105,Z1105⟩,⟨(R u71 Z2018 71),Z5388,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z5791 u109 109),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z491,Z4330,Z7258,Z491⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5080 u109 109),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2207,(R Z5482 u109 109),Z2207,Z2207⟩,⟨Z3319,(R Z6022 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z745 71),Z4516,(R Z7475 u80 80),(R u71 Z745 71)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5172,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2423,Z5614,Z2423,Z2423⟩,⟨Z3545,(R Z6442 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,Z6850,(R u71 (R u65 Z125 65) 71)⟩,⟨Z974,Z4912,Z7718,Z974⟩,⟨Z1835,Z5322,Z1835,Z1835⟩,⟨Z2674,Z5723,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z341 7),Z4182,(R Z7032 u116 116),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),Z5007,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2053,(R Z5407 u127 127),Z2053,Z2053⟩,⟨(R u121 Z2952 121),(R Z5815 u127 127),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4366 u127 127),Z7284,(R u76 Z581 76)⟩,⟨Z1387,Z5100,Z1387,Z1387⟩,⟨Z2241,(R Z5502 u127 127),Z2241,Z2241⟩,⟨Z3376,Z6102,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z823 1),Z4566,Z7518,(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),Z5197,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2479 u64 64),Z5632,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3593,Z6606,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4062,(R Z6872 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z990 28),Z4942,Z7782,(R u28 Z990 28)⟩,⟨Z1925,Z5350,Z1925,Z1925⟩,⟨(R (R u117 Z2767 117) u125 125),Z5744,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4262,Z7146,(R u65 Z418 65)⟩,⟨Z1220,(R Z5028 u127 127),Z1220,Z1220⟩,⟨(R Z2082 u100 100),Z5438,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z3021 57),Z5838,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z626,Z4442,(R Z7375 u116 116),Z626⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5128 u100 100),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R u76 Z2275 76),Z5553,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3427,(R Z6226 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z877,Z4616,(R Z7564 u116 116),Z877⟩,⟨Z1727,Z5220,Z1727,Z1727⟩,⟨(R u121 Z2547 121),(R Z5657 u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3656,(R Z6694 u116 116),Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37110 ok37110)
