import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s44253 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195211) (lf 90117) (lf 90117)) (node (lf 100617059377319) (lf 1026913080728682536) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217785703672605851654) (lf 116560715481146) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930162520133) (lf 7969759128750899150860) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1695903) (lf 3482023) (lf 1695903) (lf 1695903)) (node (lf 1053937981860438178) (lf 7896044227642150830124) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 59928820162629) (lf 117661435084876) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282196222757367775272) (lf 6494001601647080685604) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1319049) (lf 8412471988117571960860) (lf 1319049) (lf 1319049)) (node (lf 1466419) (lf 7822257255745224917044) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 119854821277786) (lf 14698569875) (lf 14698569875)) (node (lf 991349) (lf 8781695110963702595632) (lf 991349) (lf 991349))) (node (node (lf 14966841503) (lf 7896161312436369653788) (lf 14966841503) (lf 14966841503)) (node (lf 855786745484361882) (lf 981884780365283382) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245066907) (lf 8560036922513145774088) (lf 122610245066907) (lf 122610245066907)) (lf 3326235))) (node (node (node (lf 1409392645) (lf 3424597) (lf 1409392645) (lf 1409392645)) (node (lf 3288670247) (lf 954855488033030184) (lf 3288670247) (lf 3288670247)) (node (lf 40136939708425) (lf 963882476215304264) (lf 40136939708425) (lf 40136939708425)) (node (lf 1044961022799544484) (lf 8560289126291302236172) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 11879456909) (lf 3416479) (lf 11879456909) (lf 11879456909)) (node (lf 90673421238057828838834188) (lf 8412634126500250615852) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436465227) (lf 128656551526476) (lf 5436465227) (lf 5436465227)) (node (lf 13355938164705535475754) (lf 7969903257133114802212) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 102815008792731) (lf 94568469331996) (lf 102815008792731) (lf 102815008792731)) (node (lf 3557187605) (lf 7896125296833490157620) (lf 3557187605) (lf 3557187605)) (node (lf 972894631594852500) (lf 128650914381920) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16577781943) (lf 8560226106682844512324) (lf 16577781943) (lf 16577781943))) (node (node (lf 2617548835) (lf 119857237147676) (lf 2617548835) (lf 2617548835)) (node (lf 12819325103) (lf 8043735279319965663286) (lf 12819325103) (lf 12819325103)) (node (lf 6241820701) (lf 7674728314962298044424) (lf 6241820701) (lf 6241820701)) (lf 3260711))) (node (node (node (lf 106507) (lf 3277151) (lf 106507) (lf 106507)) (node (lf 97318121824421) (lf 1026913082071089192) (lf 97318121824421) (lf 97318121824421)) (node (lf 57730333745161) (lf 117654187327560) (lf 57730333745161) (lf 57730333745161)) (node (lf 135805726957799) (lf 7969930269934786052116) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1466515) (lf 11543085063) (lf 1466515) (lf 1466515)) (node (lf 3154468903) (lf 117659287601196) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 14227865684) (lf 16040714443) (lf 16040714443)) (node (lf 7315497005) (lf 7674728331454972461094) (lf 7315497005) (lf 7315497005))) (node (node (lf 18143888236557) (lf 7822239228152575868956) (lf 18143888236557) (lf 18143888236557)) (node (lf 12282388647) (lf 8486466143189543338036) (lf 12282388647) (lf 12282388647)) (node (lf 14564384967) (lf 7305541231908302716936) (lf 14564384967) (lf 14564384967)) (node (lf 210014103650366) (lf 8781695123058330501190) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 55528894308389) (lf 774711499716657192) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624713411) (lf 119858981978166) (lf 13624713411) (lf 13624713411)) (node (lf 122610177982622) (lf 8781623031379431981064) (lf 122610177982622) (lf 122610177982622)) (lf 3375413))) (node (node (node (lf 918828892453732493) (lf 3457383) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1400875) (lf 98967589650476) (lf 1400875) (lf 1400875)) (node (lf 129206375243971) (lf 1053967664244621384) (lf 129206375243971) (lf 129206375243971)) (node (lf 9076843046387410583718) (lf 8560289133987883630618) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14295474325) (lf 15301640199) (lf 14295474325) (lf 14295474325)) (node (lf 8781505959783715651750) (lf 8634112148975479734316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027440272) (lf 1035945568885276758) (lf 14027440272) (lf 14027440272)) (node (lf 958563) (lf 7674737340853250474026) (lf 958563) (lf 958563))) (node (node (lf 1302559) (lf 963856087936204828) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 126455917625396) (lf 1531963) (lf 1531963)) (node (lf 66526426882121) (lf 7969714090555602108424) (lf 66526426882121) (lf 66526426882121)) (lf 3326217)) (node (node (lf 125906229502117) (lf 7822239234749645635624) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042021381) (lf 963872580610621498) (lf 55531042021381) (lf 55531042021381)) (node (lf 7181475939) (lf 8559955859918876213260) (lf 7181475939) (lf 7181475939)) (lf 3522875)))) (node (node (node (node (lf 548875) (lf 3391821) (lf 548875) (lf 548875)) (node (lf 127005875298467) (lf 92367030386728) (lf 127005875298467) (lf 127005875298467)) (node (lf 118211393151171) (lf 981886979791339578) (lf 118211393151171) (lf 118211393151171)) (node (lf 59930162274341) (lf 7969876222341210996748) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1140957193) (lf 3506547) (lf 1140957193) (lf 1140957193)) (node (lf 1417261) (lf 102266124582956) (lf 1417261) (lf 1417261)) (node (lf 100344827939107644646129676) (lf 119860458373196) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 128108541542568) (lf 8781397866791225835556) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 14563942549) (lf 756690507358601244) (lf 14563942549) (lf 14563942549)) (node (lf 12282405043) (lf 102266661453876) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 1026940569861783642) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 8560181067388035842110) (lf 2023543) (lf 2023543))) (node (node (lf 1297054836638056464) (lf 8486457122796149047324) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 4094074925) (lf 1053942375476953142) (lf 4094074925) (lf 4094074925)) (node (lf 122060489244826) (lf 7231916385199915925512) (lf 122060489244826) (lf 122060489244826)) (lf 3522847))) (node (node (node (lf 4630683653) (lf 3359063) (lf 4630683653) (lf 4630683653)) (node (lf 7046766631) (lf 117659019165736) (lf 7046766631) (lf 7046766631)) (node (lf 57730333745223) (lf 1035940071326974024) (lf 57730333745223) (lf 57730333745223)) (node (lf 61029942616135) (lf 7305604288900155785236) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14026940553) (lf 3539325) (lf 14026940553) (lf 14026940553)) (node (lf 95119232770189) (lf 7896161321232462676012) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 963886874932985940) (lf 5302214727) (lf 5302214727)) (node (lf 131407411765419) (lf 8560226089090658467876) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 120409073885339) (lf 810733699665920028) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538661720085) (lf 112162266251316) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232775721031) (lf 1053967665184194660) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147481) (lf 8560289157077627813956) (lf 8121147481) (lf 8121147481))) (node (node (lf 11476967587) (lf 1053928081825988636) (lf 11476967587) (lf 11476967587)) (node (lf 860289795624386718) (lf 8634031089679745056822) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690034775) (lf 7674737322161552801800) (lf 53332690034775) (lf 53332690034775)) (lf 3195179))) (node (node (node (lf 1155085) (lf 3408225) (lf 1155085) (lf 1155085)) (node (lf 128104984289447) (lf 11275272232) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135754527527676485861384) (lf 14362001480) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 135805324288167) (lf 8560262109091584475156) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1220629) (lf 12214255623) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 8486484153190006341676) (lf 7449468967) (lf 7449468967)) (node (lf 8781650092566125297862) (lf 1026937271326900308) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449960527) (lf 8560199068592405823526) (lf 7449960527) (lf 7449960527))) (node (node (lf 18143888187405) (lf 8412535038512355262492) (lf 18143888187405) (lf 18143888187405)) (node (lf 16577388711) (lf 8412697181293080428596) (lf 16577388711) (lf 16577388711)) (node (lf 14430134471) (lf 5682263782215928414216) (lf 14430134471) (lf 14430134471)) (node (lf 3252619) (lf 8191327257303536304202) (lf 3252619) (lf 3252619))) (node (node (lf 88255274414894044227608610) (lf 8633850937998068514856) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 14161600707) (lf 12214599734) (lf 14161600707) (lf 14161600707)) (node (lf 53332690051153) (lf 5903624713299868942348) (lf 53332690051153) (lf 53332690051153)) (lf 3506485))) (node (node (node (lf 647185) (lf 3342697) (lf 647185) (lf 647185)) (node (lf 90068884478223274941366282) (lf 7527091331768779194412) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314800843) (lf 15435874376) (lf 129207314800843) (lf 129207314800843)) (node (lf 66527500755045) (lf 8560027928508030550048) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302675) (lf 15435874315) (lf 1302675) (lf 1302675)) (node (lf 11215841098488869093392) (lf 1053936878858616876) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107603027) (lf 8634103164865969160278) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 8191327239711350259754) (lf 974899) (lf 974899))) (node (node (lf 4228112411) (lf 1035913683047874588) (lf 4228112411) (lf 4228112411)) (node (lf 11584834534455804051498) (lf 12080578612) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 66526963769417) (lf 7674584199774221926408) (lf 66526963769417) (lf 66526963769417)) (lf 3162383)) (node (node (lf 1026919682631049378) (lf 819747499211669544) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125908377182403) (lf 12482838586) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504023779) (lf 7305604284502109274124) (lf 15504023779) (lf 15504023779)) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3539277) (lf 1335443) (lf 1335443)) (node (lf 1035927981128999074) (lf 8633995053186144632872) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 117661570228418) (lf 102262635233338) (lf 117661570228418) (lf 117661570228418)) (node (lf 107598678076771388835266596) (lf 8560181039900245147660) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 2214731785) (lf 3424633) (lf 2214731785) (lf 2214731785)) (node (lf 33538124898341) (lf 963864884029227052) (lf 33538124898341) (lf 33538124898341)) (node (lf 112713566560397) (lf 13690994764) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638233256) (lf 8781442902787499622436) (lf 15638233256) (lf 15638233256))) (node (node (lf 1269787) (lf 774704902646890524) (lf 1269787) (lf 1269787)) (node (lf 12550856883) (lf 963869282075738164) (lf 12550856883) (lf 12550856883)) (node (lf 102762974708232082422267924) (lf 128657491050586) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121147447) (lf 8191327250706466537534) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805829789) (lf 8043744272225569259548) (lf 10805829789) (lf 10805829789)) (node (lf 34638576148511) (lf 7896125297933001785398) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321755) (lf 8560081958509419560968) (lf 6510321755) (lf 6510321755)) (lf 3277089))) (node (node (node (lf 1122313) (lf 3359067) (lf 1122313) (lf 1122313)) (node (lf 57727649128485) (lf 8486484150990983086120) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874309) (lf 963886874261880904) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029808136231) (lf 7305631310497920057364) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7674638256168252833928) (lf 3441023) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 96768634470540) (lf 8486457131592242069548) (lf 96768634470540) (lf 96768634470540)) (node (lf 7449731143) (lf 963886876543598676) (lf 7449731143) (lf 7449731143)) (node (lf 130857655943338) (lf 8781623046772594769956) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 120409073868947) (lf 8043591149838238384156) (lf 120409073868947) (lf 120409073868947)) (node (lf 12148162708) (lf 954862083492184116) (lf 12148162708) (lf 12148162708)) (node (lf 12618104422856315822150) (lf 15704457322) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 893021) (lf 8191291226307494019142) (lf 893021) (lf 893021))) (node (node (lf 12013854883) (lf 125354795368476) (lf 12013854883) (lf 12013854883)) (node (lf 1450145) (lf 963870382258569270) (lf 1450145) (lf 1450145)) (node (lf 6510338127) (lf 7674755336560062316552) (lf 6510338127) (lf 6510338127)) (lf 3391789))) (node (node (node (lf 81000834017446539126980612) (lf 3375461) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 128104447385737) (lf 7527082324569524437036) (lf 128104447385737) (lf 128104447385737)) (node (lf 99739700883462732043010058) (lf 14630469704) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 127008828350631) (lf 6125039693076896153626) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10182981059645553156100) (lf 6443040779) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12819243183) (lf 1026915279752134700) (lf 12819243183) (lf 12819243183)) (node (lf 53331750395921) (lf 128657088397396) (lf 53331750395921) (lf 53331750395921)) (node (lf 131407411994831) (lf 8781587019075087368230) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 85837127663781805736230924) (lf 8043618171436002656284) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8120623145) (lf 1026919677798645812) (lf 8120623145) (lf 8120623145)) (node (lf 16577650887) (lf 7674512142180183867400) (lf 16577650887) (lf 16577650887)) (node (lf 3326211) (lf 8560262142076933308496) (lf 3326211) (lf 3326211))) (node (node (lf 99517145063587) (lf 7527082322370501181480) (lf 99517145063587) (lf 99517145063587)) (node (lf 8338874188302428700867) (lf 125356540198966) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332555735073) (lf 6493920523659648335884) (lf 53332555735073) (lf 53332555735073)) (lf 3211577))) (node (node (node (lf 385055) (lf 3457387) (lf 385055) (lf 385055)) (node (lf 129204361732267) (lf 819749696624312364) (lf 129204361732267) (lf 129204361732267)) (node (lf 1053962173398221003) (lf 983112) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 66527500754985) (lf 8560181050895361425440) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1761439) (lf 6641584557038233780252) (lf 1761439) (lf 1761439)) (node (lf 97318524526761) (lf 7527091336166825705524) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430150867) (lf 126458199326806) (lf 14430150867) (lf 14430150867)) (node (lf 13651122103079349665842) (lf 7674728336952530599984) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1319071) (lf 7822338307344378200092) (lf 1319071) (lf 1319071)) (node (lf 105015911276715) (lf 7896044233139708969014) (lf 105015911276715) (lf 105015911276715)) (node (lf 51133398212635) (lf 8781388844198808289288) (lf 51133398212635) (lf 51133398212635)) (lf 3293455)) (node (node (lf 88858040197222780681601030) (lf 8412553059507934543912) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125358554259650) (lf 918836585008037946) (lf 125358554259650) (lf 125358554259650)) (node (lf 15772475619) (lf 7305631306099873546252) (lf 15772475619) (lf 15772475619)) (lf 3211591)))) (node (node (node (node (lf 872488965) (lf 3293521) (lf 872488965) (lf 872488965)) (node (lf 26940786663461) (lf 8043735271623384268840) (lf 26940786663461) (lf 26940786663461)) (node (lf 1035945575865442498) (lf 128655343566906) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 125909316706469) (lf 8781587004781436207116) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 5436088337) (lf 3187075) (lf 5436088337) (lf 5436088337)) (node (lf 59926403915789) (lf 11543314476) (lf 59926403915789) (lf 59926403915789)) (node (lf 114362968260748) (lf 1026932873280389196) (lf 114362968260748) (lf 114362968260748)) (node (lf 59930564976683) (lf 7674737337554715590692) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 50031738740763) (lf 8043555121041219354652) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550824083) (lf 1035926877187407924) (lf 12550824083) (lf 12550824083)) (node (lf 117112149942421) (lf 125352379449440) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798679) (lf 7969885260326791331908) (lf 7986798679) (lf 7986798679))) (node (node (lf 1319069) (lf 117658213859356) (lf 1319069) (lf 1319069)) (node (lf 4228309039) (lf 8633995060882726027318) (lf 4228309039) (lf 4228309039)) (node (lf 6510321749) (lf 7969849198544423469064) (lf 6510321749) (lf 6510321749)) (lf 3309861))) (node (node (node (lf 9740205152082650513412) (lf 3490139) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3288670217) (lf 1053934678895755304) (lf 3288670217) (lf 3288670217)) (node (lf 57729259970569) (lf 1053958868151468104) (lf 57729259970569) (lf 57729259970569)) (node (lf 108203214755541699262988326) (lf 8191102047635353419796) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 10403094675) (lf 774704900767711239) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 8043744281021662281772) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 981901275053113428) (lf 14966989007) (lf 14966989007)) (node (lf 7315742797) (lf 8560054953404329705510) (lf 7315742797) (lf 7315742797))) (node (node (lf 981886983818403986) (lf 810733702887145500) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4228309031) (lf 954862085102796852) (lf 4228309031) (lf 4228309031)) (node (lf 122610110881991) (lf 5460866824533992112136) (lf 122610110881991) (lf 122610110881991)) (node (lf 7449862207) (lf 8560262136579375169606) (lf 7449862207) (lf 7449862207))) (node (node (lf 8338730055520019054755) (lf 1053928082765594652) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033730115) (lf 963870383869182006) (lf 5033730115) (lf 5033730115)) (node (lf 122610245099727) (lf 8560226073697495678984) (lf 122610245099727) (lf 122610245099727)) (lf 3211569))) (node (node (node (lf 112711552966797) (lf 3506533) (lf 112711552966797) (lf 112711552966797)) (node (lf 8560081976655523119240) (lf 810742497369554988) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 113813212455107) (lf 128649974775880) (lf 113813212455107) (lf 113813212455107)) (node (lf 135805189808295) (lf 8191075029336124031002) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 99516339626131) (lf 14630469639) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452267) (lf 94566053838892) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632502259728) (lf 8412697199984778100822) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1076488969238724782) (lf 8560289140584953397286) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 87971467575444) (lf 102265050841116) (lf 87971467575444) (lf 87971467575444)) (node (lf 171531867439156) (lf 8486529193584326639668) (lf 171531867439156) (lf 171531867439156)) (node (lf 48934106603593) (lf 8559982879317617229832) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211529) (lf 8560289168072744091736) (lf 3211529) (lf 3211529))) (node (node (lf 125906229436579) (lf 8412526037910170271784) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042054213) (lf 128655075131446) (lf 55531042054213) (lf 55531042054213)) (node (lf 12986944728738600452128) (lf 7453151215494289850380) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3359035))) (node (node (node (lf 1302673) (lf 3244399) (lf 1302673) (lf 1302673)) (node (lf 102816082649251) (lf 819749698234925100) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535388921925) (lf 8634031101774372962380) (lf 44535388921925) (lf 44535388921925)) (node (lf 57731139051561) (lf 8560262115688654241824) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 117659959279762) (lf 7822176177757792567324) (lf 117659959279762) (lf 117659959279762)) (node (lf 97318390276241) (lf 8412535051706494795828) (lf 97318390276241) (lf 97318390276241)) (node (lf 14698602707) (lf 14362280022) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 8560226095687728234544) (lf 1859795) (lf 1859795))) (node (node (lf 12819095707) (lf 8412634117704157593628) (lf 12819095707) (lf 12819095707)) (node (lf 104466155454634) (lf 102266795671606) (lf 104466155454634) (lf 104466155454634)) (node (lf 12765570287955625001034) (lf 7305658325498614562824) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3195163)) (node (node (lf 88859811120685952352403462) (lf 918826688061177896) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 47834058006599) (lf 112162668904506) (lf 47834058006599) (lf 47834058006599)) (node (lf 15772442787) (lf 7674584201973245181964) (lf 15772442787) (lf 15772442787)) (lf 3342663))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 286725) (lf 286725)) (node (lf 127005338443943) (lf 1035920280117641256) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821732469624815622) (lf 954865383637680186) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 55531981545509) (lf 7674638245168773726220) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1695919) (lf 3359091) (lf 1695919) (lf 1695919)) (node (lf 1053944579064430763) (lf 837764095133827116) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 44535388872717) (lf 963882478497087564) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282196222757233557544) (lf 7969741127546529169444) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1777825) (lf 8486258964412544385052) (lf 1777825) (lf 1777825)) (node (lf 3691421747) (lf 8043618184630142189620) (lf 3691421747) (lf 3691421747)) (node (lf 8043744303020015894674) (lf 8486529214475047567450) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 958565) (lf 7969876249829001691198) (lf 958565) (lf 958565))) (node (node (lf 1318945) (lf 8043735265026314502172) (lf 1318945) (lf 1318945)) (node (lf 4094124085) (lf 100062001168438) (lf 4094124085) (lf 4094124085)) (node (lf 122610245001371) (lf 8781397851398063046664) (lf 122610245001371) (lf 122610245001371)) (lf 3375389))) (node (node (node (lf 2483134469) (lf 3473749) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663433) (lf 8043744278822639026216) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933703852103) (lf 981896874993221704) (lf 48933703852103) (lf 48933703852103)) (node (lf 125909249589412) (lf 8781695091172493295628) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 14026940557) (lf 3441021) (lf 14026940557) (lf 14026940557)) (node (lf 90673421238059478307602444) (lf 8633995055385167888428) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436465223) (lf 1053954471044661324) (lf 5436465223) (lf 5436465223)) (node (lf 13355929156955920744490) (lf 8560199067492894195748) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 120407194837147) (lf 774704905868115996) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094074917) (lf 8043699249423435006004) (lf 4094074917) (lf 4094074917)) (node (lf 117112082825364) (lf 983136) (lf 117112082825364) (lf 117112082825364)) (node (lf 16577650871) (lf 8191327254005001420868) (lf 16577650871) (lf 16577650871))) (node (node (lf 2885984291) (lf 981870488727535644) (lf 2885984291) (lf 2885984291)) (node (lf 12819325087) (lf 954863183003811894) (lf 12819325087) (lf 12819325087)) (node (lf 6241755165) (lf 7969876220142187741192) (lf 6241755165) (lf 6241755165)) (lf 3309863))) (node (node (node (lf 221195) (lf 3318163) (lf 221195) (lf 221195)) (node (lf 92919941079177) (lf 8634112146776456478760) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485877828) (lf 1026938369496236104) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 131407277777095) (lf 8191291198819703324692) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1728659) (lf 11543085067) (lf 1728659) (lf 1728659)) (node (lf 4228243499) (lf 963864886311043116) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 116556286394452) (lf 14966972615) (lf 14966972615)) (node (lf 13429720636300764741676) (lf 7674737338654227218470) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 33537319477275) (lf 7896026204447548293148) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819292327) (lf 117659824472116) (lf 12819292327) (lf 12819292327)) (node (lf 16577667287) (lf 7453115184498247565320) (lf 16577667287) (lf 16577667287)) (node (lf 3187075) (lf 8191291228506517274698) (lf 3187075) (lf 3187075))) (node (node (lf 55528894341157) (lf 7822194198753371848744) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 981884782378696758) (lf 14161584323) (lf 14161584323)) (node (lf 122610177917086) (lf 8560289124092278980616) (lf 122610177917086) (lf 122610177917086)) (lf 3391797))) (node (node (node (lf 112161730035853) (lf 3178857) (lf 112161730035853) (lf 112161730035853)) (node (lf 32438613270563) (lf 810742498980167724) (lf 32438613270563) (lf 32438613270563)) (node (lf 129207314784459) (lf 15301640264) (lf 129207314784459) (lf 129207314784459)) (node (lf 9076870068535266164902) (lf 8781695098869074690074) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14295670933) (lf 15301640203) (lf 14295670933) (lf 14295670933)) (node (lf 1450033) (lf 126455380754476) (lf 1450033) (lf 1450033)) (node (lf 14027423888) (lf 1053959967663194198) (lf 14027423888) (lf 14027423888)) (node (lf 958547) (lf 8560181056392919564330) (lf 958547) (lf 958547))) (node (node (lf 2214846491) (lf 981870486714122268) (lf 2214846491) (lf 2214846491)) (node (lf 33539064422427) (lf 1035926878395613236) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332287332425) (lf 8560009900915381501960) (lf 53332287332425) (lf 53332287332425)) (lf 3195149)) (node (node (lf 810742502202319010) (lf 819747497601056808) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 97926681079912863791333380) (lf 102261024423994) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181492323) (lf 8781316788803793485836) (lf 7181492323) (lf 7181492323)) (lf 3162431)))) (node (node (node (node (lf 548883) (lf 3440973) (lf 548883) (lf 548883)) (node (lf 127005875364007) (lf 7822338313941447966760) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007486173379) (lf 119859250413626) (lf 127007486173379) (lf 127007486173379)) (node (lf 107598678076773038304280644) (lf 8560172032700990390284) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 2214731789) (lf 3252619) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131685) (lf 837764096744439852) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114897932) (lf 981896877006602316) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108541542568) (lf 7969759141945038684196) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 14563844233) (lf 6641602571436743295004) (lf 14563844233) (lf 14563844233)) (node (lf 12550840499) (lf 837768494790950964) (lf 12550840499) (lf 12550840499)) (node (lf 51132995510293) (lf 8634112174264247173210) (lf 51132995510293) (lf 51132995510293)) (node (lf 991351) (lf 7969930293024530235454) (lf 991351) (lf 991351))) (node (node (lf 1297089471455674396) (lf 8634031075386093895708) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 4094074909) (lf 12214403126) (lf 4094074909) (lf 4094074909)) (node (lf 122060489179290) (lf 7305703361494888349704) (lf 122060489179290) (lf 122060489179290)) (lf 3178785))) (node (node (node (lf 73735) (lf 3408215) (lf 73735) (lf 73735)) (node (lf 57727112241161) (lf 963862687287787560) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964745) (lf 1053954470104891464) (lf 48933166964745) (lf 48933166964745)) (node (lf 61029942616103) (lf 7969687075554907602964) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 11879587985) (lf 3359103) (lf 11879587985) (lf 11879587985)) (node (lf 97318390243469) (lf 8043735273822407524396) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 8412679184486756958292) (lf 6375989323) (lf 6375989323)) (node (lf 129207851638955) (lf 8781587017975575740452) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 102815008776339) (lf 7527082315773431414812) (lf 102815008776339) (lf 102815008776339)) (node (lf 93091568025196665124454420) (lf 918833288083767348) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232641470535) (lf 15301804132) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121032793) (lf 8781695121958818873412) (lf 8121032793) (lf 8121032793))) (node (node (lf 12013838499) (lf 10469769244) (lf 12013838499) (lf 12013838499)) (node (lf 12819243169) (lf 116560447045686) (lf 12819243169) (lf 12819243169)) (node (lf 6510338139) (lf 7969885227341442498568) (lf 6510338139) (lf 6510338139)) (lf 3244331))) (node (node (node (lf 42334217805837) (lf 3440993) (lf 42334217805837) (lf 42334217805837)) (node (lf 128104447402121) (lf 6715425585324827770924) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663051) (lf 117655797940296) (lf 1663051) (lf 1663051)) (node (lf 128108608413863) (lf 8781623037976501747732) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 46732801122323) (lf 12214255627) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449600047) (lf 8634058105779951190060) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 8634112170965712289876) (lf 1712209) (lf 1712209)) (node (lf 7449960495) (lf 7969930279830390702118) (lf 7449960495) (lf 7449960495))) (node (node (lf 33537319477269) (lf 100066027552796) (lf 33537319477269) (lf 33537319477269)) (node (lf 1107989974220161190) (lf 8634058110177997701172) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 135804653068487) (lf 5903624711100845686792) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260675) (lf 8560262138778398425162) (lf 3260675) (lf 3260675))) (node (node (lf 88255274378863047984037892) (lf 94569274638376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15235342531) (lf 100063611977782) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018385) (lf 6051198665889813790732) (lf 53332690018385) (lf 53332690018385)) (lf 3522869))) (node (node (node (lf 253963) (lf 3359083) (lf 253963) (lf 253963)) (node (lf 90068884532267570048622602) (lf 7822239236948668891180) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129207314768067) (lf 126451891093576) (lf 129207314768067) (lf 129207314768067)) (node (lf 57731273498697) (lf 7969876233336327274528) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1499283) (lf 983047) (lf 1499283) (lf 1499283)) (node (lf 1369121227842879504) (lf 11543707692) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5704933395) (lf 125358687682646) (lf 5704933395) (lf 5704933395)) (node (lf 811091) (lf 8560262121186212380714) (lf 811091) (lf 811091))) (node (node (lf 6375596059) (lf 1053928081825792028) (lf 6375596059) (lf 6375596059)) (node (lf 11584834534455804051482) (lf 837769591081353270) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14564384981) (lf 7969732104954111623176) (lf 14564384981) (lf 14564384981)) (lf 3211535)) (node (node (lf 1026919682631073957) (lf 837761894499958824) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 125908377247941) (lf 102262635036730) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772459235) (lf 7969687071156861091852) (lf 15772459235) (lf 15772459235)) (lf 3547567)))) (node (node (node (node (lf 1597587) (lf 3178833) (lf 1597587) (lf 1597587)) (node (lf 1035927981531660455) (lf 112161460944936) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 126457663250626) (lf 125356808634426) (lf 126457663250626) (lf 126457663250626)) (node (lf 107598678076773038304034852) (lf 7969903243938975268876) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 3288473609) (lf 3449251) (lf 3288473609) (lf 3288473609)) (node (lf 24741897609229) (lf 94564443029548) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 112158239883340) (lf 114912724033677) (lf 114912724033677)) (node (lf 1925227) (lf 8191210142822503530532) (lf 1925227) (lf 1925227))) (node (node (lf 32437673631771) (lf 7527046286976412385308) (lf 32437673631771) (lf 32437673631771)) (node (lf 12282388643) (lf 981883680853655604) (lf 12282388643) (lf 12282388643)) (node (lf 102762974726246480931749908) (lf 1053962167626055770) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974951) (lf 8560262132181328658494) (lf 974951) (lf 974951))) (node (node (lf 10805829789) (lf 963856088607408156) (lf 10805829789) (lf 10805829789)) (node (lf 4228341815) (lf 8043699250522946633782) (lf 4228341815) (lf 4228341815)) (node (lf 6241869909) (lf 8781442887394336833544) (lf 6241869909) (lf 6241869909)) (lf 3293473))) (node (node (node (lf 9740061023700435124228) (lf 3391835) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 2751766537) (lf 8634058103580927934504) (lf 2751766537) (lf 2751766537)) (node (lf 44535120437257) (lf 981901273039798344) (lf 44535120437257) (lf 44535120437257)) (node (lf 65427854647335) (lf 7969714097152671875092) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1204243) (lf 3473791) (lf 1204243) (lf 1204243)) (node (lf 95119165653132) (lf 8634031084182186917932) (lf 95119165653132) (lf 95119165653132)) (node (lf 7449862223) (lf 981901273442500692) (lf 7449862223) (lf 7449862223)) (node (lf 129207784521898) (lf 8560289139485441769508) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 837756402579759250) (lf 810733701276532764) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 99517749035156) (lf 8412670159695316156468) (lf 99517749035156) (lf 99517749035156)) (node (lf 122610110882003) (lf 666609718516678668) (lf 122610110882003) (lf 122610110882003)) (node (lf 892989) (lf 8560226107782356140102) (lf 892989) (lf 892989))) (node (node (lf 15235080355) (lf 1026906485001322524) (lf 15235080355) (lf 15235080355)) (node (lf 12752126112) (lf 8412679167994082541622) (lf 12752126112) (lf 12752126112)) (node (lf 6510338079) (lf 8560199052099731406856) (lf 6510338079) (lf 6510338079)) (lf 3457325))) (node (node (node (lf 95118293082253) (lf 3391845) (lf 95118293082253) (lf 95118293082253)) (node (lf 128104984289417) (lf 7822230229749414133804) (lf 128104984289417) (lf 128104984289417)) (node (lf 99740291179273090748661770) (lf 119854821228616) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805726941383) (lf 7231844337501482516506) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10537312403) (lf 589831) (lf 10537312403) (lf 10537312403)) (node (lf 16040468655) (lf 1035922479141093420) (lf 16040468655) (lf 16040468655)) (node (lf 53331750363153) (lf 1053958869091172436) (lf 53331750363153) (lf 53331750363153)) (node (lf 131407411994799) (lf 8191327237512327004198) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 88521223397517) (lf 837755299040804892) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120606761) (lf 1035926877187604532) (lf 8120606761) (lf 8120606761)) (node (lf 9076798002144061571270) (lf 5903651732698609958920) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3350935) (lf 8781623070961850581072) (lf 3350935) (lf 3350935))) (node (node (lf 125905424130211) (lf 7822230227550390878248) (lf 125905424130211) (lf 125905424130211)) (node (lf 1613893) (lf 1026920778652483638) (lf 1613893) (lf 1613893)) (node (lf 53332287299617) (lf 7010429357724455305228) (lf 53332287299617) (lf 53332287299617)) (lf 3227961))) (node (node (node (lf 647199) (lf 3506539) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 8412535047308448284716) (lf 102815948431523) (lf 102815948431523)) (node (lf 1053962173263995074) (lf 8043735291414593568844) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 57731273269289) (lf 7969930276531855818784) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1761463) (lf 6862945485923151052828) (lf 1761463) (lf 1761463)) (node (lf 11879702701) (lf 7822239241346715402292) (lf 11879702701) (lf 11879702701)) (node (lf 14698586323) (lf 1035945570093285462) (lf 14698586323) (lf 14698586323)) (node (lf 2023651) (lf 7674737344151785357360) (lf 2023651) (lf 2023651))) (node (node (lf 12819112095) (lf 7896125283639350624284) (lf 12819112095) (lf 12819112095)) (node (lf 105015911276699) (lf 837769592691966006) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909905947) (lf 6272640657369000624136) (lf 52232909905947) (lf 52232909905947)) (lf 3326223)) (node (node (lf 88859811084653856798556166) (lf 8633913988392851816488) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125358554316997) (lf 8412634134196832010298) (lf 125358554316997) (lf 125358554316997)) (node (lf 15504007363) (lf 7674566187574735667212) (lf 15504007363) (lf 15504007363)) (lf 3227975)))) (node (node (node (node (lf 1409359877) (lf 3342673) (lf 1409359877) (lf 1409359877)) (node (lf 2751782949) (lf 954855486422417448) (lf 2751782949) (lf 2751782949)) (node (lf 44535120453701) (lf 1053944575440011322) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108474179749) (lf 8191327223218675843084) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 5436219409) (lf 3219847) (lf 5436219409) (lf 5436219409)) (node (lf 90673421238059478307651620) (lf 94566053642284) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 112713499443340) (lf 8634112166567665778764) (lf 112713499443340) (lf 112713499443340)) (node (lf 61030076801099) (lf 7969885242734605287460) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 85231410240267290920763402) (lf 774704904257503260) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6863008549520194945170) (lf 12080185396) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311307415701) (lf 15435874400) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798647) (lf 8560181070686570725444) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805813393) (lf 963856090218020892) (lf 10805813393) (lf 10805813393)) (node (lf 4228309023) (lf 112162400469046) (lf 4228309023) (lf 4228309023)) (node (lf 6510321741) (lf 8560145008904202862600) (lf 6510321741) (lf 6510321741)) (lf 3162407))) (node (node (node (lf 9740205152083120300038) (lf 3539291) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 7046832169) (lf 11275075624) (lf 7046832169) (lf 7046832169)) (node (lf 57730333810761) (lf 14227767368) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407277777123) (lf 8781397857995132813332) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 12013707411) (lf 774704900767711243) (lf 12013707411) (lf 12013707411)) (node (lf 3288719399) (lf 963864884700430380) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 1026937269984690260) (lf 16040730831) (lf 16040730831)) (node (lf 7315742765) (lf 7969786164642314584102) (lf 7315742765) (lf 7315742765))) (node (node (lf 981886983952621714) (lf 6863008536317934354460) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11437512784544503578662) (lf 8043744285419708792884) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804653084887) (lf 5682227753418909384712) (lf 135804653084887) (lf 135804653084887)) (node (lf 210014640652382) (lf 8781623065464292442182) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1351717) (lf 10469965852) (lf 1351717) (lf 1351717)) (node (lf 5033746499) (lf 981884780768084022) (lf 5033746499) (lf 5033746499)) (node (lf 122610245099679) (lf 8781587002582412951560) (lf 122610245099679) (lf 122610245099679)) (lf 3244337))) (node (node (node (lf 94568470151309) (lf 3539301) (lf 94568470151309) (lf 94568470151309)) (node (lf 1044928033423917192) (lf 8412526040109193527340) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 120410416455883) (lf 786504) (lf 120410416455883) (lf 120410416455883)) (node (lf 9076870068535266394310) (lf 7969732114849716273178) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 117108525670547) (lf 14630469643) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 8634103141776224976940) (lf 12819226791) (lf 12819226791)) (node (lf 14027440332) (lf 119861129461846) (lf 14027440332) (lf 14027440332)) (node (lf 131407344681134) (lf 8781695105466144456742) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 87971467575436) (lf 837755300651417628) (lf 87971467575436) (lf 87971467575436)) (node (lf 1405189058061565992) (lf 8634103146174271488052) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 66526426882133) (lf 7231844327605877866504) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227913) (lf 8781650096957661364312) (lf 3227913) (lf 3227913))) (node (node (lf 99517413531813) (lf 98967321215016) (lf 99517413531813) (lf 99517413531813)) (node (lf 46734143692805) (lf 1053942376416755766) (lf 46734143692805) (lf 46734143692805)) (node (lf 12986944727638820388896) (lf 7674512144379207122956) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3391803))) (node (node (node (lf 1433745) (lf 3285391) (lf 1433745) (lf 1433745)) (node (lf 129205167055019) (lf 837764093523214380) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132727140427) (lf 116561923440716) (lf 51132727140427) (lf 51132727140427)) (node (lf 66527500509225) (lf 8781623044573571514400) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1319061) (lf 7895963154052764991516) (lf 1319061) (lf 1319061)) (node (lf 11879686289) (lf 100067638165556) (lf 11879686289) (lf 11879686289)) (node (lf 14430134467) (lf 1035947767908532314) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 8560262124484747264048) (lf 1859763) (lf 1859763))) (node (node (lf 14966579355) (lf 8633995046589074866204) (lf 14966579355) (lf 14966579355)) (node (lf 104466155454618) (lf 918834384642572342) (lf 104466155454618) (lf 104466155454618)) (node (lf 12765570287955625000986) (lf 7453232278088559411208) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3244315)) (node (node (lf 96218610196643) (lf 954855485617012776) (lf 96218610196643) (lf 96218610196643)) (node (lf 56630151028807) (lf 918836586618650682) (lf 56630151028807) (lf 56630151028807)) (node (lf 1876069) (lf 7969732107153134878732) (lf 1876069) (lf 1876069)) (lf 3424585))))) (node (node (node (node (node (lf 548869) (lf 3342667) (lf 548869) (lf 548869)) (node (lf 127005875314855) (lf 1053934678895558696) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821735768226848774) (lf 117660227125306) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 59930430971973) (lf 7969786150348663422988) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 113261375897744) (lf 3391859) (lf 113261375897744) (lf 113261375897744)) (node (lf 1053944578930204834) (lf 8412553061706957799468) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 100344827939109294114947140) (lf 981896875395989580) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108608659625) (lf 8191102056431446442020) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1777801) (lf 8633832917002489233436) (lf 1777801) (lf 1777801)) (node (lf 3959857203) (lf 837768493180338228) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 8634103167064992415834) (lf 1744981) (lf 1744981)) (node (lf 958549) (lf 7674737351848366751806) (lf 958549) (lf 958549))) (node (node (lf 53328528793629) (lf 954848889352650780) (lf 53328528793629) (lf 53328528793629)) (node (lf 4094124077) (lf 1026920777310076982) (lf 4094124077) (lf 4094124077)) (node (lf 120410684874907) (lf 7674611221371986198536) (lf 120410684874907) (lf 120410684874907)) (lf 3391773))) (node (node (node (lf 4630618117) (lf 3490133) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128487) (lf 963862685677174824) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874311) (lf 112156629106760) (lf 57729796874311) (lf 57729796874311)) (node (lf 127558718357668) (lf 6125012668180596998164) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 10805715081) (lf 3473789) (lf 10805715081) (lf 10805715081)) (node (lf 97318390292645) (lf 112161729380396) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 13691191372) (lf 6376005711) (lf 6376005711)) (node (lf 131407411962059) (lf 7969930278730879074340) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 102814874558611) (lf 6715425576528734748700) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094074901) (lf 918833286473154612) (lf 4094074901) (lf 4094074901)) (node (lf 118761551593620) (lf 126459138850916) (lf 118761551593620) (lf 118761551593620)) (node (lf 135805122822326) (lf 8560262135479863541828) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 2886000675) (lf 1026906483659112476) (lf 2886000675) (lf 2886000675)) (node (lf 12819292335) (lf 8412670160794827784246) (lf 12819292335) (lf 12819292335)) (node (lf 105180088500219139439820828) (lf 8191237149027105013768) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 3326247))) (node (node (node (lf 352267) (lf 3342687) (lf 352267) (lf 352267)) (node (lf 128104447402149) (lf 126455112319016) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527523827993837576) (lf 1035945568885194824) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 131407277777063) (lf 8560226080294565445652) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 12013756563) (lf 12080021511) (lf 12013756563) (lf 12013756563)) (node (lf 7449468971) (lf 981879283209945132) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 8634103163766457532500) (lf 16040714439) (lf 16040714439)) (node (lf 1957999) (lf 7969885243834116915238) (lf 1957999) (lf 1957999))) (node (node (lf 15944730714125) (lf 8043600157037493141532) (lf 15944730714125) (lf 15944730714125)) (node (lf 135802505322663) (lf 963869284357554228) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976631495) (lf 7674476113383164837896) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195139) (lf 8560226109981379395658) (lf 3195139) (lf 3195139))) (node (node (lf 55528894275589) (lf 7895981175048344272936) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235326147) (lf 1026920777310273590) (lf 15235326147) (lf 15235326147)) (node (lf 122609909481630) (lf 8781695088973470040072) (lf 122609909481630) (lf 122609909481630)) (lf 3424565))) (node (node (node (lf 253969) (lf 3228009) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 6863008545114027376684) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410416439491) (lf 125352379449416) (lf 120410416439491) (lf 120410416439491)) (node (lf 9076870067985174806694) (lf 7969732118148251156512) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117110136348821) (lf 125352379449351) (lf 117110136348821) (lf 117110136348821)) (node (lf 11215841098488869093392) (lf 1035922480349102124) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728595) (lf 14362083414) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 8191291210914331230250) (lf 974947) (lf 974947))) (node (node (lf 4228128799) (lf 85768350007324) (lf 4228128799) (lf 4228128799)) (node (lf 34638576050203) (lf 128654940913716) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769429) (lf 6125057697579801018376) (lf 66526963769429) (lf 66526963769429)) (lf 3244301)) (node (node (lf 1026915284316102818) (lf 8633895973994342301736) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 117111747289283) (lf 1026922976333332538) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181459523) (lf 6125012663782550487052) (lf 7181459523) (lf 7181459523)) (lf 3244351)))) (node (node (node (node (lf 548899) (lf 3457357) (lf 548899) (lf 548899)) (node (lf 819750800968704162) (lf 918826689403387944) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 127008023044291) (lf 1026922976333529146) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076773038304280612) (lf 7453376395475658784780) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 3288473613) (lf 3375481) (lf 3288473613) (lf 3288473613)) (node (lf 33538393350187) (lf 918828887084433452) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912724082885) (lf 1026932871938179148) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108541542568) (lf 7969786163542802956324) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 14563942537) (lf 6715389547731715719196) (lf 14563942537) (lf 14563942537)) (node (lf 12148170915) (lf 918833285130944564) (lf 12148170915) (lf 12148170915)) (node (lf 102762974726248130400632900) (lf 126458467762266) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147495) (lf 8191291221909447508030) (lf 8121147495) (lf 8121147495))) (node (node (lf 1297089471455674384) (lf 116558702215196) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 4094009373) (lf 100063611781174) (lf 4094009373) (lf 4094009373)) (node (lf 120410617757850) (lf 7674638242969750470664) (lf 120410617757850) (lf 120410617757850)) (lf 3211553))) (node (node (node (lf 319495) (lf 3424599) (lf 319495) (lf 319495)) (node (lf 3288670245) (lf 981877084186689576) (lf 3288670245) (lf 3288670245)) (node (lf 57729259986953) (lf 13690830920) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273252903) (lf 6125039689778361270292) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14027071633) (lf 3383707) (lf 14027071633) (lf 14027071633)) (node (lf 792728653582860428) (lf 954857685445673004) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 8634040113371674230868) (lf 7449731147) (lf 7449731147)) (node (lf 130857656139978) (lf 8191327236412815376420) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 120407194820755) (lf 7822230220953321111580) (lf 120407194820755) (lf 120407194820755)) (node (lf 99517816152213) (lf 7896161325630509187124) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151174) (lf 128658296356966) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13872496543863466164312) (lf 8560199086184591867974) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15235063971) (lf 85769960816668) (lf 15235063971) (lf 15235063971)) (node (lf 1564849) (lf 954863184614424630) (lf 1564849) (lf 1564849)) (node (lf 6510338135) (lf 8191246156226359771144) (lf 6510338135) (lf 6510338135)) (lf 3260715))) (node (node (node (lf 80999653353768227677749252) (lf 3490145) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318121808009) (lf 6862999537914772619308) (lf 97318121808009) (lf 97318121808009)) (node (lf 58829979623499) (lf 119853210615880) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407143526599) (lf 8560289130689348747284) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 46732801187861) (lf 112155286896647) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 119858310889516) (lf 11879702699) (lf 11879702699)) (node (lf 53331750412361) (lf 126458065109076) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449927727) (lf 8191291208715307974694) (lf 7449927727) (lf 7449927727))) (node (node (lf 85837127663781805736280084) (lf 819740902141902876) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 3691421737) (lf 119858847760436) (lf 3691421737) (lf 3691421737)) (node (lf 14967038151) (lf 7231790284410349322248) (lf 14967038151) (lf 14967038151)) (node (lf 3293443) (lf 8781695125257353756746) (lf 3293443) (lf 3293443))) (node (node (lf 88255274414891845003001860) (lf 774711502937882664) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161633475) (lf 8486529194683838267446) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018337) (lf 6124985642184786214924) (lf 53332690018337) (lf 53332690018337)) (lf 3359031))) (node (node (node (lf 385035) (lf 3391851) (lf 385035) (lf 385035)) (node (lf 90068884532267569981440010) (lf 7896026213243641315372) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981897982156300482) (lf 15704342600) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 57731273498665) (lf 7674737335355692335136) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1761427) (lf 983051) (lf 1761427) (lf 1761427)) (node (lf 1369121227842846736) (lf 6863008549512073887796) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 6107619411) (lf 1026938370838528086) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 8781623050071129653290) (lf 811059) (lf 811059))) (node (node (lf 6375858207) (lf 10469572636) (lf 6375858207) (lf 6375858207)) (node (lf 11584834534455803985946) (lf 7527109351664846848054) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14564376788) (lf 8191093033839028895752) (lf 14564376788) (lf 14564376788)) (lf 3244303)) (node (node (lf 1368103) (lf 7527109343968265453608) (lf 1368103) (lf 1368103)) (node (lf 116561924366530) (lf 7822338323837052616762) (lf 116561924366530) (lf 116561924366530)) (node (lf 15369789635) (lf 6125039685380314759180) (lf 15369789635) (lf 15369789635)) (lf 3227973)))) (node (node (node (node (lf 1597603) (lf 3211601) (lf 1597603) (lf 1597603)) (node (lf 1035927981531652258) (lf 918826691014000680) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 126458200121538) (lf 1026922977675739194) (lf 126458200121538) (lf 126458200121538)) (node (lf 128108474425541) (lf 8191291194421656813580) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 5435957257) (lf 3473785) (lf 5435957257) (lf 5435957257)) (node (lf 26941055082509) (lf 1026915279751938092) (lf 26941055082509) (lf 26941055082509)) (node (lf 114362968260804) (lf 8634103159368411021388) (lf 114362968260804) (lf 114362968260804)) (node (lf 61030211084331) (lf 7969876235535350530084) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 32437539397651) (lf 7822194192156302082076) (lf 32437539397651) (lf 32437539397651)) (node (lf 12282388627) (lf 98962489540660) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400518164) (lf 14630715482) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974935) (lf 8781695118660283990078) (lf 974935) (lf 974935))) (node (node (lf 1319071) (lf 8412679153700431380508) (lf 1319071) (lf 1319071)) (node (lf 4228341807) (lf 918834385984782390) (lf 4228341807) (lf 4228341807)) (node (lf 6241869901) (lf 7305766411889671651336) (lf 6241869901) (lf 6241869901)) (lf 3326241))) (node (node (node (lf 9740205138888510980100) (lf 3440987) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7046766629) (lf 1026913080728879144) (lf 7046766629) (lf 7046766629)) (node (lf 57730333745221) (lf 116554675683400) (lf 57730333745221) (lf 57730333745221)) (node (lf 108203214782563847118798918) (lf 7969732111551181389844) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1812111379) (lf 3506559) (lf 1812111379) (lf 1812111379)) (node (lf 96768634421388) (lf 116559775957036) (lf 96768634421388) (lf 96768634421388)) (node (lf 14027448523) (lf 8634058127770183745620) (lf 14027448523) (lf 14027448523)) (node (lf 1071985919098699946) (lf 8781695104366632828964) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 981871590655615122) (lf 8486313007608072929308) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12148048020) (lf 8486457135990288580660) (lf 12148048020) (lf 12148048020)) (node (lf 119311441748167) (lf 936825696159399948) (lf 119311441748167) (lf 119311441748167)) (node (lf 761917) (lf 8781587036667273412678) (lf 761917) (lf 761917))) (node (node (lf 12013887651) (lf 126454307012636) (lf 12013887651) (lf 12013887651)) (node (lf 1597507) (lf 8486466144289054965814) (lf 1597507) (lf 1597507)) (node (lf 6376087639) (lf 7969930263337716285448) (lf 6376087639) (lf 6376087639)) (lf 3522861))) (node (node (node (lf 112710479126669) (lf 3424613) (lf 112710479126669) (lf 112710479126669)) (node (lf 792726454291169416) (lf 7896017206044386557996) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 99740291233317385855918090) (lf 125351037239368) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 135805726941351) (lf 7305631313796454940698) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 12147925139) (lf 589835) (lf 12147925139) (lf 12147925139)) (node (lf 11745452199) (lf 1053936877919010860) (lf 11745452199) (lf 11745452199)) (node (lf 101553310987325458780586000) (lf 14228062292) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 131407344877774) (lf 8560262118987189125158) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 86322065875085) (lf 8412553052910864777244) (lf 86322065875085) (lf 86322065875085)) (node (lf 171527438237736) (lf 12080382004) (lf 171527438237736) (lf 171527438237736)) (node (lf 1777753) (lf 7305604282303086018568) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 8560289163674697580624) (lf 3514795) (lf 3514795))) (node (node (lf 99517413499043) (lf 7896017203845363302440) (lf 99517413499043) (lf 99517413499043)) (node (lf 46734412161093) (lf 126456051843126) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 7231790286609372577804) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3277113))) (node (node (node (lf 647215) (lf 3195245) (lf 647215) (lf 647215)) (node (lf 129204227498147) (lf 8633895976193365557292) (lf 129204227498147) (lf 129204227498147)) (node (lf 1053962173398212802) (lf 954875277631717452) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66527500738633) (lf 8560226086891635212320) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 12282224787) (lf 756690504137375772) (lf 12282224787) (lf 12282224787)) (node (lf 11879702697) (lf 7896026217641687826484) (lf 11879702697) (lf 11879702697)) (node (lf 14295916739) (lf 128657222615126) (lf 14295916739) (lf 14295916739)) (node (lf 2023635) (lf 8560181059691454447664) (lf 2023635) (lf 2023635))) (node (node (lf 14966595743) (lf 8043699236229295472668) (lf 14966595743) (lf 14966595743)) (node (lf 105015911211163) (lf 8412553067204515938358) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909840411) (lf 6494001586253917896712) (lf 52232909840411) (lf 52232909840411)) (lf 3195157)) (node (node (lf 88859811120682653817520134) (lf 102265856147496) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 8486421110491804434490) (lf 1630279) (lf 1630279)) (node (lf 15504007331) (lf 7969714092754625363980) (lf 15504007331) (lf 15504007331)) (lf 3260743)))) (node (node (node (node (lf 2483101701) (lf 3375445) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 8412670153098246389800) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964805) (lf 12483231802) (lf 48933166964805) (lf 48933166964805)) (node (lf 127558718603460) (lf 8560262104693537964044) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 9731940489) (lf 3375485) (lf 9731940489) (lf 9731940489)) (node (lf 90673421184014633310388236) (lf 7822338316140471222316) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114362968211596) (lf 126457528238156) (lf 114362968211596) (lf 114362968211596)) (node (lf 61030076604459) (lf 8560181053094384680996) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 85232590831888008332066826) (lf 8412490002516081475612) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1482805) (lf 98964100153396) (lf 1482805) (lf 1482805)) (node (lf 118761551708356) (lf 126451891093600) (lf 118761551708356) (lf 118761551708356)) (node (lf 7986667575) (lf 7674755369545411149892) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319057) (lf 981870487116922908) (lf 1319057) (lf 1319057)) (node (lf 11732412989545260630046) (lf 918834387595395126) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510321693) (lf 7305793433487435923464) (lf 6510321693) (lf 6510321693)) (lf 3211559))) (node (node (node (lf 11342585993) (lf 3178845) (lf 11342585993) (lf 11342585993)) (node (lf 57727649128457) (lf 92367030583336) (lf 57727649128457) (lf 57727649128457)) (node (lf 48933703852041) (lf 116556286296136) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108608643271) (lf 7969876226739257507860) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14161191059) (lf 11274616839) (lf 14161191059) (lf 14161191059)) (node (lf 4228259887) (lf 8412679162496524402732) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 1035944469373648980) (lf 13893198023) (lf 13893198023)) (node (lf 7315693645) (lf 8560081975002093977638) (lf 7315693645) (lf 7315693645))) (node (node (lf 1286173) (lf 819740898920677404) (lf 1286173) (lf 1286173)) (node (lf 105015642841255) (lf 963869282746941492) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967054551) (lf 5903588682303826657288) (lf 14967054551) (lf 14967054551)) (node (lf 210014640652350) (lf 8560289158177139441734) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 29140078370853) (lf 6641602578033813061672) (lf 29140078370853) (lf 29140078370853)) (node (lf 6644359235) (lf 8412697182392592056374) (lf 6644359235) (lf 6644359235)) (node (lf 122610177982670) (lf 8191327221019652587528) (lf 122610177982670) (lf 122610177982670)) (lf 3309873))) (node (node (node (lf 112160656195725) (lf 3359079) (lf 112160656195725) (lf 112160656195725)) (node (lf 1044931881915957384) (lf 8486313016404165951532) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 129206509478091) (lf 8053850184) (lf 129206509478091) (lf 129206509478091)) (node (lf 9076870068535266394278) (lf 8191327230915257237530) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 117110136283283) (lf 8053850119) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452263) (lf 125355869110316) (lf 16040452263) (lf 16040452263)) (node (lf 114912791199888) (lf 981902374564741206) (lf 114912791199888) (lf 114912791199888)) (node (lf 131407076245678) (lf 7969786166841337839658) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 86321998758028) (lf 918820090991411228) (lf 86321998758028) (lf 86321998758028)) (node (lf 171531867439144) (lf 125356405981236) (lf 171531867439144) (lf 171531867439144)) (node (lf 53332287348809) (lf 7305631303900850290696) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260681) (lf 8781695132953935151192) (lf 3260681) (lf 3260681))) (node (node (lf 125905692598437) (lf 810740299956912168) (lf 125905692598437) (lf 125905692598437)) (node (lf 55530236715013) (lf 12214796342) (lf 55530236715013) (lf 55530236715013)) (node (lf 1859683) (lf 7969660049559096819724) (lf 1859683) (lf 1859683)) (lf 3440955))) (node (node (node (lf 1695889) (lf 3309935) (lf 1695889) (lf 1695889)) (node (lf 129205167022243) (lf 7527109346167288709164) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388921869) (lf 954875279242330188) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282128667113555558440) (lf 8560289137286418513952) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1220745) (lf 8043537106642709839900) (lf 1220745) (lf 1220745)) (node (lf 11879653521) (lf 819754096281436212) (lf 11879653521) (lf 11879653521)) (node (lf 14430134419) (lf 1053962166686449754) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 8781623053369664536624) (lf 1728691) (lf 1728691))) (node (node (lf 1564831) (lf 112160655638556) (lf 1564831) (lf 1564831)) (node (lf 104466155389082) (lf 954863182198407222) (lf 104466155389082) (lf 104466155389082)) (node (lf 12765570287955624935450) (lf 7674593206973476683784) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3277083)) (node (node (lf 100616656707747) (lf 963862685005971496) (lf 100616656707747) (lf 100616656707747)) (node (lf 56630687899719) (lf 8043735281518988918842) (lf 56630687899719) (lf 56630687899719)) (node (lf 59930430972003) (lf 8191093036038052151308) (lf 59930430972003) (lf 59930430972003)) (lf 3457353))))) (node (node (node (node (node (lf 286731) (lf 3375437) (lf 286731) (lf 286731)) (node (lf 127005338427555) (lf 11274879016) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821735768159698950) (lf 963872582892437562) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731139018789) (lf 7674728317161321299980) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1187857) (lf 3424627) (lf 1187857) (lf 1187857)) (node (lf 1053944579064422562) (lf 8633913990591875072044) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 100344827939109294114947084) (lf 8634058123372137234508) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638249700) (lf 8560036937906308562980) (lf 15638249700) (lf 15638249700))) (node (node (lf 10805747849) (lf 92369446043676) (lf 10805747849) (lf 10805747849)) (node (lf 3959873587) (lf 8486340042399976734772) (lf 3959873587) (lf 3959873587)) (node (lf 46734814781461) (lf 125358956118106) (lf 46734814781461) (lf 46734814781461)) (node (lf 958517) (lf 7969885257028256448574) (lf 958517) (lf 958517))) (node (node (lf 53328528777233) (lf 8412670146501176623132) (lf 53328528777233) (lf 53328528777233)) (node (lf 4094124061) (lf 1035927976699035702) (lf 4094124061) (lf 4094124061)) (node (lf 122060489244874) (lf 8560054936911655288840) (lf 122060489244874) (lf 122060489244874)) (lf 3490077))) (node (node (node (lf 2483200005) (lf 3539285) (lf 2483200005) (lf 2483200005)) (node (lf 2751782921) (lf 8412679160297501147176) (lf 2751782921) (lf 2751782921)) (node (lf 44535120453641) (lf 1026932871938015304) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 7231817312605183361044) (lf 1892455) (lf 1892455))) (node (node (lf 11879456905) (lf 3506557) (lf 11879456905) (lf 11879456905)) (node (lf 97318390292621) (lf 918828890037256236) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 8043744303011894837332) (lf 7449747535) (lf 7449747535)) (node (lf 131407411962027) (lf 8191291207615796346916) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 120407060603027) (lf 6862999529118679597084) (lf 120407060603027) (lf 120407060603027)) (node (lf 3557072917) (lf 8633995059783214399540) (lf 3557072917) (lf 3557072917)) (node (lf 1761367) (lf 128658162139236) (lf 1761367) (lf 1761367)) (node (lf 8121147497) (lf 8781623064364780814404) (lf 8121147497) (lf 8121147497))) (node (node (lf 11208532131) (lf 1035913683048071196) (lf 11208532131) (lf 11208532131)) (node (lf 12819292319) (lf 8486457137089800208438) (lf 12819292319) (lf 12819292319)) (node (lf 1826911) (lf 8560172030501967134728) (lf 1826911) (lf 1826911)) (lf 3162411))) (node (node (node (lf 614411) (lf 3375457) (lf 614411) (lf 614411)) (node (lf 97318121824393) (lf 128654135607336) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527527676485877768) (lf 1053959967663112264) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 135805324288199) (lf 8191327227616722354196) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 14161240211) (lf 12080021515) (lf 14161240211) (lf 14161240211)) (node (lf 4228243495) (lf 8412697176895033917484) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 125358553464916) (lf 16040845519) (lf 16040845519)) (node (lf 7449960551) (lf 8560181054193896308774) (lf 7449960551) (lf 7449960551))) (node (node (lf 51129237069845) (lf 819740900531290140) (lf 51129237069845) (lf 51129237069845)) (node (lf 16577454263) (lf 981883681256456244) (lf 16577454263) (lf 16577454263)) (node (lf 14967038163) (lf 8559919828922833928200) (lf 14967038163) (lf 14967038163)) (node (lf 3227907) (lf 8781587038866296668234) (lf 3227907) (lf 3227907))) (node (node (lf 88253503491431971867082756) (lf 774711501327269928) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624729795) (lf 1053942375477149750) (lf 13624729795) (lf 13624729795)) (node (lf 1004422578034032798) (lf 5682263784414951669772) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3473717))) (node (node (node (lf 385041) (lf 3309929) (lf 385041) (lf 385041)) (node (lf 90067113590792198824411146) (lf 819749695013699628) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206509461699) (lf 1053968763756265544) (lf 129206509461699) (lf 129206509461699)) (node (lf 1908841) (lf 8191093047033168429088) (lf 1908841) (lf 1908841))) (node (node (lf 954862087519248530) (lf 125352379449355) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1369121227842879528) (lf 128654404042796) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 5839167571) (lf 117655798022230) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 8560226092389193351210) (lf 974931) (lf 974931))) (node (node (lf 6375612447) (lf 1026906483658915868) (lf 6375612447) (lf 6375612447)) (node (lf 32439015923739) (lf 1053941276905127988) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426865737) (lf 7305649318299359805448) (lf 66526426865737) (lf 66526426865737)) (lf 3260685)) (node (node (lf 1026919682362613922) (lf 100066832859176) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 125907840311491) (lf 1053944574500208698) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181459491) (lf 7231817308207136849932) (lf 7181459491) (lf 7181459491)) (lf 3277119)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583082487970) (lf 8412634124301227360296) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 127008023109831) (lf 12483035194) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678058756990325784612) (lf 7674737324360576057356) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 5435957261) (lf 3408249) (lf 5435957261) (lf 5435957261)) (node (lf 26941055131661) (lf 954857684640268332) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 1053954470105055308) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638249640) (lf 8560081973902582349860) (lf 15638249640) (lf 15638249640))) (node (node (lf 118757994430600) (lf 6862963500321660567580) (lf 118757994430600) (lf 118757994430600)) (node (lf 12148170899) (lf 954862082686779444) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632852) (lf 1035947769116541018) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147479) (lf 8560226103384309628990) (lf 8121147479) (lf 8121147479))) (node (node (lf 1297089471455658000) (lf 954848890963263516) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 1564735) (lf 7822338321638029361206) (lf 1564735) (lf 1564735)) (node (lf 999919527894007962) (lf 7969786148149640167432) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244321))) (node (node (node (lf 581639) (lf 3490135) (lf 581639) (lf 581639)) (node (lf 26940786647049) (lf 8412697174696010661928) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933703852101) (lf 112158239719496) (lf 48933703852101) (lf 48933703852101)) (node (lf 56631493189671) (lf 7231844334202947633172) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 14027202705) (lf 3408255) (lf 14027202705) (lf 14027202705)) (node (lf 96768634470564) (lf 8412670155297269645356) (lf 96768634470564) (lf 96768634470564)) (node (lf 6375989319) (lf 117661971955796) (lf 6375989319) (lf 6375989319)) (node (lf 130857656139946) (lf 8560262117887677497380) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 120409073901723) (lf 7896017197248293535772) (lf 120409073901723) (lf 120409073901723)) (node (lf 12148162724) (lf 8043735278220454035508) (lf 12148162724) (lf 12148162724)) (node (lf 12618104422856315822162) (lf 15436021862) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 958573) (lf 7969930297422576746566) (lf 958573) (lf 958573))) (node (node (lf 11476983971) (lf 8634103132980131954716) (lf 11476983971) (lf 11476983971)) (node (lf 1564833) (lf 8043744286519220420662) (lf 1564833) (lf 1564833)) (node (lf 53332690001951) (lf 8560181037701221892104) (lf 53332690001951) (lf 53332690001951)) (lf 3309867))) (node (node (node (lf 81000833945388945089052676) (lf 3514795) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 128104984289445) (lf 810742495758942252) (lf 128104984289445) (lf 128104984289445)) (node (lf 58829979639883) (lf 1026940568519524424) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407143526567) (lf 8781695095570539806740) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10182836931262867980292) (lf 6443040775) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11879702695) (lf 981879284820557868) (lf 11879702695) (lf 11879702695)) (node (lf 53331750395977) (lf 1035944470581657684) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503516619794991923246) (lf 8560226090190170095654) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 85837127663780156267462668) (lf 7822257242551085383708) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8120623157) (lf 981883682867068980) (lf 8120623157) (lf 8120623157)) (node (lf 16577716439) (lf 7305577260705321746440) (lf 16577716439) (lf 16577716439)) (node (lf 3318163) (lf 8191327260602071187536) (lf 3318163) (lf 3318163))) (node (node (lf 95119098552483) (lf 6862999535715749363752) (lf 95119098552483) (lf 95119098552483)) (node (lf 15235375299) (lf 8634103147273783115830) (lf 15235375299) (lf 15235375299)) (node (lf 53332689952801) (lf 6272559594774731063308) (lf 53332689952801) (lf 53332689952801)) (lf 3178809))) (node (node (node (lf 385031) (lf 3441003) (lf 385031) (lf 385031)) (node (lf 102816082665643) (lf 8043600165833586163756) (lf 102816082665643) (lf 102816082665643)) (node (lf 1053955576194228418) (lf 128650914381896) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 66527500755017) (lf 7969885240535582031904) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1499295) (lf 6346436651858344083484) (lf 1499295) (lf 1499295)) (node (lf 1369121227708629008) (lf 819754093060210740) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 5839151123) (lf 8634112172065223917654) (lf 5839151123) (lf 5839151123)) (node (lf 679987) (lf 8781695107665167712298) (lf 679987) (lf 679987))) (node (node (lf 10551960982613844549658) (lf 85769960620060) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 11584825526706189451290) (lf 7822257256844736544822) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1794139) (lf 8560027915313891016712) (lf 1794139) (lf 1794139)) (lf 3260687)) (node (node (lf 56628540153895) (lf 837761896110571560) (lf 56628540153895) (lf 56628540153895)) (node (lf 125358017388738) (lf 8043699252721969889338) (lf 125358017388738) (lf 125358017388738)) (node (lf 15369789603) (lf 7231844329804901122060) (lf 15369789603) (lf 15369789603)) (lf 3162439)))) (node (node (node (node (lf 13020446866) (lf 3244369) (lf 13020446866) (lf 13020446866)) (node (lf 1384489) (lf 7896161319033439420456) (lf 1384489) (lf 1384489)) (node (lf 126458200178887) (lf 126456320278586) (lf 126458200178887) (lf 126458200178887)) (node (lf 128108474425509) (lf 8560226075896518934540) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 3288604689) (lf 3506553) (lf 3288604689) (lf 3288604689)) (node (lf 33538393350157) (lf 1053936877918814252) (lf 33538393350157) (lf 33538393350157)) (node (lf 936861435992506508) (lf 125358016593996) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 59930565173323) (lf 8191237164420267802660) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 50031738724379) (lf 7895981168451274506268) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550824099) (lf 1026919677798449204) (lf 12550824099) (lf 12550824099)) (node (lf 119311307530437) (lf 15301640288) (lf 119311307530437) (lf 119311307530437)) (node (lf 974903) (lf 7674737355146901635140) (lf 974903) (lf 974903))) (node (node (lf 10805813393) (lf 8634040082585348653084) (lf 10805813393) (lf 10805813393)) (node (lf 4228341791) (lf 8486421108292781178934) (lf 4228341791) (lf 4228341791)) (node (lf 6241869853) (lf 7674701293364533772296) (lf 6241869853) (lf 6241869853)) (lf 3195173))) (node (node (node (lf 79791760605864921497911300) (lf 3473755) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112224777) (lf 1035920280117837864) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166948361) (lf 1026937269984591944) (lf 48933166948361) (lf 48933166948361)) (node (lf 108203214782563847118798886) (lf 8560027921910960783380) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1220755) (lf 3539327) (lf 1220755) (lf 1220755)) (node (lf 1433647) (lf 954857687056285740) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 119860995244116) (lf 14027448519) (lf 14027448519)) (node (lf 7315742821) (lf 7969759143044550311974) (lf 7315742821) (lf 7315742821))) (node (node (lf 981886983952629915) (lf 98966515908636) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1499191) (lf 116560312827956) (lf 1499191) (lf 1499191)) (node (lf 14564384979) (lf 1071971068376105040) (lf 14564384979) (lf 14564384979)) (node (lf 1711431637323710524) (lf 8191327255104513048646) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 15235113123) (lf 128653330300956) (lf 15235113123) (lf 15235113123)) (node (lf 4765294659) (lf 117659958689846) (lf 4765294659) (lf 4765294659)) (node (lf 105784551419033653416149022) (lf 8191291192222633558024) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178801))) (node (node (node (lf 112711552868493) (lf 3457381) (lf 112711552868493) (lf 112711552868493)) (node (lf 1044931881915957412) (lf 8043591158634331406380) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 99740291233317385788735498) (lf 126450683084872) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407143297191) (lf 7969714100451206758426) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14295408787) (lf 13690830855) (lf 14295408787) (lf 14295408787)) (node (lf 12819226795) (lf 11543511084) (lf 12819226795) (lf 12819226795)) (node (lf 12396576851988690042896) (lf 981902372954128470) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 131407344877742) (lf 8781623047872106397734) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 88521223348365) (lf 8633913981795782049820) (lf 88521223348365) (lf 88521223348365)) (node (lf 1405189058061565992) (lf 98964100350004) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 53332287348821) (lf 7674539163777948139528) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178761) (lf 8781695128555888640080) (lf 3178761) (lf 3178761))) (node (node (lf 125905692565667) (lf 810740298346299432) (lf 125905692565667) (lf 125905692565667)) (node (lf 55530505183301) (lf 1035927977907241014) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944728738600517664) (lf 7305577262904345001996) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3309881))) (node (node (node (lf 81605370723245044590002182) (lf 3162479) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129205167038635) (lf 100067101294636) (lf 129205167038635) (lf 129205167038635)) (node (lf 1679437) (lf 8412670172889455689804) (lf 1679437) (lf 1679437)) (node (lf 66527500738601) (lf 8191327234213792120864) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14429905043) (lf 7527028272577902870556) (lf 14429905043) (lf 14429905043)) (node (lf 11879686313) (lf 819754094670823476) (lf 11879686313) (lf 11879686313)) (node (lf 14295916691) (lf 1053959968602800214) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 8191291214212866113584) (lf 2023603) (lf 2023603))) (node (node (lf 1302683) (lf 918820092333621276) (lf 1302683) (lf 1302683)) (node (lf 102816351084699) (lf 8633913996089433210934) (lf 102816351084699) (lf 102816351084699)) (node (lf 50033349713947) (lf 7231871349203642138632) (lf 50033349713947) (lf 50033349713947)) (lf 3162395)) (node (node (lf 88859811120685952419553286) (lf 837761897721184296) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56629748359235) (lf 8633995063081749282874) (lf 56629748359235) (lf 56629748359235)) (node (lf 15772442819) (lf 7231862344203410636812) (lf 15772442819) (lf 15772442819)) (lf 3293511)))) (node (node (node (node (lf 4630585349) (lf 3391829) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241189) (lf 116559507521576) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259987013) (lf 954875276826345544) (lf 57729259987013) (lf 57729259987013)) (node (lf 127558718603428) (lf 8781623033578455236620) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 10805715085) (lf 3391869) (lf 10805715085) (lf 10805715085)) (node (lf 90673421238059478307651596) (lf 918828888426643500) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1695823) (lf 1035940072535146572) (lf 1695823) (lf 1695823)) (node (lf 13355938164705535475786) (lf 7674755351953225105444) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 85232590957989897410068490) (lf 8633850931400998748188) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4094074931) (lf 7822338320538517733428) (lf 4094074931) (lf 4094074931)) (node (lf 118761551708308) (lf 15704342624) (lf 118761551708308) (lf 118761551708308)) (node (lf 16577781975) (lf 7969930296323065118788) (lf 16577781975) (lf 16577781975))) (node (node (lf 1335331) (lf 8634058096983858167836) (lf 1335331) (lf 1335331)) (node (lf 12819325111) (lf 7896161326730020814902) (lf 12819325111) (lf 12819325111)) (node (lf 6241820749) (lf 7453367386077380771848) (lf 6241820749) (lf 6241820749)) (lf 3227943))) (node (node (node (lf 11275468937) (lf 3244383) (lf 11275468937) (lf 11275468937)) (node (lf 7046766601) (lf 125355600674856) (lf 7046766601) (lf 7046766601)) (node (lf 57729796874249) (lf 981902372551442504) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608643239) (lf 7674755343157132083220) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1269907) (lf 11274616843) (lf 1269907) (lf 1269907)) (node (lf 7449485359) (lf 8634040091381441675308) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 1053958868151566420) (lf 14966972619) (lf 14966972619)) (node (lf 7315693613) (lf 7305793449980110340134) (lf 7315693613) (lf 7315693613))) (node (node (lf 18143888236565) (lf 7527091322972686172188) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819292339) (lf 8412679166894570913844) (lf 12819292339) (lf 12819292339)) (node (lf 135804250415303) (lf 7231754255613330292744) (lf 135804250415303) (lf 135804250415303)) (node (lf 210014640521278) (lf 8781650087062056714310) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 55528357437477) (lf 6862963506918730334248) (lf 55528357437477) (lf 55528357437477)) (node (lf 13356277955) (lf 8634058111277509328950) (lf 13356277955) (lf 13356277955)) (node (lf 1004422578034032798) (lf 8560262102494514708488) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3326257))) (node (node (node (lf 112161729937549) (lf 3408231) (lf 112161729937549) (lf 112161729937549)) (node (lf 1044931881915941000) (lf 8633886968994110799916) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 120410282221763) (lf 1035953265466703944) (lf 120410282221763) (lf 120410282221763)) (node (lf 8781695141208057757862) (lf 8560262112390119358490) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 12147990677) (lf 8053850123) (lf 12147990677) (lf 12147990677)) (node (lf 16040583343) (lf 1026915281094344748) (lf 16040583343) (lf 16040583343)) (node (lf 114912791199888) (lf 1026938369496318038) (lf 114912791199888) (lf 114912791199888)) (node (lf 1076488969238724782) (lf 7674728333653995716650) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 87971467526284) (lf 954848888547246108) (lf 87971467526284) (lf 87971467526284)) (node (lf 171531867422760) (lf 1026919679140855860) (lf 171531867422760) (lf 171531867422760)) (node (lf 66526963769431) (lf 7674566185375712411656) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293449) (lf 8781695136252470034526) (lf 3293449) (lf 3293449))) (node (node (lf 125906229469349) (lf 7527091329569755938856) (lf 125906229469349) (lf 125906229469349)) (node (lf 55531042086981) (lf 954865381221662778) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 8191020978444014092300) (lf 6913040483) (lf 6913040483)) (lf 3473723))) (node (node (node (lf 1433759) (lf 3342703) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 7822257251347178405932) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 42336231399437) (lf 8043744298613848326220) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751456828358694338600) (lf 8781695102167609573408) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1777813) (lf 756690505747988508) (lf 1777813) (lf 1777813)) (node (lf 797232803100295312) (lf 837768491569725492) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698569923) (lf 14630518874) (lf 14698569923) (lf 14698569923)) (node (lf 135255098540210) (lf 8560289146082511536176) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1826975) (lf 918820093944234012) (lf 1826975) (lf 1826975)) (node (lf 102816283967642) (lf 963870381587365942) (lf 102816283967642) (lf 102816283967642)) (node (lf 12765561280206010400794) (lf 7969741112153366380552) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3293467)) (node (node (lf 127004935774371) (lf 92365419773992) (lf 127004935774371) (lf 127004935774371)) (node (lf 98530627489893313900199942) (lf 954865382027067450) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731139264581) (lf 8560027917512914272268) (lf 57731139264581) (lf 57731139264581)) (lf 3162443))))))
set_option maxRecDepth 524288 in
private def p44253 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ae2402c7e910091dde44c87768e9b003c3a687a2a1ef004c1f850f58172005a879c171010915de0d381e48ae315dc2b88f8a8fe7130c332476f805a1fca03bc76f00ed43c605790ef896e0212876c0af21d712e404250e984a600fa873c7ef0ead1d3e01580470e9e432a867c02b219d439614482e4a18b0eec8625061a0c201da871c2c1207943862d18f8aa1bf02bc86d50dd8fe2200644d8800a1b70b3404247f3867207e23b4c02b00ee1da444c8757006e000c820476d80ee1da43b6889911161d5c3f98035000a0ffa86cc34307512fde52286c7148d2fd65fb86c717e9435e1678084a1ab00ec83e818ca1a71a6c7c550d180320142867c22305da3f4481e50cb894200ac1dd90caa19b00ac865c4270801431e8638076a193204c26b50c78eda41ec01b47738ee601da862c69d08ad3eb62e78fac8e9300ac3a450c385160b92860c76900ed410682081f2910b228444286f0a17f00ac10e801d006542f61b2839ca17741ec3dd50b9877e104285bc5cf09b1418683081f68fcf21ec3f3504f80ee413c0c65059801e01dc82c87448f5f210c3d747ed91161fb285ac1e703520ac23fcc7e90ff11dfe421877ea1670aa4858c1a903c51dae3b580769f5b01dc26c8fad0ed142be83e8188a15b069c0f150ab805602240268035215341ec3b2426786ca099a853c59109da16a42bd47db91421f6a852c0a7007d428e3258416a1430284155805aa13f06640ac474d90861d3284ec2cf0419426e39b888f1142227a84cc1030aa51d563aa8824a12f0b3c8165095915e20ce4508832a1271b1432e4891912622423b8c77100ed4246417884f1169207e450881ea11f08141a5508d8e2a16b439f508b82f20ea2844c30707260daa82fc09f20bd22ae45688ab2035421e25d8084a10b131c2e15083813a016a3d3c8990f4d42060d2863103f141fe445879ea0fb1e3c83dc88b0eb541e63db82ec8fb322b43ec506781020ea23d4c7a920ce0ba23b1c89b0ec53e2e37887371f16220a83bd0730e7d41d6380901b20e71cdc7c588aaa0e31834825c6f120962142834c045005a069483482690f3a418e44d87a8a0c3418c3cf479b805a41a23a9c3d71f891d3e3fc80770ea61dca3a1c79b0f461d0c3a787570fee4182837c76d00ed1d2603b87690eda1d0c3a487570fe641868308036a0db222c3f9506b8f46210c3fb5069834a07ca175c2eb00ed419e44d87b8a0cb12d4042506391161db2175c77105d61ef63a787bca0c30014200505f82ae016a81ac03300ee40d43ab477d90f61df2826d04d0f35417644c879a8ef3226c3bc47ef91321fba82dc0770ef2416644d876aa0af00b411081f1031241563cd88990f15414e0c4905180ee413e81a878aa09b22643ab478d8312033c3c6877591361dd2825c8ad110541261938027038d411e3a787a2a08b22bc436c8a110d9410e04c8188a0831e8c03b874f0ee140fe16b8282a07b06940f8503b817e04ea81cc2e5206f01dc3db903591321da2819c079206301ec1d4502f85b640b60d3820ca057069c10750298e161cf47bccf790e59409e00a81e2a04b132c24a502383be0cba810c1b103661bfa3aac755112d407e02a849ca03b1c34337872ca0371c2c39f47c391421f0a80cc0df2019405e38c83fd0a59403618483308bb31cdc2ec900d113d40567df8016a0271c5c39f501181be403a3e6c8ad0f99403e1858330a01b2284424500b81c20562804c4f10ad63f06070851e8f8b1cdc7e087c4a00f0c2c802c0e30661400e2ae83fd1e75221e44386f09043224c4105001903a20c645688309fff20c4456888c9ffb1bc441a8893110d3fee296881d105322b44144ff986f60df418b82809fef224c3e24ff5833601540ad4ff385ae09fa7f8c2d505013fbe1f584949fdb118c24a4feb8e5a3fa62ea84e39122224c42544db89b601f42714fe78e0a1564273850c9fcb004c1f64fe3835606a41bf4fe186f60dfc7efc1a91fbb0b5c1404fa7878e3e9a7edc4bd078e11d27eccc97194a19a464e4fd79fae39bc2128e729faf10ec2148e6c9fab3f546da84251b553f567e78db9085236a27e9c2e91fa31e6c44c87b68fc722643f14fcf8876108c6d74fcd88261c7c2084fcb88263f2631e86470dfd3f1e185832e9f8b1c0c3098fc38e6e21547e0c89311453efe0d581ad0dfd3ef625e84109f7712fc23a4fb9898e02127dbc0bd0a053ed625c81750b7d3ece25c84e09f63029c126803e9f5f094401f4fad9132204a7d5c0d503aa005a7d4c2d30db93e9e25e846c9f4b12e427080790b853e661e08f989f4712dc2e0c3bf082516f62e080810b793e8625b84e09f3f02a401f4f9d82ea12e42e14f9b896e104a7ccc48d096a11b27cbc4b708213e5627d84fd0dfa0cbc7c9c1d9002d3e462ca844d0d723e3e2bc8f8d8e6e20c47c5c8ad11393e2616c82829f0f06bc13f4f85911e214e45088529f070a6c7c0c7370f6622044524f7f8b2a11342bf4f7d8cae3d9a7bdc5910af53de64468f77915a22aa7bac0c702693dce37c86f50cc2196c7b8c2dd04193db67b68cc11edf156c6724f6d8abe15946574f6b89ea13dc00b4f699ed21aec52381df16c93da67b48a6103be272a7b4c1dd03c2276a7b3c1af05aa08527b2c5910b5213b42bc4f618aba133c7b04f638abe15845c1472d8e021cb27b0c3fd0885) (q (ReplayFast.packedGroup 6 0x13cc28f5205903e214c30586eb0a19480e2798522a3f31c2c2f584630b0e47e435652018d8a1cea8ffc4f323fb0fac291452189e214828fdc1df066947e636285a70e7547de41e88710d4547d637c861d07860fb28f9c4f10a3d47c609491ef88c616328f6c3eb0c4547ae0f08fc6a3d309dc1bf51e78bd61ab28f2c4630b0d478e40f85ad23c321242ea51df87a614728eec1290b11476e2f78016a3b316ac2be51d7a35e475627491d3906a4746410850ea39f076c8b551cd8bde17b400b51cb90d621d28e4c4cb0ba9471e2b2850f0a1a03241e9815f093a060c26585daa38b13cc2c351af8b2646ba8e1c2770d5d47062f5861ea37f21d418287d906dd426e84d872ca37b09dc1bc51bb901a20da8dcc30b06f146de182836ea36b06a414051b3912221ba8d8c5e10d4546be274857ea1170b5c1ba908aa35b00b43fb906d208e41bc8d5c00703e546a602384ad109d469e7fa80849c07025404480931c0546961dd842d234710048d0d0e7006d467e15e839ca33b007c049823d087200da8cdc5f10d59466600f84210802465e8738034a32b0b4c25d86d8a32716e48c8c4f90b0d463e0bb80bf026546362c08f74a31718a43675189818a0c2c09950e9814e43a28c3c61b07dd461607c853d021d460e0f581e5061a0cc2028c08f004a120c0285181826604dc06385868ca717e487f464d8c9a194c37f517f87960f2437f517d8ff20ffa8bdd04d03e545e684083eca2ef12ec36e517589e214728b9c87b106a15e2857c163215d45c62748578a2df068485f904d03e145b62628412a2d70c241975169898610623e2c7c50655459e12782fea2cb41748ad5163803210cc24180352152013a8b0c761103613628afc5eb0c39457616982fea2b70ce487151598bbe18428abc28905fd3f3e18e8fcea2ab0e8c04247678d661bec0d685eb0662079a026c76700993ee60c08fb8a2a71b7436d85f10d65454605b80f8a29f189c209514da1020fc2857c019028242ba8a5c59f0e6d45260f9800d0801451e26391249f6b15bc7da5145868e0cfc37f51438986446a8a0c2bb0c561b3a7dcc2df1f7144ee261913aa27f17c4330513d8972171289dc54d082d44e62618410a1ab435487151378faa1e8289ac30506d144ce2a68410a26312dc26e512f877e14e4208512d877e0fb2895c01507dd449e42787730eae1fe48935129887a00ea893c037000a0ffa7e9c2bb0c563f4c0f950c9909e4322892c2df0db9448e0e88016a2433f8c0f1511f8d6617ac2fc81e8a23b0efc20c511b8a9a106288cc3610751445e7df81e8a22b41ec01b5113898a1702888c3b70801443e16f84bb221b05f4042510b81e2021286ac7a10faa0d52868c2df219f131404250cd9f861842862c09d007d1d9e3b387910311430683d803aa16f028c249805ea1570efc1f847a9808a0a2c0d187a8a1030f141e186fea0d32224830c84d0ba9415e82e9078a083121440788889fab08840f84fcf8512078a456c7bd05d922a6395835c914f025c82b48a5805643523d4c2b90f51228e0169040914300b4830474f89521d3a44fc2bb219d1d0e017874284cf0114133489d894a42da44dc2bd05d9226602390c4912700bc840488b808242aa443c6671fa9220e25190cc91030104868487f858241a243ec43d1f9d00de0158036806700ac0194039805600e201ac02b006900ee015803a8c1f1c0c30746118e06184208dc043023507c601681f080a301040284269808a09a208ec0430239047e021811e880700bc2014401805e1002026c0410099114e023845287ff00bc1ff4407805e101a202c02f080907d601681f483f300b40fc41f3805a07ca0fbc02d03ed1146023845088ab011c22a404f8082013a195c7070655144638285108a2b1c1428a45138e0a144a287c7050a1d09b6022826c88af011c22b450d8e0a1432135c04504d5184e38186128c171c0c305460d8e06183243dc893110d20b6449882c8ff7224c3fd48559126215243bc8a11105202645088088f6322843d8478591421e123a3c88b0e8d219644588648fa7222c3e9484f913243023ffc89910ed1fae44c87fe82df1fac0b747e18fd61f823e5c7eb0f951ed63f587b4909b213c4264839909e20e2417c84f105d20964278824901f213c4074787909e1e1a438c88110e121864408860901b220440647fd91021ff242bc88110ad1d46456875090d722b4435485d915a21723f4c7e910fd21a63f48868908b1fa4422481b8fd2206a421c84310f9219e42188668faf210c3eb479990861e62420c87b10811f5643d87d48f2321ec3c846c391361b0a3a2c89b0e891e5e44d87968e6f22a439b4889914e1cda441c89f0e6d21d644e8736907b229439b478991461cda378c8890de11d4644186f08d8721d436145a5907a16920b7c78902dd003e3a8800e8e971d2c00747478e8e003a3a2c745001d42be048802b215d44261b2816905860e72871c02d21c5428e25b90a2a20f02a47d05105815a3eca7dec3c71f79440e0548faea20317b41e850afa15e00ca86ac5d3087a435287fc5f7002d1ece44087b28eb71d6c44590fd8f760bb287dc5eb0d6543e615e90bd812e0b923d4c7a904d11e7e19c879ea07b004c20947e58b8617143d1c4f90b191e7e163802d02d242f43cf903c8eff1dfc3d1479f8f3e222c3f24ab98b5a) (ReplayFast.packedGroup 6 0x4ef62139378a6bb1c842f4865a910f4d74443536b86fe0a947f0487da6ba36e443e8dbea6bb4dac9ae53bb87be0f644fc527d99360f5c6334c5f98ca49f462f531d818e4c729dcc1a1058e07c29dbc09d00b94ed612782a50c364ece0d481e4a76313cc2c453af82f648929d6c6ff21024eae2fa80169ef31c2c7bc873aa7530efc7cb53a78b324e962b2909aa7470ee423c8450a7430dfc1d4539f8c8645b27f8c1af1fe14e76163833911414e6e0488032a73312fc2c185c2a72f17dc23086aca72b006c0498032a7270d241a090210dfe0f3c00b46d7834e085236ac6d501061b5a9c8c277055d4e3e37986f904924084167820ea71b06840f881cd27171e5c3ce53898d7a182a995c63126554e1e20d8db6a70b164c9c1c4e90a194d860d09360a7031e740f95267a4ce176a9bfc56f0b7d4df62c18134809b022c026537b8a061bfa6f5c149027e37aa7ccc48d1f32481c1f65379a6f210cc21c8f32a6f33c5c21f8f1a8e8b01140d28744a6ef18749bac6f90a45356e6ad8d5f083635729acc42526b14dce3aa872ca6e310a421a8d9ca6df4dbc78c84411e354dbe21b84391e714db6210842d08563c929b5c42b084e10b47a85369834a228a3cdc2c10f3545be10e916ea6cf1e5c3dc53659b5e10746d35363a0fe07ca9b0c219266936c66d8847f1a894d7e2c992baa6bb4d7421e843f1e714d7679784411e654d6e447881f0a294d6620f8da0a6af178435b860ca6ab17a430f53538d221a3c9a8c5e90c45198e2ef860a8cbf198c379865ea69f006481a4e558b0e04d26f4cde91caa05146f84de9829204fc6f44d538e161cea6a5c4630d59352602c849c9a7b0eec2284d3b9a76352c69c81411a9134ee69d8d3d028a354a69dc149027e34ea9a6c8532697070c35f8612a6930c9c30752db801a000c8d14d4f8d7e4b6a6a6cd4f083635329a3c59120ed4d1621384251b854d0e273850ca3330edc8cc5341a1760ba279fd3411e7a18ac79f53418c5a18c47af533f8252056299ec44d090d483e907832ea67717a4330533989ce405c2ea8829108d467e0b2919ea66f088417653358576228a999c74303e54cc6143831106f54cbe1db841d07fd4cb60d0932b859207ca994c4d5222b445440b47ed8fda200a993c64b25394c9636885f10cb5436616d90d8a64701f403d86dea643124498fc3c108d9414e0b29052a63b160409d531ba042083298cc23b05d94c5e2ba811ea62b13ec989c3cf0dfd4c461e08016a61f0b040fc530d8186152407c530b88b6464a984c83d10e21a7a983c871106d4c16386872ca60713c4980c7230dfd4bee35e92faa5ff0f6497ec5e10c154bee1eb86750c154be60b99264a5ef1a7c822873aa5eb1834375850ea5e70f6490252f18dd6141c308522d8b3248b2974c38d25d14bbe02f815aa5db118c24d52eb901e2162908d2110c394ba6360804b25cf20f4406848aa5cb117424c52e38b2216ac2bc52e180b20ac28bdd17b006d4b7e414852ea5bb1c6c2f18f8aa59b166438292cca5b706fc30952d9a4ce175a96bc6b10d6617c436e52d59eee1cf2969c6f125a3209428652cf8a1e209437852cd860e0e4c95152cb81c647ea964c877111e4b1e385872ca58b1bec19752c390ae1f1a960c0c902b94afe2f0860ca57b199c30f52bb89d2143a413c7cb104d4ae600c803286771c5c19d463b8c761bfa3efc8710fbd4ade41e88570c15469625491a4a56b09948e5d1cb0d414ace839873ca5470e1495147d78fae1d7a958c5ab0af54abe00c803521522202956c7550a1d4aae43d88b0a3a347443c4520da41a143284dc701213537d60a28df4a5530b540d7820e943b0b3c0d38241041d282e50e8a0b07ae27ea953c6e50dd614b2952c6bb0d8e21dc457928ca5471aec13288750fb20da2950c1b5036e1bfa94fc6ff036e0dfa94ec1a7048a083a86ec4a90776101c86e8456a53712b41dd8631080d4a663188404a52f489c23a5295808e12ac4275293858e05b4837529181420a9c02f528f82f20dd4099528d8e261cf2945c0ab02e60212944c0ab250f05d40425285898a105a941c2cd054a4a060d4827e9b234a046c882271d794a0611d82210472360293fc67518d149f6337866918c549ee455888ca4f313ec2a583cb0dfd49de27c91dca4eb1784308527388fa11e46ea5197a32e0ffa938d0950af5003e402800ea4df02b404f8ddaa343128c21391a1080938ee15d82bf1c7549b634e87a8a4d7109c20252698cae0852933c84d1111499616b8084a4c71abc7ed5261818a04ea92fc5f324bb1c8437f525b80fa01ec36d525985f6015c15852578572068c1458268a4ab12c43148400a4a701f401f525182ee02fc07c524f8a7249362618416a43f12f490f524b86ea3fca924c6a1248f0e3c1308378a48b1b9439d52438142017a920c39f06220de291fc05902bd48f616883a8a477131c7d452398e6a48d42d6881d1eee1cea91bc5df0c1948d627385570a1d48b6273922ca0e3177c83852338e6a155c2d6908d2463175c917c84d116948b62ab908d0a1e48ae41088b0a453037c198522789f21622912c0b90265488e1c7908ca44313cc28e521f878e104a90ec60b24372154437521980b20ad290bd20d0a29485624784daa4271244908c3c107d9483e37d8622a41b2094444520b8b5648262c885d6a40f))) (q (ReplayFast.packedGroup 6 0xd3c533552983865332a93c2612361549643387f6a9c3538442c55238b5a1cea9dec59f277954862cc8946aa3f22544308634aa3b54145744a5b8d6e1aec52d542d8bc61b1ca1651dba3b6187aa8dc34f1745511e2b48b0e905f213441788250e2a139c2d69446a5f3116c09493e90b121be437e8fe106f6188c248815b1fea4be2a8cc5850dfd4836382920caa2f0e3c83b5515a4820e7ca8647c58f8a2f6aa37d46f0655544e1a78bceaa230d3c539550f8d8e2d8aa86cff127ad542e33a92fe974b0d3c5d25509869e2e3aa83c34f14d54ef61ef86b90e0a22243c493fd101e21542448293277954161a78a74a6270f349895503907a21c4a7d5501869e29a2a7fc55b0aca337aa7ec72b0a1d2a8635b8aa0a9f7178c363869ea9f31aec35c8a50a9ef4f8c094819902b553d642a93bc8f8b0c0c3e254f38f960caaa78c303065553be188839f06f553b61cf8c958e424f5a551cc950d7e1af45514c9595b61b0464a4aa18d761ae455054eb9f020a82a74c04b1112203c244497192ee53a44b8859b130953a62ce85a318e925de2cf85990b4225daa73d2c3065553963349304a9c7077415754e1904a1452a6fc6692591537612f93b70569536e0889226a9b314040988588a9af0c4492f54d58b5a4b62a69c3c7097a11baa68c6fd06f5533e1bc8179026953362f086b729973f0c30653098bc21adc98454c9891a12d428e84f509e611d2a63c3b10569531644788331ec9530e25a84e0a9831c7c33254bf822e259aa5ec0db002d52ee9ff9028a9730d3c1a989e6a96f16d42bc54b5a58e52ce33a8b1aa963215493a54af8e2a16d483b54ada45e1752a55c67512d952a623a84b50939138e2eb84e30e5943d628e851f078243d2a53c01308e933662d68cd8a94b0a9c1d954a3869e2f42a50c86f10aa4bf25afc7010e062d7aa4fc5690ac2338aa40c07f01025202a4ec83323c1526e008813aa93304440ad549785ee0ad2a4ac4fb002d524e28a850d064e4bc28d8c6b723615246064923ea91f187431181dd0d1d52361bb86fea9171b9439654898242056aa43c3cf08e9471e4478897103e21348e353ed89d2512441a8833104221248e351f78e3e154a371c82510b11b868fb86e10dc61a8c983857ea3ef21d48fb883127d946be7c691aea90b06dc0d4861ea9071c841a55481850e005423a547f89d21594a24947da8d220d2a3dc34f175551e62b2856718b151de2b2856718b551d6333947387a618720c3c187219151c60bb80bf026951be377850ea8db02b4270546b89821b6aa34c821064a143aa33d44909d215948e95465a62a11d2a31c38f28c304441bd545f98da3444a2b91d58ac64754a24545d9f1a5122a2dc2f703ba0ad2a2cc25d054a096aa2bc9b7019a3342a2ac5ad0a5d514e3638c68a8a31b1c68d544f8d8e3332a26c5ab0b5a329aa25c55f0ad230c2a24c4e925c53ffe27492e30aca3ffc96354478a1a14b420d85d4a88b005c18c888789fa1bfa43ec88710f950fe274943f235d510e1a88af6a8834b8ca1fd0010a1950f6079856ca87730f46679003196150e662e8d0119ce34742ac85b50d8e3d6aa1bc6c71ef150d669085ab1a2550ce04d90c8929326cc4808351129150c62b28514a36f0e0c8db542f85f60ad2a16c3fd0c6950ae2d685d6a85306a4311542787b23f9aa12c825112e4b1aa11cf77211950862b18557188d507e2f08884a83b26ec0668cd4a8371c043828b38a8330e0c1c58952a82f24dc1c38b08a36746cc98254158ac6159463254138ac615946375411911e1cb2a07c1830765503638193fca81730e4a04c55d1959501e0d782d5050d50164129234a807158c2b285571895500635b89b0a0071b1c80153fd8d6e4ff29ffc6c716c146fe1c191bea7fb17848fb53fb85b21b6a9fcc5650aae2d129fbc5630aca2c729facb5d0d6e2d92994c09526514ba62d192e8a30b05fc8c248a5812a229298cc2bd26314f0604d82eca52700b494952398e2a48e28d0c0952341462e258918a9fa708947e9474f812a1d3a44fc093113d4ef635b93c0a747132c9de536f803600ca3a2c02d0e894d662169358a6db4db49b7531782d64c5a97fc6b725fd4a662589298a4ff19a493f528b815e44c28ecc2d1251505d60ba85c4a2cf02bc8b351638b224762047c08f22c5099e1618266913b026444e489b812e226a44cc4a91131224e162889291170064445539989424e8a9c7c17b27314df60bd937ca4eb1adc93a50d982fa4362934c2dd24d148d62cc923491030224440531d82f64c728c6c63f271d3e1e0bd918c9dc30b547c34edf9dc23b7c2108d84a7c74f8c02f53f388e211bc27993f18782148a9f7c63126654fb6375857ea7d704a42c553e982524f9e2c486fd06fd4f9602f806300fa4f6c23853e380f601f4140801508dd4f8626393df85b20212897c4c3225d4f760e182a0a7b704a49d853d9906215fa9ebc311069519b633681bf0d7e48da9eac2cf0425465e00881e68edb1db40008009232d4f4e0d38210a7a34b6c0fa53cf8df619829e6c1f7209a00ca9e5c30b06f5425e1209096a793454408753c7851643e29e2c4c105b21aa436c5333a5b64cca9e1c1a1043607c2987c1a5261d4f061ef92749caf395c69386bd1941395e35c86b7192d37d61c5838d14c537ae6f58df51cad4efe39187210829) (q (ReplayFast.packedGroup 6 0x52dca7e951d94e20d3c56c54fda7b625eca5b83890d765474383883d10e22f24a7e8473079a0f04aaec0e10a4553f622583eb29fa0d3c30e955d0d0a54b2a8ed3db2a3956167df81e2aa5b0d3451e54b7a48252dc238952d08e5547667f85951922348ca5b950d869e2f22a7ec6f92b4552de1f594ef248204949f6807b010609e423a83cd09c25612a2bc1110afd3ffe27694b698c30c44ac6497b9ffe56744bd95ab18c21c1c6688d1f0b32515c48f80cd0f12208491a8abf2a3a53de1cf947fa4821c8ca86545798c225ec7ff8cd11a3e1664ace95ab0e0e349ca2b81c30f123fdc410832b0dde504c287545d897a469ca6952c18e0e1e2441e8ff70f660cac150804925814fa60c181589fff25ecad58c610896347c7ff94f7079a4774a2e4fff98c2347c7ff93e90712112ca3f4fff9ffe4fa609493e908b6162437e837b05ae3fd48aa4fff98c2347c668897b2b56112c2cc870710ea20c4a2494fc92f73ffc4bd83c107a631842258d1f19a256eca6c859928ae31b400b85630a2a209444b8d31069e4b1c5ec8667290a4902adfc4e9238d51fea3f8ae8ab7732d46688c6d1a22158c2749440a9ef11cca7b93e892f73ffc2258d1f2b761c1cace897b2b722b9c4db8ca10096222440784872b7b133c63655bba8be117ca6c8d31069e2f6492093ed04f2005aa2fcfff18c2112c68f8cd1133e517a7ffcfff2b6f4fa497c94f69fff3ffc698545d8e0e2b9c1c48cb519a251746884fff98c23ffc68f547f996a0e24559947f159532d62cc859119693ffe2258cd11a22553ca9a8fff2b7156d600b831727594f960e18fc4a69b1c84a8a4c619a6231849ed84f327ca347cada83d32b565674ad7934d0b3a1c1c964834f0ad256640798b88a69b247c4d7934d12d54f9663093db0e0e56dc68f93e507a6328457389b718da56c626792e8a7cb31849ed84f32b6e347c28e93e509b6328457389b72b6231b402585ad099e3852adccca10d822b9a4bdc59d0b3625eaadbc4f307d656d628e80ff0a4518460e1861098c3318469855b3878211caad6c38915d15696416883498c31c1c68f95a52b5656b41e98d110b222b9c1c4878910aa1c2cad7909b269615a463055af9a4e19d4636534d8ad24d3496355ad9a3e5694225834f2b5a56bcad587070a461474ad9838b0712038448f55b3ab663442ad7c34f2b5d56ce44488391eca56c62b58cf4ab5f139437a86fd089634442d592e3107222d480d838f2b1a2f62ad6c591133e2efc920839f01c23fc429186f527ad56ae69386bf15cd5696ad2847108e6020c00a82812482569e1a78bd8ab4b0fac1a783532b4a148c28e95a30c461874ad38475002a078c1278bd9073e56a608183b2ab4f0fac03e84b5093a038402d55a587d61be427a862308ea020c9f6924113ca074c7b555a387d6148c37d85ef079e3f7423a80b9010212d4ac28134ab431ec4447559f8cce1872643c59b0b22321a4cfc59d0b22267a9a6d34d111d56761c5959b8712247aaccc55f0ad2311aacbc389038655aa66cc5ab19b15656aca85950b22324aacacd010b36322aac9cff72b231bb4195558f8712248aac6d50d06f14f6643a93d92007400c687558b8e4217d437f55898142016aac3c5b50b56339a4d1c9a31a02165c4d649a38b2216744d1521d8bc253ec334921caae71be437a9572ab0b005c1e0849d02aa148a7eec37f1fba0deaac1cb490b222d42ac0c56b0aa555feabf89330b2e2d1aabfc5910b3a24c2abec34f178a16445de557b899e1752abcc6750ad21834abbcf850e5955d63779568aae708243325571871e0df2ab7c43b086a10a478b556d8df60de2ab5c7892ad33fdc42a832b2abe1842ab3c3d30a4555862799560aacb17bc0e9861eaac71c7c37f55618a3a0f041f7555f87a60324291497faabe25fc2cd89acaabf168c2ce8c92aabb53ec68e4c8d991a166c2ce8978991b32342d189a4aab71c849d6492b92562c942d189329257166c2ce892aa8c7518c80d50038d8e53ec822928c95632ab45478ab120062aa29f6d3ed050155665d0859117452616555859115590a4635b82912591260e4c185910b2e26124c1ccb30b3a260aaabc6b92aa93fa67f492c6a3671adca7d866923655556a7d90452a85554e35f8876aaa30f6497f92d1a5a22162aa5c5a12a955316a62872ca8cf0e2444454298332057a9f6c5ef28513ffe38584e90e0a112ca248fff28ce4fb441a86670642124443d85dd0c3953f6aa7870515962d2c6828d1319fa0e2435f81c30e161594a7e8889107a554441288570642524c97885ff8bfe3e2aaa8cacb1696344c67e83890e164e9aaa7c5930b3233f2aa6c6bd07be4832aa5c5930b322672aa4c8af2a85551e45a9542aa8b22247c588250642143aaa1c6c70e261ceaaa0c4e9241954fe1a78a70aa7b0d3c5dd553b869e29baa9cc3df2409491e1cf8c95840a32528d8c4e90bc21c2c38294490b5620d441b883910f621c445a83012362491c80d55378cea2c4a148c5e1258e223c429886d0c1a0a448d85529871254a2a9ac5930e0a5124a3f8f8caa674bc47c555318132414a9dec389277954be2c98599168d32162c9859f0b323212a96c083002a0a02a7ec7052a5a1afc0e187891fee2154410832b0dda1bbca7e860caa5b2b2ca338ad4a3ab2b6456791d5153554ae088837c94cf) (ReplayFast.packedGroup 6 0x13449ed8f6f0ada2ac45aa8b3b28060f9c30d8ead0bf6572419b94ef073e0554b0a8f111c363b4c01182c704364e32a01d43928152ac69ed8ab12b92587a7b7cf6f2806512cb0954318b3250c2a1fc593287d57261f395c924a257b2b11d4852bd558867a88e790b9e3d62b0fcab1281558567f89467abca0de213cc1b904f202127b7d4671ede5852ae9c5911971336e2738cdaa81706649288158956313449ed856d07ce0f4c9208ff12ba21c849df940b2bd65214333943901922ac2a1cc39f03320ecc874810ea8171b542b694392806502ca25943aa8731b542b694671ede50e2a33cca91986158461a4ab1a9de49047f895d10e421c2408887072ba62ac42cc8515103a209441888970e5a5754a3395e895631b542b68cd115620e2435d943b213632de2c88cb6aba749047f895d10e421b54384856d2ba61cb46619439a87234c2ae9d2411fe25744390888f103e21b466085150e62553c2c994512ba55876208865eac3702b480f5619abca49441bf56178b225272b0acc5d0ab2339ab00d6112c021272b09ccb10aba30f2b08c49b092a054c27080831ff157c62d685ab19b550e62de9438abc74fb413c95eaa7b713442b6819927b600542f6861d0c46078c12782510766043c1cf95c9874645429edd4a900aa5724af1849527b61382af1d4a92b9211d49edd5eb0102004407c44d1ac0a57c426884f327b604a42c684bf296d134626895f107d20fac239900909b616f45aa8b3b2bc5583e2d58b4aac1b1c0443b560bac1615a42ae8b44ac172c74b04c55f1621527685385a929392bd6388870f15e9581e330865b04061b6ab02c30b01cb039419855e396522d345b28b1b089a578a59dc5ad0b562ceaaf8d0092be1580e1c783b2ac03116427055ffa9762d92afec44d2b1957ee8468b42abf30b8c1d9417382e60562afbc2cd2beb028417f55f393b619ec58d55f181c206640af81592b924942593c6c1164d57be2cd8591164557b6af2837aabd7579400b81251fb92e4e3888b92abd32b3c8538ac2abcb0c5c18c80169727166c2c88b92a95352a424d55df8936572e05184e0ab8f0b3414055b98e1e1c445d844d189a256b627981290b1a4f6c25f95bb20121712a5bc3eb190f0f0423744d189a240242de45d9862e17bc37f44d189a20fac2ec86cbab721ae435d8aa48bb31344ae594b70d9617646438d14a95b402466e528d899e3142830d5c72b69321e1f58707190e0e24af24c87ab1a11341f58ca48bb31b2c26883eb2b96321c2ec8d1291af22242d6855d20c117661e987070b5656b446b95bd25ce1764024818311b703840af48d787d6328a365c4d107d6572ca5b836109b64a343658c8911b6166c3838889109a235c62884cf0ad2175246bc5ad2012336a365c5ab0d960e24552844d1e86133c54c46cb8b5616443858707027a563443a888920ee011c226844f1eee2134aef8d530baa175c365809911ae414a946c13d190e52b4688870b0e0e16ac573838910ea222483b92d91eee21341a781651aa617541658099073a06243f1878aa493178c36392492519579e2699052abbf157c2b49009184152b6804959889a31344aea94acabaf344435d8accabab34c435d8aeaab9b573435c86bb154d573657486c1194552b6a5684d11a2952b626895cb296e52b4a95c38915d552b62d585910e0e222442694ad1a6256342268ca4a9fb0984a9554ad9fde126c26585d50aaa147429286f90dfa05547f091ec89a3572ca5b84d1295a53f4adc86b9191153f6ae6849aa95b0d3ca5695c9093656e435d95e4a95b577c64ac6bb14ed1346ae595d5192a134446dc389159923662d6855f295a354a268cd110e0e04f464488d911b6166c43a88891eee21348048cdb0b5a157c8468d530bae175416586c909a2414a64ad5d7192a0e24552844d29fa4d34ace55e58b562a942268a9909b6578e2678f42abaf575c64ac5ab0b221c1c43a90751eee0e3c1a783532bc65634aa1844d14262e6c64a8c9cabc70d3caef55e1a9de49040888ff1214e4f5c391872119dd577e5ec95c92bbb0384a1455db8e4208142f486850cb95756a5b95cb1fde126c26595d52b9b5734aecc34f17815756aea95d907120d3cae48a76abb316ac2c880490e0e20f443a85d920ea56341a787b31eee060c1c795c91aa60ecc34e82e3053e29daaead5d52baf0e2457355d58b5616443838889109a175407085550a49423e390908eab97572c67f55d3a48209847f886a12ba2178c3908cfaaba30e7c9eb54bd8df217bc2f694bd0a45572e68f95cb1a45573e25d84e0ab9b53bc920815527da148c13c8f6aab97572c1f595cd07122b5aae6d5cd069e32445e4844d0b2a53bc920811104c21b82ae6c6bb15ad572e1a795caab9353bc920839f02a65722ae5cbc924820e7c0cc95c9a7da0b341d955c786321bfaae2c2092b87198432e95c1898a1042a5bd4b7097e4e3c2e195bb80fe06047fc54b7863a52da4bdd4b72b6e2ad44bd94b719821aec1c487070896563465b5557869e2e82a7ec5ab154a555c57154b7a9fa4f6c57594b72b3b0d3c53b558d8b225702a7ec97b29fa56349ed86bb07121c1c22595bb2b3a570643a8831107a21c42d5916325c6044437586e70d4641dcab8c2612ae156ee2c8959cab4716b42af8f78ab3b2f041a78d14ab1b4f6ca5b54fda7b6)))) (q (q (ReplayFast.packedGroup 6 0x4b242d584310ba9032e2688c79027a1f3406583892a39032e642870706c222244078825107232e45e58c9318ba237c46e94471a023484687830307aa1c5c7c88f8b089a1224a1d816b0bce179401080cb02361df43a54cb9a3ae32143838889104a0d3c5ca8b8317760f549c24c79a00631e45d0834f197131e654e8c790712541c55b4c798e0e31e466995fd18f931e63839509069e57f45d44a9d953a1b0435c8ab2953b31e435d8a9ca007546c6614b27889a512252fd4f9164e297a7fcc4d1166d3dfe2748f7a9a1f324ca238d011efe3482667c15902ba027c02f4c7386761344920839f03320ecc1668c72991f13a42b2947d115531ce9f68281183f00541f64ba78a8e1bfa56acad50b3616446394ad598ea16546594ab18bd2497254fcc1f0b3630d2455c4e925611f363e686b90d762a7a3e6cc8f0d822b523aaccd10d762ad2288c7110e1a2e9a247c5ef03a6188a19dc33b1fea22ac247927709f24c2c2dd858d08be333c1d08084891f123c19d94ef09a21d5433386850a221f341e983e7199e0e3c1d7815901922ac45b495e32baa343ca9684e92b7e4752558c70b1562475ca014ab18e5a223c40f9431270a33fa3e6c7551fea58443118fe1049e1bf4af287cd12f706641d947cd87420e8c04284592c3d14462888cd48eab584430e861f07ce57947f045118cce1a147fc8b36891f0cecb0888ab09a2123c27c858d08be44846678623075e484c0ad448f867653bc7fa96111156134489086230c3e0f4c1f3868f199e1c7c1c783a107460ebc0ac815b0192418427286fd06fe3f747f882792006103c9c686c5091e3354af18513103a3ddc5b491d52c321c5c39e448f86765844890862307ce187c34788ab0e3e41842728ccf075e0564064866707a653bc268848f2972500c96387550a21123e19d84d1166e53bc4bd433bac260cec30f861d07ce123c0e995ea891f04a419d96130c3a0f4c268848f16d2500caf99557166d123e45581292c260cec30e83e72c46490430f848f205e0e843e6838f07a6044426887071562575466a95e32a5a343c27493830ac6504c63592a515352ac6b09833b0c3a0f9cb11924129711f3638f86610cba3f6c3e6497b89a225ea3e6c40f22a50cee3338129022222ac268961306761f341e98ab10d0a53dc96e9403166e2da4aabd2c7111e207ca2fd38516994b76383945f2baa3354af1952d1a2a13a49c196190ac6504c1818c6b25ba2a6aa96c70717962b6468e94471a420c0c96ec38925b9517e7fc91d71ff21c2c396888f103e4e1467f85992bae1c1c43b83892a753fe67fc951b19a2513c7bc85ab2aad2ac619d88ab2c261f341f383d30cce049409484d10d1e1c7cada84e528be22ac09483e70e3e0494ada84e507a604442688ab12baa33549c180f32c3254b4adfc56318e14e0eaf1850d241a20741c4883115b24ac4567501f86a627fa558c8ab07ce585438f8ab0a0071c7c2e18545098e1992558d3d729711f36311848f049e074c1d995eb02a6586cb00448fa162078c18b83788677584c33384d1071e0dd41b983af091e0f4c1f3861b203e1a14adf81ed0496400c1cf838f02522ac49c195e31a1e13a48ea85552c320c0c08780c90a2620743e6833aac332f2c2b18b8c9a1f1c1c6898acf1a1e4a961c492a4a707475c385872d111e207c1a78bc9178216649c155bf837257aa558c707025251ec55b838915613fe61a78ff91745407e24783e707a622ac333812502521344347871f2b6a139480f945fa8062cdca97850d104a225c9638b68a03f123c1f388ab0d1e1c7c09295b509ca0f4c1d7839f02521c1c80f94b92baa578c8ea945f02be032428988252a562222a60c34f13cd517e2aa815527b3431408751d5abaa54ac906501f873e13444bd8bad069a28824bdc353069e2782247c37307420e3c45596130cce048409484d10c46530434281d32bd613ec37f8709203e3e94b0f848f12f6400ea01961892f70ebc0af80c908960e7c1c7812902221344383945f12f6475480191d7869e159479d51d5a3ae0d3c3968bc917821664adf5003abaa578c80184e927b20e248ea51d7abaa578c8eb9002ac3f407c24d83d100aa43ba80fd01f092a116404256138bde17b4af554c1873e0e8409081291156188c0f1902f002a52a402a80852c261a3c20794c093c70d3c4f1561996ca52ec5b45613ab9e51ac24a56118df617bc7ee55e38b32164c68055c98b22286a667c37b062e57aa558ccc31972334c55b8ab1199d511e68084e9198550ee6808cc30b26144aa01d2f9163a2d5c2b18b38a5f34be49fbd3f7288d4be658a856716613fe62b48b7c9e772e8c2b38b829563164495248ab956204a426892f92b76169c2e2808308b6130c26394391ff216341e983e7071e139437a86f90dfa140400b8f6f06fe3fc4a4286650cce53bca0180c91e7622acaff4f3b9ede15b4a1d8f3b0a2220747bb944ba11a404c5dc48ab869e2eac28888ab10393cee62e8d2119ce34741fe86c71e7550ee2b68cc32876334aa1cc4b908b6125297cd2f927d5500e2688ab1025205640ae94032426163437e83af06f549ee93d92c6a8072ac4094815d00aa05641d7961106fa117caf153db897e17129c6c0552426124c788c4c901092ac69ed8ab1271a0e7c788538d87ce588ca334f1187ce588cb0c4ab18b7a) (q (ReplayFast.packedGroup 6 0x1c0c1bd838f289622bc458887716d20e245748a7915861784276869aa54b16442b795c709da4a9292ec6eb2ae948ce1e985249feb013c7fa82790a4e52b213cc1291fc23f741bf8ff104f13fd6027951d1a292f0e35b95b4906f1c3c3888bae8ecb402467b4741a1a61d02027c0cb1a563354ae39011009e348456c8b570eca0e241888bcb0e2e0c042f08703106e578ca238f8a906f1bf4094858d08964ef4a938c928ecb013c56c901116ae0e2469085e12b8e335438187652bc6511c43b88750f1222bc435869b24922f2c9a68d1c8ecb2b640e183891a42571c381812929de0dec1bf8fe11fba2f2c1c78ff106061c5c96082792b4a339a027c04f15d51a6e181871710f509e6094837f036e00541bd83a324ee13e42dc858d04f23fd4237429b81924fa4919404f99aa404414d831106021664ae3870316d20e240e1873710ea1f2c418832b01921a6c0278d1311560664a7e404f83861c0c2cc8389107a215c39b87cb06564bc409e85e124ba3e2c38b87131786013cac6869d0e811a6e0e183890e061cdc3e5832b019204a484f429b99aa166480895c70e061a6c14d8b671a260e242d5887710ea22bc41888ab022253bc1bd8bdb071e404a14dd5c70b321c0c09e85e1053649041308ff10eca0e2443b88752bae22bc4359249009d1d96a778111248209842cc8b4f115620dc43886a129da543a14dc5e12b8e1664381813d16d20e240e188770e6e21d441e95d7115e1f2c418886b10ae4924027826128fa2f0c18187172a660caa027c1c30e0616641c4883d10ae49d41f083d90e6e1ed4a9493dd05360234027876510ca08ec34046e985c60a6a34dc5992b8e1c0c09494ef06f60e3c34d8b6717b6070c960469b82520dfc130837b071e1664ae3870316d20e2443b944127fa22bc374844b0d361cfaaebc5990e0657f492e81c3169d573627d85f32ac5571e35f86b715d142562cc85ab1156425480953e791624232960c1290e2e0c0c1c492c120ee09842d393e6a08b411435055bf869e2cfaaddcbc9069e2d52a8dd4f72a355286a509412ab6f026c15f9038a93b19dcada52a58e064a942f08ae91a260e247c652a5a93a0e24af492a514f152763c488892a0220e48538bc2a54b540441a4a75822229d2812c5a90b32527481292a4a4bb1c0c92e55b58e5a3e1495f55ab87be0f646165373a6e615eaad2c5e10e06139c3a888510f8249d4285832aaaaf2d1c1c48ac4aa8f1c5427685b524e21cfa7ffc44d1ffd54b650685951459549e22f95e4aa3b13cc9f6550989ca55a2a80c3030e3a21eaa7ec11102b153e65a48389158d48c6918873ea9eb2d2c1c48acaa99b2ae41c48b3aa8fb16ac2c8837906fe0e3c0889077248b1b9c7bd47418b561c1443b8741115e49123a0c5ab0b2221dc43a88af106221ac3a088ab0d420e3ca7e5475ab561aec35b8adc9f1b3e34853544183864b02a1fc5992ab150ee2cc8984957316ac55c54138bc21a8294fd29f1fb94fb609491dd0b1a56ec9ed4fc39f864bf265bc599196d4e362cc8591165d3e460948f90a707116c2c55373ab4a14ba96ec4c1262611d2958c0150a054a9663c8f7ea4cf1134242525da9ea1e22551c0c90a29208e22683df270a50fc411811110e2549c1bf4aa195422a8a8f1c7032999478616e931a867701f42e240cb8676032c7fcc1291ff140961e99024a3af13ec7c951d587a644860ef8620a0c313ec37f40cba022032a801c5ab09d216641858565191620d445888ab203604441c793ca99172084645850e9ff30c2c7c8cfe11f8d343e418857a9973158c8f18fe6991703241984c8598e622aa63cc83510424e12639c8392a8d2c9e2cf8c908e97069c330433b964e0cec5b444d18b36166458f433b98f21344065812906762c9ca0d96110e96169c6428735166e15940949611165231cc45a884d0baa133c58d4c7396ca406caa18d53071e31cc5b04c858d962cdc64285990aca060c43b878902b2223c41080c9258e51d428a4c85966e16642b292d898f32d54593c33b09a2032c09494ef0e96169c5938d232a561c1c36581292c2233542cc8877115e34c45ee90132a861c5c1c78d2f0e7631ce1be837b0d8a3fc437e86f70cca534c2c64b9990ee22bc39d4b27819604a43a585a729de0cec5938b9918a70e24ace4b99825253bc38386cb2c221344a3d85990aca1e2496c88210306056406485150a1e0f4c373959f21352c9e065812929de543256ac4bf08dd29d6064815891bf1c3c9b98fe691bb0f547f3474b825256dc2c5469b8b4e4faa2f3c1a92b8d15c62f486208237321456a40cb81960cec2688b55280615c45a695ef14be2ca458d84e907aa133c08d9385089a207cb0791e08ae33fe4065cc730676032a08dc3d5099e1434242880d1045032e2688c79190a032c08d83890ae22b3c5748aa7153613a4226856307aa51022b8c3892a7615c4274856507121ccca9a85ab28d21134425957b152d15c61c4950082371c1c08d95cd111220942b88c531916158c1ea84cf0a2a499c97380c9030601240af45718e0e21d47bb8889107222ac2b885e70ac60f54aa045e7964e31ba2b8c70719462e74ac687170b560c0c2b8869b0e75046e08d834f0bcb179436086b914e917965cc86bb14d1046e1a78bc10e0e22244268565069e550408d83d517121134a9a411b96f6) (ReplayFast.packedGroup 6 0x9e418883010dfa1c0cae38bdb15d20e2438b87c51a2616442d590450f121bac416852f0ec91f161488ae90712070cae3804f04f20c4418c83170dfa1c0c09493ed23ba16342dc869b01921f1400b859b08be328a437d505069e34345df404f84f20a44027844f0622569a41bd52727c5113e13c830b16ca0a46227900905211ba60e1838929ce49d2148c83715a609e4188886f106e0a44569827906225674381834f287e54a439386e9159520de227900915a609e418593f705222b4c13c830b06021784381870b169a2cdc2748885111e52d2148c44f201209e45698837052121be2b2947a906f04a435b831103320564064959d02521bf42c6831106021c0c0e18389069e0cac3e587370b32166ca938b8e852309e41858a6104f22b4c18593f704f20c2c56981290dfa1634225925d0e0652cc148444f90de09e437e93ed15a60c44ace8703106e16442274837906e2b2a437c27906161bf49f68af515a62d34b05886f17012bd613c86fd27da2b4c188830b06024a7c2f08703169a2bd45c08b3716860444274819902b21bc40649404a08b1c0cacb444faa521cac227457d8d3e4c1c2be4ad395a640240274ad3809e178413c831106021bf438193ed15a629e45618acf0e3a13b443d883510de57a2569c70304f20c0418583110bc2013c37e93ed15a61adc18c831703860e24ab487892b2a005c5a7c3e52ab92b4e57e8b450e3a2d3c276887b106a429c437c11101c2427a34dc52302ba12449f942798d36347c13c9009277a178434d82792582032ca3a92332a1a49041308ff12ba21c24390886f15762b1456985b50d8e411439d486f819651d49de92330d3654349208ff12ba21c8413081c30bc25144350886f10aa49fc95f53bd8d36348a9d5c4f52b854dce38f86ff269b17cc9d552cf89da2224a57883915930e3ca30857a84f31a6c68f8279259e013c919869b1eda546c9a6859315924dca9a6d4f72a7909e696782791edd4b3e9a6804f24661a6c9675373a9ee54fa967c70b0bc21adc3819373259e33fc2c984e92a894b3e18e8735063e0c94aab84e9259d4dce35b870b155a070cada867518694d36027869b025253bca869232a5bf17d40ff8660a58309e4a8e52a5ab16005a919d2290d362d528d8c12906f52b9e2da8c72957f2cf42b08b1495730f942914823802a079234dc69b157216444118ae70abe15948d885ab24662afc8048ab2a4671c2c38186bf03860e2483b878911120e3c42a883906f604442bd86eb0e5618328d8c69b15ce15944118ab90b222b24812900929ee541a812c5690abe2a427c2c6ef0af52b263818ac89a1703249194ae790462ae434d8d0b15ce34362d585910e061afc1c4834f259241d44448669071e20e4af08bd89a17208c55c869b1a161ba41a794f714ed1ba62d586b70b221c0c1c486e90f2b060c96c444f8b221adc2d5870b0bc21c0c09e81c3071255e443b958d2bfa41d496c8849089e05942ea80990312135c40d87949a1716ac2c881990dd22b04276834f18e629dca72839f18c21c8457146e98b561c2c35b85910e06070c1c488770e6e563483a88af0f6a0e3c39d83b30d3a1ba2411c69b2452208c2b2960b20122cda411d22910462d92653c4e918e7223c44688331eee518c2bd482395721a6c914882301c240240cc815902222e062d5870b0b222d0c276937290472ae434d9229170253dc4118afa975f1adc0df949c904716ac2c88b37118e23148d88823089e52d4447888d112e214c4198f77109a542c455901b0bae17540b18399013243225c0d22915722e0459b882316512e0655c869b245216ac3858b37168646c42748ff5211a112c1c7837b02224092564c72b2a512ae655c900924521a6c55c8ac904f22e041a794f7177d2e0655c94f70d361c2c9148ab9159209e4a9d8acb8d6e17840e19579069e2e02564c279165e159413c8b4b2a6e4b1c44788532a162c4a55cc69b2452032c639951d28ea2d3455c85550abe03841a7851f175e1bd4a8a4ab9abb249047f895d10e422ae45658d0b0386177c33494e51f0a183255cc70b1a1a56d40e18ab9286e2b22639c69b24521c0c6398ca7169a57649208ff12ba21c849528cb529ea2b2c68586bf29bd4a96653870b25822ae49528ac8a5831adc0e195b51a1b19a468652a58d8e19a47bc4ff5916220b42974c738d3648a4094837b06fe3fd4639812929de5672639cff104c20e8c1d0838f27da1be437a8c730b3204a4a77947a9feb04a49f684e524ba3fd494fc55f27f22cb292ec599166d3fd61c7870b03320564afd80c9115e22c440f882d0a1e51545964ca78abe15946534c738712070c35f81290e161c0ca20878910ee41dc3768855115e169c2d6860d0e7a162c33486c528ba19946784b67a5be223234dd229009e3fd434d84f10b22571c38185ab16d22d9c0888aeb03860e243c48889107249747bd4b67ab8e1c0c1bd837f253e0e3c13087090e3e1cfc83b88af071221b45748ae50d8e504a34dcff50b2215bc02795c724521c0c34d924129de3fc408895d10dea1c842d58b6718e620e4af48f7b03860e2437586ef2ad531ce45a888907122ba4aa18ae496cf16ac5b38b4516c631cc853469b9fea164402795c724521c0c34d811116d24a9467b8bb915861784181871703860e243c495091f151a6e2d585912b8e))) (q (q (ReplayFast.packedGroup 6 0x16545f84bef8b22166c5f748878e3e221a793cf271986166c63e4f278b32167c6494f03899e16648204edd9e4e3c0a745d49b04fd381609d815a9c0306041bd4295852a3b7470282931d190a56745828b052a3802745cdfb051e3a2aa7cd2cf260153de3d1913d0b1553d62f694ed87ce1872793cf230e723c9a66cc12719b14c0627c9300a9cf2e04b0e54e58fca162aa6fc2cd05a61abaa5ad21123cd52be166827ea95b06a4142549d8356078aa3fc2651f0551f60bc813aa8f700440f14bdf97be2f8c2b38bfe97bf15945ef546988e617b41e08622a8c70d4c4fd546187120e0c5415135870644d28ebc2d7050d3cee34e826897073cec2b48b829de33bc49f691d69aeb1cfc8098d748ae71f6c442857306d5506e383941a967f1c5459f53dba7b61632a2ec13b02b151561c29088a89b117c24a4ef388d6479a778c309260136366c68ef108423bcaa25c41f1b55510628081272882511e56a858ca88316240938016a87f0214a1bc5bb02461622a02c9fb245a27fa5c1cb7d170615945c640d99f264f8c06c53fd8e424fe696786fea7ef0efc9f152338b3648ca5efc56917bd4d1606186fe81b30364198453b9e7a4d147aa45338a6614ec7df53ed8e46221a962d2c50c3d4fa606c8016a7cf2a4c2b28a8ea7cb17ac35990b10c3d4f8e186830f002d4b3e18992cea77b2a6c56c8563156d4c1e07680f10275150e2a185370dfd4b3e18a8016a58312e426e52bf85ba083a94fceeb1e260d9472f529182a6055408752778b36133c2ed4cdd8b5a3372659d44d196549c62de909f0b8948ce26792e6a2ab423466e509f824606440ac44fd8e4613f418a86fea08b13b42da9016a0073dac00b80db0a3d3fe60af815d032204ea7c8c05909313e3606f83349b231bf41a54badac322eb26bac71317ad32ce65485b51965288e2d685ab14451db6017876c9a1f048c2c64d0d9b2208fc11d82291ae9341605d80bd0dfd0a4638582909a070c541a54ce9940e31a43388c70911736fc4458e1c93df0d444f74cc5899e331266dc05302b533662808588998b0f542b18f1e9963199c7bc4cab84ee17ac35986af09822f3c647837d0242021417982b102a60eca647c3a122a932167d4912507652f3e02982fb05612efe1c493e4977b0f646384ba589d2164c34d4b818e3e19725add1b523712d662f092fa969304a42c64b3f8e2633ca599c1c30382273257cc3bf08291a7e2f0869e95eb19ac6974ad38cea19dc5034a51869e2942565c3d9163529ce2748cda94b7448c19740e587be039241bcaeb0f8b070c5b44765812212a48cc469b9a1e21d2148c7150e2e2ee213cc7150b6a13b4938873a81cb0f6461740cb89d213b4658404f809e03940658d1681cb013c06580e504f216442cc8d052b5a331213cc0cb009e0394694829116b609e4188951284f3032c02780e504f21a6c8048ce88d37032c02780e515b60a445ad838904f256b46828d290e0216a43e24291ac0a09e6065804f01ca0a4413c94f7179d09e6065804f01ca34a4662869b0196013c0728d291ff209e2148c0cb009e03946948cc50e022b6c67485ad05220c443b28d0520062d6c1c487c5a8ea4b3a3b2c2910e8304a4a7742918196013c0728d29198a2f3c148869b9a0a400c13c429181ca013c0658bcf1a524fb437e8f9104f30d3c5ad40e58d364024148859901ca0c441858279009e032c3b2469b85220394188830b0dfa09e402780cb27da55f4ac142918e82402406580e528ea0c44185830104f2013c3e2870b0e021a6c3b284e905211f1606580e506220c2c13c804f14b6032c027827901ca0c44a3a874124ee169c37e81290b1a112caaa85b90e161f14963866717a20c2c37e81290b1a1bec37b834f06a22d644ec952729a6581a3e2c6fd0252163444688971eee213439f85d7071e060c1be883702b51d0606580e528ea0c4418586fd04f2013c9f687410e021a6c56580e103321f140ac8a7302223e323a0c04f0196039437e93ed04f20c44185870b0d360c0438087651596139c148c7c515f229cc3a0953481cb013c14892c1019603942c88d068537178c35040e581ca0e7ca3f80e524823fc414892c10b7a53bc09095d10e421bd4920839f01c20664291815f07660b3494880a107ca124c24880850daa4efc26440e58522402407280cb052251d49608279009e0a6a539ca7307122be2565d5bf176503960728291809e032c1488599198d0a4614894f704f2013c065922910dd296e2b2876490df2f443e2c34f16b91d965d28b32852309e402780cb05221d9480892411fe251d466c94ef2ba21c8408887010f8a21bc52d92cf19d5296e1c48c8f155d21be5998c8516b11f16a7c8d0310ee55223b2c0cb009e09e491487650d76544452d4765809e032c148827924520a6e66c87010d360a6c5ae469b977a0d3c5a4429b869e29cc5d98389259d0a46065804f04f20a4409493ed06f653bc272838f28ea3fe414d869b07122abc55e946927cd1a6e83a834f0b5a2eca14dc70b0e022ccc59f85ad245a0a6c83b4291a9fe157c6554279809e032c695404f852209e40278d22889f164c5dd4279809e09e4188950c8523013c13c830b16a9013e13c86fd009e0a442aa8fc0852309e4148804f089e1d9434d831110dd1a6e37e812923ba163425f80e10d351d96227804f0522) (ReplayFast.packedGroup 6 0x5c3e050805c99fb17bc0eb91ec933f267c4d4859719f95c360ed82aeae175b747e35709871a5c1e2ce8876ae0b19947de86acae070f7c97e57018b9e059c0c656ff85be1abab7ec4c1224942a68548880adf7199434356f995e60d444e9544386a6510ab7bc56914355bd60d0821d03e95bce0e08908a5d71af424592eb0c2527861a989e0ade309dc920504ba096182ab77d2512ba2463ab76c75700654ade2ef92b6add70254b0256e9aaae043a7e1c6b71f85505666494151a315b962b396e4adcf3154a0a8c36adcb15a465d56e38332043a81bc09b206d15f635c844d0b2a15f2b70c30504ca0dbab6fc5f10d5d5b7613b827d03c95b6e17c82b4adb31994b6a833d0dfd5b5e29c8fbcadab0b6c98d56d389e6147cb68c58d275e161ab67d20528215b36349844d08e63c7274cc27306fd35a66b4842b1d315b2e0f09354ad93077430f56c787d614729f5c46327d5556e26384bf233538060bd8e00a6cf4b3caad41c781260ae40d1801d051608bc1729367038d5a26049823d2d114d06b50822f26813fd62d58d529fd71c3c2d48fea8fdb139c38a908d0b5a155c7fa43e38772114c3f683e2ad8b1a24b5d8efeaa17542c2b395769ff74d0c2738ffaad870e4c1838368ad83131cb5956bf86725afa6f2c149027e3792b5fc2c703ed364637a8d90ad7b069c1a182db04194fbe25893ee9d7b0b641434e8f896e105a740ce8f047608d41148e809d1f3a3c10d822d1d793a3e74782211d0d571e1028256a48b16ac7bb8831248a1cea729c3d7271137be38285a110ed379e6f38145027e37ba6f3cde70292394a714ce291bad38967128dcca27f1b6c89f86dc9c67091cb4a4e2d8152021401f83a52b8d38ae6ee8e2b028238ca714ce31028238a2712ce25028238b2b5dd6b90cef19dc51f8669148919de33886771a495ae65248c710cf234aab50c01d2d415ade11e803aad6b007401a56b385be1b6a1fdc02f07f6213ab58d2a104fd46060bc837523015abe25f931ead5b191410756ab8ade04d2b54c7bd05c95a9e14782b905c95a9630d81e8ad474a847f956a1845e00caa07c38f281d5a7e00c8034ad3b030c07c4c87896a321ab4dc44b0b0d5a66183836aad2f05ec099569586860ecab49d07f265940de15f903727811d161608744ad2337446e587a91b9d5a3e00983eead1b011415c968b851640e2b44c2b905d95a1e25a849aad0b06bc16a820cad0712f41e38418ad03091c01f567f8c564cb43d288690cf959f68d684012cf7002400688a2acb312cc25385d4a70317a4b2c47458e8a4e02b3cc2f7055d59de3348638aceb0b7410956738b12163425f83c1191e57b2b38c0e3066959be049966da68200da904c5a9241159ae25084d6acd34f8c00b80d50661599e2f9840d0cc15096273855b284a143ab32c70321361b94a6556638e1a1b1c39d52ab8df216242c683cf15a944de955873e86af0ce4b05913706ad3bd67848ef51c223fcc1478ee2acc33dac28e565f82020ecab2ec195074f0e9c1d948b390c222cab2dc2f727215966342861eacaf077c8b5565588d6161ab29c38710ed586e2f0885710e2586c306527181c240249385651abda02fc00b564f948e1ae4509564d90a6207c43b86130652144ab25c27b04de013ab24c09b09ad431e01590c6ac8f408410856458c961702b21c1e3201e3fca816c243205943ae054818121d5590616a8084ac7f12a41dd83fe836f0a0c13f81b70d594df605f937ca58302a496053fb8d524feab1ec5eb0d5d58ee0ee8622ac73024c01b56378be2470aa68c12929a113be277852eac6b1abc13091b6ac67112c3565631822e429ab17c30507060daa83ec091031241f401a562d88423c82b15c7db06d158a630d8686ac4f16ac65356258b4e49eab11c5a10a29587e3629028ac3b223c1e995eaa55b4ab4396561ba82606ecb0cc261055d585640f9342ac274dd43115611a38609dcab6560f85b24a8499853b9a01a079a3a6c1a10e9a4ee29e0c2bf2781552e02c849a8d3f1adc34f54138d6e504a4c1d54b13054bf635b92fc96bf1c1c5af4767854a1d9a453c2bb114d582e19c93b8a6330af43b887bd263141ae318929b20d607dab02c433003e00d2b00c7a10eba57f6019800303e5554e3819552a45f1754917873eabf71c0c43b55ef85f60bcc04255eb90a6184aaf4c1db065d23762cf88dcabc303e41878330abaf076c7e355c785ea0ecaa3cd479187215a465f55bf9a621ae465255b5856a0acc1798286ab5b16ac809542f80a650baad2c07f01021b6aacec6af1dc21992acbd4df05fd56360ef92c4a8974db46d1944b1b7d560e7ac8f37085a36f265cc599197155f61f5861caaf303b400b556b8e420814ae15557813a017aaa4c5ed07d21872aa2c3bf0c39550603c81971c0954fe312861f0bda0fb2a9ec5932a8154ee0fe81b8967f1c2c59f553782ca0132a9ac6550dfd54ce085825caa53161c2c6919302f6021254fca9f0b32167c61255278e4219825d6cb8317594fe63908f6b27f1547627984f70275546e2f781d70c3d544e069815eaa235214143550f862a04ea66ed58719ba3402a86d441002d542600b81252bd9541e27d83d0a0c31c8c830550596624e145a354ff8b5a41a263ccc79289146fe13291bea9fb0c2492f549b8b4e1cfa820c3e909ea148a5f7cbef1812)) (q (ReplayFast.packedGroup 6 0x2e21384b11106432c202800b1bb216bc1468ddeaa4b549433e57578c520eec34e889921ba200c294906d1bba495421681051a715bb60168773114620140068456a6d301149b4569382c2059cb498ddea51f58043c88189027a218c19c8dd32dda01140218dcf1b8e02fc94756ed909e228c3ab8003273543f602280471b9e376425a926490c707dc450905d00025bb2340d1031bc21a0421494d28d03440c6f082190c6212c487e80971b9204346ee872b0d02218c3f7905d2ead43f616482192eb243f210cc2250432088c6f08dcb1a725abc8818ddaad5f0884b5797592ebb1eec9e057598c6212c4836907f2eaf1004006932aad5f4df4b24cd392b6f108ca69c1051bb94df604d82c90446492e21393ee990f12346435057812e059c8c54583a0ae373c3cd87a50fd21b3c349869d1bb2160c7ed50578986060416b926506ea029498e854d231e49441a397512d61135e032862b044a1e6c3d287e920ae1a4c34e8dd909ae3f6a82bc2250576450425384b31bb6377c82b8003034a373c16b90eb2eae34e282bc62b044a0aec82b81f2a31718ac11282bb107e011402180071b9e371c7e981f306ea0b5c14487a505061fa47d3c6930d9d20fe15d802d11461dc481c819f034a210c1448dcf0d9e492c7f9869306e23f7226bc22502c201cc26b84cb101a49bc6e4816302ce3e9a406c3c7097a18ac3628225057649946e7879b0f4a41743f487570d9e1a4ca69848d1baa467441f8d3889af18ac03981610576376c56a8dd7097a0f1c26b91871ba620349328dcf0f361e9440d87e92c921b3c23b869308dd461e0b681691f4f377c2c18dc689af0f1c25e8fa708ea11dc34984d72282210c40c480d9bb62b546eb82e30cce07b44068dc702c605ac6e48ddf0a9a0294081825d1bba481c8bdcf6d1491203631580730b06377c0b38dc9017e066c9478dcf0f361e9440d85b38b6613623d7c001000e45ea3b4c04709421da21dec18302c60bae6e3815f26f90a3625f8161271e371c0b481631ba6372416d819d0109002e1dd8dd9076e3754005800500120ed456a8de1057e026c251802f0ee601dc3b890c910361fa43be87af08ee136414686cf0c4e18c46e682eb1bbe5abc9c7856f1b8e461c08f8dcb06c2495c6e78ee125520a2410b95b685d7026c26c82bf0b96227439c8ddd1b92374c08682db1a724a74863822f1b950a362cd83bb076e0ef4004809b094600bc69986b90912201c406886b107a1a8c14682ea95ab2b5411d93c095ab18a421282bf0136128c3dd87b70f7e41b43ff881b24aa10148c5964909b20ed41dd85ad0d2611dc6ec8ad51bbd22b66e882bf042e026c21397591bc222b4badc7f70ebe49540028036aeb30afc04d8217084e4fbc6e682451b960074babc75b006d0fee021817d2eae34e408281011bba3724211842902c6376c6f080a922063e7c25c90e924ca372c10b824b1ba2373c1458dcd0576025c85e879b07f61edababc17d0856109c6ee8ddb2d2714f489e567f9f62086c6e55363834a4d8c6eb822126554d8e0d282c91f5e372c10c828b03e6189c90f8dd90d3a09a483187b9020242f46e45263aeaa104241fcde31f2e15346ef883f10f31ce46e9483f9bc63e5c2a68ddf096615046ee8f9b0c4e149c25b80a902fa49946e782c510f215bc931864b220637346e581a5020237240b385cd0b6e086c9b1883ea4c7378c0be80a9096e49946e782c51f2e15346ef84b30a8237747cd86270a923f346f0808505b60b446e694e71ba206942f8822503e61e943f486cf0d3a376494b94d3017e123480a8dd51b96181c21a967e90f3378c0be80a9096e49946e782c51f2e15346ef84b31f36189c43c8de1010a0b6c1688dcd29ce37440d285f1044a11d40f98dd90f4a1a743f4914090f3378c0be80a9096e49946e782c51f2e15346ef84b31f36189c32591030c7a37346e592631bb21a74367821b2d2621e2baac54d2ea71ce46ef5161894e025411c9161007518ee320863aaea3014c0af574f81c24892ba6c51f1f8248922a5c54b1b46109c78f454b883610846da453f8a7e14d437f45458a8a152c8104213ae9a084ab3bc5df2ced5d3636b825eae97154437f5749ae9238fc23f8ddaae93120c23c8dd8a22b025488a8e86ae8f128c2e9842309b14abe04492aeacd711e4743869d102a20042294e8788f259aa6b2d2a9143a0aca11ac2351d0e08fc6b24235846608d46c0574586fe05e41bc5743843e08ac6b851d389d2474c2bc57418b32167447c573f818a04cab9ec70725d148ae9159384ae77109c20d8da6ae730fc41e08498ae6f10c47975735a4220fcab99c4f12ac55cc60ef938082a303340a84e2b89ce156c2874deb9bd638aa984c70326114de637b86fb0cb54166102825c9c53012c24541158cce10b49bc41138226045482c4ded828a37b26f4cde91c514f3e37b93ce8c0f372c3038dd49ae735cc34e8d82ae5f41b4200572d802a004c18d572b83b63e329bac3eb26ea47b2b94d72912a616644a757298b3a16845ff5727802613fcb92c58d2d2e161ab91d57725f95c8633a950aae3f263c2cc89acae3b16742cc898692a35c74604859d12a15c762cb859112a55c6e0cc80e1247d5c66b8b827328cd5c5e00b81312bd95c562f5801304ee0c648e190fb06fe1304098846cae2709dc9c897118566) (ReplayFast.packedGroup 6 0x92412286451a7237447018dcb003a5ef46eb84272eca1d743c897bf2ed6131c6e497011bbd5efe16e86dcaf7b007432284cb098a1704bde8dd50d2610ccbb287570f4e1fac92b8dcf278a3764ba484a10772114abdec2dd098a1b62bddc2470496374456a8de0af734f146e75681814e5a02bdbc7391bc55ed6125803eaf6710c461657b188725ebe20983bf1ba95eb68748dd0a1a318b43158dd721a2378a931cde30106103493157ab842e088c01f8d38af533ecc6ef5797855a0a2c11789c0aeef13846ed460782ca0ba61a18dd2814b195c6eb86451bc2021c03e807900f6181c69c80a9014a5d8c6ed8dc91ba20ae4145823105d21efc40d97768c0f195c6eb86451bc2021c00e842d046e00dc3ab875f0c0e1ef46e890c38572430a303c0af1bb6181c25184a71bae195c6f14607815637240578ddb010e01e400e8627008a181c6eb91a10a4e19f416182c51ba6378c327865510cf0d0c07c80c1268919f6015884f02c605946e38dd306864942303c0ab1b9202bc6ed808700fa007401580450cae192c6f18de1058a10fc427976502ce5e5c31381bb0eae1d7c82e88672f4e37343258de1046e10fc33e90b90c0d5e9e0d182c1043a07cabd2c0af1bb6128425184a5094e37646eb8ddf1bc60f1c2a695c0a09b413401b57a38942128c2528dd91bae377c2a29682af430ae41459340af3f149c07c579d82ce3724080976b1a715e6e7be8f671bae189c32284052f3310b46f057978a9a377abcac1810d525e4e2c685c6af1f1a4c1435763814e021271dce3b1bbe5e3c2948ddd020637240b3905d00d20cdc01580872ec6374c1a18dcd044e00ec3ae87912f26213c00381f0af27059c043807d00f2437c6ed97918b9e0632bb1c1670fc601a407980eb066e00ac043807920fa4cc44278dd1058e0b2c0578dcd1bc6376c45485cf1bb20634a8c878f2ec6430283ec04300da00046e3839d20fa0d8409e81329c77377cbc785291bba040c82e842707fa376c0578dd1047238ec1d9578f9bbe01a401580872f1e109c6ed926f015e3724bc88dd102ce3764023929526620aecbba8dd2af235e3c21084271baa376c24684daaf1f03cc034819d1b92059c043807d00f21db4bc78ddb015e437cb4a8dccaf1f173c6205763842e08fc1198de12ec6372abc6c08700765ad41138dcb1b9a069c988578180d203cc0578ddb010e01f4a8c90b91bae0eec865842725ba1fe46f0876100765ad410b82271b963734bb1c61b2ec554660578ddb01563724043807d00f23754939960508661d5c3b087eb10364e6426a856f0b9e16fc6ef4e3b866e0d0cbc08dcd1c7607da998c165057a213a991cdd10472060c01880b1021e021c03d939b2d42000c6e596930c364cd46e681a7048a4ee410652dd885a08fc20090e7a1ce00ea454c3431ba60b741a0834900d203ac07783370982021404388a91bba040c6e491091b9e06bc354932325ba4cc43279518a213059402282c300ee414c3f3813d22120e746e3836102654c8e3549322af170114161906e9153021c260803105ba155408780ab1ba208e4bbc875d0faa22a46f08645278a1b6494e86932d2101a6bbe8d3900d201d424f80f3066e5e2c6ed84a30942129c6eb8dd91bc642e4b418dd50c4e195cb028dcd0eae089c82e81f6af175df469c806900ea127c07980ef279a375c25797898b8a377a9e6c33721723a3c2088dd50c4e1c848bf801f0682373411393ccaefb0414bbe57818686373407980ef02060414bc18dc91a72377cbc484af09565e02bc4cddf02ce089c0489788a1bf0aec1608dd121be373abc4c4bb05be0cdc04280af1ba20aecbc3c8632f0b189c36e578389761712bbec1012f065df46ed578381e6128c25097819bae5dfe7de8dd8aefb043c077849f1c595dee8408016aef35a840198dcb034e007c00b90811ba93eb6adb809921d237447d688172eef5d1ca6957758686373299bc4c70db53eb62508099005e011cb5693371bbe059c7d6533789420eec83684010c4e58fc293933702ca058c6e98dc724a20d0c6e68631228e378a99bd6ad09420eec83684010c4e02640178047109e1edcbba8dcb1f5e01ec99793371b995dd6017804709420b8c1dd906d0802189c0c1822d206e378c8a383b2aee7011c2128de121d23744b56828d1b920264251802f02ce213cbb956ad856e0ae415d82bf1b9e37346f181af04965ab2bb9c28d1b92173c0b380992ee5026e15d84a3005e026c26384c11bbe376402381011b92059c2e7904eaee71e2c0c65771880218b46f0576b851a00bc6e8809b045e007401b87570fde4174bb58dcd057606849be81f11bc60cdc26384c11bbe376494a963f02d6149c9288dc6aed70a346e8809b045e007401b876110361d7c3de87570fde5dac313976d1bc6131c2608ddf1bb258fcbb7c52902063772bb6cdd1045e026c15f88ad25520ba41458dceaed7127c04d90cb1bb213046f1800b80161362bb4c01d23495d9e0d38dcb007e494e00a81b30362494c0d781bb00fa029405480a71ba20ab40d78dcf051637746ed8dc90ba60054209864b1bc208c44e352538a7e494c208532f834e090c1074f998aaa4cbc6ea8f9f04963784214963f07fe37641da8f98aecb025401b5525aa4a1002bb1c1a727715d861d58dd2aebf026c26c428d884e108c69c810d1bb9))))) (q (q (q (ReplayFast.packedGroup 6 0x109cb1f454589821a9494b41b3a63a15146ef81b1036614fc6ee81af002a104c6f18dcf00fa12f46ec86b50d3a539cbda8d38a9cf172c21e8c58a63b005420a45b38c560b2411581f30f4a206c2d941f98d8a067c00a86270bea4c7419b83132b161c8410485490cba373487482c903f234e482e87571f2e376c04a9605217e37546e5861b22563ef424c531d802203d498680f91bb61534878931d1bbd4c362fa86270d8a005400880f5012a03e4986840f0e3e4a847df902129ce373c6e58dcd21d234e4bd3905d0eae42faab9c3132ae6562abbac02d2ee95f5625384b11bb65f4e8788dd6af8b085c07a82491bc25f1417e90d6af8f0b0c6e757c5898a5f046eb57b3a552373abc8c4a7059641bab1cc02d012a089c19c90e320fe5e2c0b28dc9020644a46ee5157859a455a9cfc2232c71204e31386311b9a092495444d5820237246ee85d32d6a37440b384a5012a13541e3921f273e189c32b8de11b9a10ec468936089ab132c2628dd909aa373432b8413077e375424b9273085e309226ac047094a025401682bb26c24a54313881308260efc6ea9273085e1352b5ac4c501ea5a2e1699762885337340d08dd726561e9483f87f908525a2c6ef852929a55a2e7be8ddb29a64e6604a8dcd1bae068499587a510360404ba38dc8885312c41648631005a101c20280090852377c7be95b71bb510a60808dc902ce41bc0438097020a00fc6e88ddd04a610a46f0531d85a221e2960c2d3210d4636bc58dce806b024401a505184a6091c32f474f896200bc16280450e9e05b479dc3971ba51d3e2138095096200bc1628045109e1d5c79d874f0c62373450e8dcb003a5f1c01b474f808a0b14258802f012a1dcc3fc884f0eae109c3a74f3b805e02543b987f9109e1d5c21386270e9f220c0028034872f02541d58dc902ce4144b80426b859e092417f82890d8a46341fa84bf04d2376486587f120c6200479d86492582373c162869d11321d3c1358361072e04646e98dc7263a5b62960c4bf1bb2432c3fc8761084e025415296b51b953cee954820f0f57373c0cf82c51e7509a604a80f50c4e4b0469c8427273237341678249143a4aa4042820f05fe372c6e784c7097e067c144801d1bc63764162869d04d21eac83d8233006d4e6607a86311bc6131c1698084a58303d40808dc91f5a376425f90d72ec6373416986311bc544ee022968a9efb02a47d948cd85b60eca40acf7d077e0f1cbc88de1258243a46e896ad0202372404b83c71bb2011c1df8dd50792004c07a8ddb092e5d2425081051bba174c21784d5119a20544098801109e4cc49cc81631ba615bc6e3913b0a9a03e4a6b947caf233df41e383bf1baa5e446ed84972e925ecabc8cf7d077e0f1c960c49b25813df62619132843f03d415b82bf2ec637420b8c21f044a372c7d88dd081eb4cd46ed80f5094a05fc6ef40f5af8a4cd46ed80951efa05c46e480f51b9a00b40b082c700ee1e440bf97911bbd3df602181771b8d025604a80991ef95f460d482a505015f2e1139332af6f12bc6eb84b30956378c6ec83c7273d455e15291668daf4a8414340f581ea1b5c6e882471a7205fc8ab8ddf0eba1e440b88dc92e02376c99ac08100f2138236bc6d725bb025c0498f7d9b92040469c46d78dae1eec83d91571a720404171817d07651b5e17180ef01ea4cd47be86d71bae4b746e5825f0c963d9c8618dcea5bb069c93493c71bc51b5e7be8d3922ae41ec01580ef01ea4cd40b0807f02fa374c15e82e52f6e091436b8de10c4e05fc6ef84af20de002496e57b785c603bc07a8dcb04be0a2c6e78f6702fe191487cd7b71bbd3df6be580ef01ea4cd403f8101048637246e593c71bc642f46e781af1efa375c017817d1ba643e414482810d52376402384a926615f2e3ab87b722ae5f2c69c50bd85720a2c85e57cba66a03d41238dd10202372444d97c582fa374a9e3c2bf05d9455e07a91571bc209241228dd11b96024cb50515781ea4cd48ab8dd10482372c00e939b2f95455e0408093233a5adc6ea8441085a37746eb85412171099e6ea8fa31bad03d607a97c51a7103d607a81711b9202440bb8dc702fa374c99a807900fe00cc3ab875f0f4e1ef4077820d2d0a067c0d38dcf1b964f1c13391571ba103d603f801d003e372c6ea81a7041e0834390834101ea5deabe7c64b041d4cd610b8079007e4cd2be6c23b1ba15f1603c803ea66b01fc69c97cd1bc24cd494e97c4a66b5f346f086451bc605f40bf9334af9b08fc69c57cb82e23722b6bc4b1096612b46eb8ddf2dae376299ad7531ba5450615282fe901b4fb420847e9a172375226bc08524ca0adc16d82d11b9e37346e88045034a43440f98093266a1e9426b87e9087e45046ed869d101a37622d9c2c90456127c26184b7097a377c6ed8dd9087e02542d98768af93131420c568182fa03e2033d7c91ba65f2c6e78067056e02bc86b90f1097612d46eb8de31bb218a4b408d3906865a1484b82172ed2372abe4c2bd05965f22be5c2b9058a5f266e88de3015e12ec86b57c7943a5f161198dcaaf8702ac87957c18946007421f97650ec2206c3ab87ef012a5f046f1862909b246848658dd9097e16b46ef57c1803a10fcbb2876110361d5c3f784c1098e37646ef963f0a52377444e97bf82063722b80c0952e015ef610b84cb0496) (q (ReplayFast.packedGroup 6 0x1d46e980b3002237641c0828706c24c5c6ef84c31bae18c41dd83fb08010e066ec8de3093e010c033802d0ee620143b888430d26479c18a85751bbe130c6eb86310d9d0c5624f801308ae11541dc847707de3752162c49f0166004426284c70982375c6ef8dd90aea4c5c1dd831480eb01b46e6802d017e371c02180c100ce02cc008838f02d201d406386df0efa0b1424f84c5098e13043b98dd71bbe37644028575262e0eec1b2838108ad0b1636f877d00ea031c05f8dc702d20e3c0368dcd0086030c0608067002203d43b586270c9a18ec6eb8de10d4e1dbc6e782c50b8e1a4c3548ddf1bb212bc2ba96ec8edf05a403380b3002606941b293690f36047c254879d0ade376483184750d2609b2353c0f5044a08ac6e897631a71171e16286a70d521bfc2c6854f0b8d1dae36e80748a8b5f242a2974a8e8f1534be446df80ea031c05f8dc702d201b46e6802d0086030c0608067002601dc3a38ddf0dbe128c2508dd71bb2153432696828dbf004c06080c300ea02fc6e381690086019c0368dcd005a031c03b80f5093e02143a38ddf0f420e3c0088ddb21da02a46e88d3904461b7c6eb84a91bb21b74313879b1b9e1aa41624747895e375c36fc64d22d9031e07a8087012a021425d8dda80eb03d46f180c7010e025403a808487031a4c1628dce818f378c05f8dc702d201b46e6802d0086019c06383810ee241bc823906d0dbe149cbaa8dd70c62101c006876e8dbf5d4c0368dcd005a02fc6e3804300ce05a41c08771208e004c8b48dd70c620ce49ce93c30432089c6e58dd11f6234e21c0c4b3096212b46ef8dd71bb21534b4140c79bc6189c1c0871f0e42031c6f187391bbe556c364c0f50b89031e05f8dc7071e01b46e680c100ce00441628dcf0672031a1c0cde3017e371c0b4838f00da373401680430186030403380b30026004437f85f1058a373c0d28365070209b434e8dd90d5601dc3be811f0ade3eecba946ab802612cc25384b11bbe19666ed8dd70a9a3e5a1c0c04300ce02cc3d690630efa1dac08f84b1095a15bc6eb8fdb1bb10b161bd8286818f05a41c7802d008609841b2930f07022ddc83f86c920dd01b6075806c80eb376c25c975280db030c0608011042a01b46eb806f8ca2196437f406d81860304008821500de378c313820d017e371c03383f500da0b1469c86ab00ea05ac6ef84bf097237646ed80c711591aae25880b3002202540498ddb1ba212d425c82491bb2377c6f083bb0aea10b420097570fe2373c3bc8801262e0c5622b83612f1d01d603782c51a72378c258802f042e189c0218074858b378c258802f07ea085c021810120a237246e88163012e1dc4161c7bd278d01b606180c1002208540378de3041a03d4042806d1a725eec0548dda80db03d4042808701860304008821500de378c258802f041a085c31380bf1b8e010c033806d00eb1d2481a842d003a37841228dca80db03d4042816b02c6377c6e4926f251222b2033c011056e01b403a8de300ce085406082c280cf01d46f1806d062a019c161c0c300dd019e03a8de300da0adc008820f00ce374415e82e880cf03d450e82470492372c69c8de12f8a019c6ed40c79bae085410690970c4e085c82882491b9634e4bb48de080eb0afc6e882cb1ba61b1403a8dd700da0adc00880f5018e08541069097042e41441248dcb1a7237840338ddb05fa5f0488640c78596374c1a1806c80eb01d403680c71bb20b141618de2858b004c00892690cae1a9418a86de85870adc07a80c71bb212f4042806d00220afc6e882c305fa0832161c0c71bb212f403a82c51b9e1aac00983151019031e03680c705d20c5403a806d00260b2c1618de31b9e195c35386dfa7da5f22063c44b00ea01b415b8011042a49a48cd407580da0adc059801101ea01d46f182cb058a0afc6e98dcf1ba2501c7f8837506c20a946e38dcb018e083410b824905f2091c6f080851a72019c00e8ddb087e5f04bb28dd70eae130c25e87771bbe4c5c6ec40c780da01d46f182c51b9e501c165839f1ba501d6008806d056e01d410a80bf01860d241a18dd32c1e5f1a052c4272ee634e203ac0a5098a375c2608dd90776131c6ef84bb1bb601b403a80b30026189c3228de1084a10043f887790dbe0d84af2931700de031c6e346df80da0adc00882871b9e0b0c86c8dd2814b01b415b801101ea021436f82871b9e0ae41618dd11ba61b640528dcb0686425a36fc2b700da004caf280c30dbe01be327953480db0adc6e682c91bc601b436d8dcd0582373c1638dd300de0dd4009806d0592378c00880f50d4e1d1c6ef877b0a9e51123bdd7950a02171a3a3cdcd0582373c1648de30d52376434982c71ba601bc1ba8dc706c20aec6e8806d23b23724a738ddb00ea01c405980130b9e15d498b8781100a211422b85b70776149cae08dd680df373415d8dd101ea0adc03682c71ba602141608dcf00220bec7f9406d9b9a0b046e782c71ba60b246f182b7002203d403683a9050e0c543538347268901b61648de3098237642628dd70776131c6ef94e71bb60b046e782bb1ba20b1c6e9807500de01b4059801306c257941ba8dc70aea4c5c3bd878120da201422b869326d6372c0d08747003a34e487497732ee1539e1648de301ea12ec86f531d8a4e172c2e78ddd1b9215040808dd71a72) (ReplayFast.packedGroup 6 0x376c427867d06ce37221c0c42d24a90d9e265926f0fd61fbc07a816d1bbe040c25c8ddd2c8210ac6e7963f1132149c7da436381ea1d7c3de808521ae0b746e88de325ba08f49e34315815e4b0210cd7611b91047e3188219018f46b4b3d8406812f12dc6ed4077a116371a037c06f006d01d6111939f00df000c0f8406d84561ebc450406780ce02cc00980bf0182030c6e3804300da025c0378de305a60b7c16c82dd1ba2374c6e78dcd25ba0d94016807700ea375c3a38ddf0a8a376498b84ab20b501d6036806f1bc60b4c6e882dd1b9a088416f8dd305b2373c8ad806d00de378c16e8dcd005a02fc6e382df1ba60b646e78365034a0b4c6e892dd012e020c02180670166004c3ce907f20c61de4837826d023e12a4349807480ef01b40378de305ba373416c8dcf034a0b4c6e892dd05be374c04180bf1b8e030c06080670c4e193431d8dd71bc208943b7877f03e501be036806f1ba20b4416682cf1ba6373c6e680770f3a031c3138339261d031e03b879d00da01bc6e882cf1b9a0b446e982cd1b9e031c6eb83391125031e0368083207901de05f8dc700da01bc6e882d11ba60b346e78365059e37340d280970106019c059801320c61de4136811f0d261a7403ac56f08ea3762037c06d0106030c0608013002201d46e680771bae031c037841901ee0842063c0771bae01d46e6806d0106004c101841280ef02cc05f8dc700da01d46e682db1ba60b546e78365012e4b740218067018e34e401584b100ee1df408f856f04720b8c81b87391bb60ecc162cf9d1bbd031e03680751b9a0b6c08095f880eb01b403d97ab25ba025c0368083017e371c0218067002601d46ef84b3018e34e41628dd7229e4b749b48dcf05ae4e746e942c5a5ba18c49b08dcb2d5e1a046ed40c7812e00b405f8dc70086019c3b89047018e375c99580032069031e0368083018d047600f97ae818f004c076841080eb004c03a84a70962196203ac02d25ba025c03680bf1b8e010c06180c100ce004c3b8904700ea374c04b80bf1b8e010c0368083002644cc6eb8631273901d696e808300f60b5c8c58dcf1bc206949b1932b1a7201d46eb409780da020c03d80bf1b8e030c060801300e605ac0b181691bbe37246e98fb90202476416d8de31a7237446e6822300ea375c9be977680eb03d426b854d1bc23f2420c406d817e371c0098097062a375c036816b2266377a036c0f5012e02141628dc924de04746f197c31ba2129c063808700ea374c0368dcd017e371c0218363107d0b1608e8de30d560b121b1c3151bae025c009914e858b02fc6e38163012e0c546eb8013229e01b46e6802d017e371c021806701ea025c04280870ee2210c03b877d058a376408e8de3018e01d46e980b30026228419b83a906c2047c2b78fa708e90c5608e8de3018e03d404b8085010e01d46e9806d1b9a00b405f8dc70086019c059863109620d8c6e4816300ee0c5445091ad11461df46ef8337001a101c2da9119023d0d8e043810124de0a349f78d38858b04746f184ad01ea025c042808700ea374c0368dcd005a02fc6e3804300ce02cc1b18dd7058a03dc2a683a91bbe0d840b5905b262d0b161b18dd7023a378c256844b018e03d404b8085010e01d46e9806d1b9a02fc6e380c300ce02cc00984190c4e0b14bc98dde86c704746f1806d1b9a18c41b1411d812e1b7407a80bf0182030c03a8dd306ce04746ec86270c9a0d8c6eb411d8d4a1aa408e86fe86cf025c36d4363818e03d404b8085010e01d46e9806d1b9a02fc6e38067016612a41628ddf062a058c6e4810124de0a349998d38862b00b402187712cfa411c1fd42c5805a010c0b588a100ee0cdc3be83a906c24c5a063c09700da373406180c100261a9c6f080c71f96375a063c0f5012e01b46e682c51bc608646e89763018d0b1606080c3012e01b46e686a71bc218ec36e411d868e4e8204bc097042e01b46e6807d007e031e1138d38812f01b46e68097058a373c24f802d017e371c02180c300ce031c6eb84c3097a13146ef858f1bb2378c0b585750d3a1dc43b98381208e201451990e3062a47ec5a5834f1a25031e0638ddb00da373404b82c51b9e069424f802d017e371c0218067016634cc1dc8de3098e13046ef8dd902d615d405283bb00ee41bc3b988a30efa41b4402862f0c664c5c08e963f08ae11441b183670a561a6487043b9834a127c05f8dc700ce4cac31887a526d21fe40b585c71bbe0eec25f8dd8818f025c1628dcf093e01f403a8dd300da373405f8dc700ce12dc88784b91bae378c6ef863102d64da204bc0751ba601b46e680bf018602540638ddb1bc612dc25c84b51bae163c1dc80971a72024c0488dd10756372204bcdc7012a376c25a8dd90972377c2ba84b71bc604046e480971ba21b7c874865e8dbf04046e480971ba2373404a8ddb096e375c3188a31049a10a46e543b984323744113967f1a710b1624f806d1b9a02fc6e38067058a05ac0b18ddf1b92131c26184b90202378c6eb8ddb1a7218c414697ca858b127c03a8dd300da373401680bf1b8e010c03380770ee241bc3b9877d208e41b440282c51bc60ee425e84b51bae376c31885c7001a4cac10c83ad1ba1171e24f8401110659221dcc0bf1b8e010c033849f00da373401680770efa1dcc40282c51bc641bc8368771208e))) (q (q (ReplayFast.packedGroup 6 0x1dcc6eb82ed0f7e206c0828ddd08765d7c44e8ddf0a9a5df407c42eda5ba0bb23b9c2bb09461094316975f102e41b483f91488087534c33380431bb613746f180a91efa377c1de91031b9604046e480f50b9a1dcc25b90e91ba208b43bb87930f7a42f46e7873924ca374a3b9c0430ee6376a3bbd2dd03191dce33384dd1bc6440c6e580a9007e085c1258428877b04046e4816705d73df46ef404385d604046e4804302ce377c2a68dd71f5a0ef46ec43ff89825a2a175c7731bb604041ff8dd71b923eb46ec80431b92059c0b182eb1bbd1dce1ff8dd700ce03d407c977d020a377433381011b92440c26e8dcb1bc63df46ef81670b9a14a48748dd125ba08b40c684290f1e41b47cc43ff80ce03d407c81011b9220546ef81670086376c25b8e2c80875eb43b596ad05c604046e4809500ce03d41ff8dd7102a06346ef878b094a010c7de80f91bb24a54bba83b2808704046e4818d0f165ab417180f30aa21524021884f005a37341d9824b2da9010e02280431b9e371c3b7d08b07650ffeadb81011b92128c017876b2d5a02541ff8009209d1dae0808dc90ba6534a1ffc1011b923eb46ec80670ede3754988819f094600bcb5680f50ee641b483f83ff0a4e03e419b876b1faa37323b9c09511a241ba3b7c105083604046e48fad1bb2128c01796ad012a37742e9876f031a37343c7878b04425d64427967d1bc6011431397b88edf04046e48ddd0ba63eb46ec841b0ed7092c03389ff045a372c0d38faf002e01ec1e6939320590296251841b2221026e0808dc9094613042638dd91bbe5dcc2e7975e80df375c6e6806f1b96068404d8de3265641fcbae406f857600bc04a849f00fa019c07a96af1bc613042638dd91bbe011c1dd80a50ed659f43b8884f20de18b4823875720da37841ff979f066e01bc7d78d388ed7059c6e481012ede34e4873963e81370aec17184c11bb2131c6ef80a5008e025424f809b1a720074bb590c70eb7059c6e441af85c6378c2638ddf005e025424f81a7035e372c6e782b92f3a44ea3a3cdd125ba131425e8de31bb21d1c0d381af1b96373c118926c8e8f12f46ec84c31bbe13146f18067042a083c17487471a7204047194747887e1d1a174c16d05d11d1e0158047057e127ca1992730dbf0efc00b46cf8d4a377c2528095143a372c00e8699098a12f46ec86cf1bc210fc11b8037222a1d846ea881b077e13642e58ddd0a821052367c24903665f3a352c4c32236493c6ee843d012a00541da83bf078e37546ec84a10d4a085c95492bf1b9e59ac6f146a5877e375400f83c71bb2493c6ee843d22291a6607a867d21ad14e63038091066e00ac03380f50d32374416791092faa1a946f18ddb0d56229425184a1094a37746eb8dd91bbe195c29c96828d5708fc1198de11b96191450e46a5815e03d424f90d68d330b8ca07468186c2467a33eca1d1b9600740558dc9015e376c018808700ce19f49ea8217049200cc6f08761087e206c44e867fa30a377a33eca1d1b9600740558dc9015e376c015808700f6181c33e82331bc200cc124907b041e4aa4bd18dcf2f160ba233ec0af1bb602ac6e48607066e28746e5802b010e019c07a8237087e00ec3ab907b0fc60d0c6e9907d2f22378c03497c52f165eca32cd7a11b9d18ce303818c806b00740438035006e372411780ab1ba118be11192dd2181171e96e84d884cf10ac21b82668a8b3e8c6ea452b8bd6188a26ec4d71ba2378425d84cb01ea573c03d926f0152372469c84dd1b9a14ac2a28dcf0b7e171c0b38ddf0a7a5e0a2e3c2bb04724b742e38dd5003e1d6c9cd45c785764b7419b916f1b9606a411c80672622005c6ec83bf1bae12a4bc345bf9ba2372469c8dcd057608e401592dd00ce03d48c280f91bbe149c2a097b702ce375c947876d0c4e108434786871baa163e30d82548a8b135c6e884cb1bc2573c9378dc9015234e425d84dd1b9a0aec11c802b25ba019c0228545066e46146ef97b702ce5a3481a928f1b96007c31396291ba9151626b889f1ba114aeae784cb24de02a408744dd80f6191436e44d78976115e05784e088330d0c43c43b9a5ba374404883b11b91071669c92dd1ba202546ed808701060b4c16782cd1bc637346e7862b04561e6c3d287f9038a375c1c083bb076e37641adcdd503f3123426e41c59a724b746e882cf1b9a08ac1698de30c560b346e7879b20ba1d5c3d288690f421f541688dd30122372404a8ddb0206377419c83b90e5611041ad867f00720c742fd81c5003e372c0f381f91ba90ee669c83b91b9a4b746e880951bb6021c10b80f52582378c31596bf0f4a1fe417a841883f307e47d1441981ea021c04a8ddb25ba37449608de321e202146eb84b507020eec6ec43b9a5ba374404a8ddb010e03d416792c121da43e21b3c3b906ce373a1dcc4ad07720d0c7b343b98fde03d4313864b0c7e19246eb83bb080e149c43343678f4e1a741b392571b960914b5e4367895a1a743ff8dd106ce189c367436784920d0c9ea4365877612b43f784010c623734313963f0a4e00bc3f587a7008e019c07a83671b9e226434e856f077237441678249041e067c136836106ca0fee09d8dc687731e9c07a92dd24ae213c6e5816d253a377c04185be86cf0eec25687ef080218c46e686272c7e149c017804710264aa46e888ad25ba) (ReplayFast.packedGroup 6 0x5c6167806701ea43c42058ddb002e0824986411d808634e407a811d1b9a1a641678a1d1b9605c411d8dd721e21b3c6ed423b808634e400e91a51bb212d4115d7c11bb504760388de3008634e407a82c9044a436c0428dcf038a1e6c82e8757023a375c258821e823b010c69c97b1008634e408e8036844b0b240218d3901ea020c24f8171043e375c87884c3097a376c6ef8dd9087e1da42d9816b02da06946e38dd31b9e0dd494181a11b95087e216933282e3010c1dc8d3880e3010c69c80f5062a0b4c6ed8085012a10fc26284c11bae376486587f90ec205c40c691a5003a372c50e80711b9906360218d39045608dc6e68a1d1b9505c607a83151bb6010c69c84c11bb213146eb90cb0ff21d8421f809500e2373432a81710d5600da0b8c0431a72019c00f801d013737546e5909700ef069c1a0977a80e3010c69c822b0075010e0388627031a010c1758dd08087087c0c680710c4e01dc6eb81711bc6010c6f080f50946109411282dd010a130404d8dd9102e0eecb97418d808637840538dd1047601c40b88de3031a373432a864f008637840538dd10152376c03b8dd7084a128c31381011b9203d43b5975f102e206483687bd080a226c29382ed90ce374a0c6c0771bae010c1768de080e301dc6eb80431bc201c46e6818d05db01ec03e80a701521a9c6e88ddb0ed61dca0c6c0771bae010c6f080711b9a18b40b88de30202372407a8225031a3742112cdcd00ee05c46f180431bc203d411282ed010a12ec0378dda85db010c6f0822500ee375c31681711bc604046e482d905be373c6e9879b1fa2226a175c0771bae05c46f180431bc204046e480f5031b0c5416983ff1bb602146ec80950946109426383bb1bbe10040b385cf0fea1e440c6407182e2378c03881011b920b74b3a92a9265e181c6e78dcb007e011403b8dd7005e010c6f08087014e02a46e88ddb05720a2c11884a3207101de0b88de300e201dc17583bd1b960bb46e69253257d0bb60218de102e2378cb5a82ed1ba10ef617580431bc205c46f196b51ba201dc03d932f1b9a0bb615d8225077a20643de82ec877b0bac0218de102e2378cb5a8dd100ee02a46ed92dd098a0ef420942eb808637840b88de32d6a374403b80a91bb64b7403386270cae373415d822505d61eec3df907f103607cc0cf8017077b0efc1e38dd51bb210c474342eb82e2378cb5a8dd10086378432b8dcd044a0aec176417180e2010c6f081710c4e18ac6e682eb1b964cbc03d803e85d7010c6f081710c52375c3158dcd0c4e01c403b807b24a6083a0b8c171043f376c0388f9e82e305c46eb80431bc22b541758dd082e305c403e807682e3010c6f0821f2f9a087c0218de101ea029c86b81711b99087e07a821f1b9a0ef46e880a721ad0ef6038821f1b9a5d9c0808dc90852377c1de8dd302ca3df46ed84a700e2376c45f88bd206d0ef603881011b920b6c875820d1bb6181cbba84a7077910a603881011b9203d425981670e72374c16d8085041a02a4bba8ddb077b22fc81b421f843e377c43c84b3008637840808dc901ea415c6e882d12ec5087e10f81011b920ef4039816502c6374c2c18dc6877b087c1758dd125ba0bb401680670f761edc83f91a903e637640cf83c7002d0bae0538077807e01c61de8dd1014e01c404a8ddb1f42085c1de8dd1049a372c12380f500e202546ed83150852378a038c3bd1ba209346e582471b9a06840538217008637840808dc900ce03d41759763093e135403894e705920b1c1608ddb1bc6374c6e796b507fe131c8688dd71bb2377c21283bb0b9e10043fa87f71082411c0fa83372f3e16dc2ba807689ab010c6f080f5077a37441759763093e091c6e682170202372426a8de3062a5ad42638ddb1bae377c212862d02ce59f226ac0431bc203d41de8dd105d65d8c24f82471b9a00b41268dcb042e04046e4862b265a41fc26a906f02ce377c25c81050986376c9cc8ddc89ab37846e6862b0d8a011c4748dd9097a197a175c3bd1ba2091c6e68217008637840808dc9056e0b4c16882cd1bc6374c6e7862b02ca4da425384b305d6376a1dec2170086378407a92dd09aa376c0548683096e021415b86811bc61de41218dcd005a18ac1de8815278e377c3dd87bd096641fc8d587708ef31a046f184d51bb602a407a8683096e021417182170202372c3bc88cd1b991de60218de1056e4b740808dc90c5606840f98fd320fe0a2c3dd8dcf11360b5c6e946818202372426a8ddb015203d434184b7010a0b7c6e9816505ba373416c8dcf034a0adc10b806706721e7c0f888a71b8e1e8409e87e70d0204ca341c4d51bb6375c34180a90086378407a862d0c5237346f182dd210d1a0e6eb84d51bb602a410b804301ea1de43418045008e23a46e78dd9096a0214b2082d90cbd1de625782ea8d0704046e486831ba600bc05492dd26621edc9e395cf1bc51a0e01780a925ba04046e480f521fa443c6f182bf09620bb43dc87b71002213c0b381631bbe371c7d284b9271e15bc9328dd91132373a26ac76b020237243bc8dcd0486372c0218de125ba085c0828ddd08761cac26a8dd72e8e205c40c87d310ca1ef41af868303860bba26ac0431bc2377421d81011b9220546ef84a502ce135446888cf0ef740dc6f147798086378410b81011b92019c07a82bb0ed6)) (q (ReplayFast.packedGroup 6 0x108404a91a2835f378c2588dcf008a0b8c0218d3908961a7435a809513ca28142108dd5035e372c156828b139106be96e80431a7200ac033861b2ef6079c0f2830b051227cc1c89038812b010c11c8d3880e300e40218d3901ea01c46ed90651bb206bc6eb8239012906be0388ddb01ea43ba04ac0711bb65ea40388ddb0072010c69c8095085a10ac26e8ddd1bc606bc0b397be835f0afc96e80431a7200ac8d487b7278d0256254804700e2376c01c92dd008634e404a8de109ba378c15f81af0e92431c313801d253a372a0d7c0431a7205b46e9836702d71d5c01d409580724b740218d3901ea021425d8de305865d6a038c03925ba0b8c0218d39005603d40388de1047a021424f80950e8e375c56a8de3035e131c26082151bbe3764174804706864c646e94095808634e46f0843f007208f403380f5012a375c2078a07040a03e204ac627008634e401c823d25ba2b546f184c10da2376486587f70f7a5a241778dcf05123fc2038c03905c6010c69c80711bae025431386451bc622b415f800b0472025e96e80431a720294002801f003a220c6ea8dcb0fee186c0d387bd21ca0792005c4a3008634e421392dd0eae1d843f7881b001502560388dd700720b8c0218d3901ea4a746e5801d045e02943af87bd2eda025410781af010902560388dd700720b8c94e8dcb008634e4117801d014a1d7c3de976d2f7a378a038c03925ba010c69c802b0c964c9c3528dcb1bbe007411784a500e2378c0d982bf042a0ba490f8dd9008e40d2038c0f5219d00e60218d391ba200e46f0807102d6376c04a8dcd059e192c3674095808634e4113816b1bb6374404b80431a7203d404a8dcb044a373c3cd905d0eae08ac04282d305a2378c6e984a72c7108ae160804502d6376c6e88071008634e4015849f098658e479d8dde844b08940c68dd0812b05ac6ed8dd100e2025c0218d3901ea0252112c16b1bb637440388097007237840218d3901ea085c12782491b96373404ac0950eae4174bd3932d1b9e378c26290da812b010c69c8095217d05ae6e88fa100e301c4270807101ea05ac86d8dce82d705ac6ec8dd71bb601c407a822521ae3732112c097008634e486587f7208e089c3cd416b9bb601c407a90d71b9a375c04b816b1bc608949fd8dce844b128c0218d39084e025416097ca83975e2c83f930e831b0b348a0416b808634e41648227008634e404a924a80e300e404b8dd700e2020c0b582ff008634e41d88dc9075a08cc1138dd31b96373415290970a72373a0b5c0971bae010c69c816b1bb60254213818d0982376487390ca831b375c0218d39012e05ac6ed803900e2378c0c68dd9097e377c3a78dcf03960a946e5801d014a0ec43ae8dc90f225c020e5c08305fd063624f8dd7012e010c69c816b1bb6109c04a92db0e86378c9958dcd00723784225826b099105ae01c809700e2127c0418de1008634e407a84dd21da12d46f182ff1bbe37640b5801f003a37546e5861b0d2105ae144818d1b9a05ac6e591571b9e1a7443f418d831a1d5c3d381ca82d74cb49c5816a831b0eec0c684070fe2418c0e5c419213a5a143d5418d808634e4bb7939b1b9105ae14481a1039604762fd869080e3020c6f080431a7203d410b824f0492372c6e6801d00e2378c99687a520ba1fe43ab939b1b9202946ed90ed096a377c6ec976f25350296213976480e3010c69c801d00ce03d426e8ddb012a4684213979f066e01c204bc097014a375a04bc627012e376c9458fa3243e126a04bc0431a7200e46f0811d049e372c00e8217012e3734313818d093e130c25e84c51bbe37646f182c9038a37541df8415232605ac21e82198a8237720b5c047012a010c69c806701ea5d94863875702d605b43f78dc71ba615442a4931d0a8204ec1b9851f26521bfc23b861507e507162199114831b010c69c80391bc204741278dcb003a025c6e682170c4e03d42e08dd508665d943ab905d2c16374c1688084814b00e404b8dcd023a0bd40528ddb008634e46f0824f1b96007410b842704d25d946ef87570eba41743c8960b2e0208620b8c69d099612b400f84332e920f8c2fd868a823b025c6e68627023a457417f8de301060b343188dcf1bae17046ea8413243e0ed46ec81711bb6126c9454171895a010c69c8095086659aa08ec039012e373417980a51bb60a243138de1008634e434585fb023a375c31884271bc605c46e582a51f521b5426090fa82e308740d0801d2eca072c3cc875e823b00e431380971b9a02946ed80f5243e0214261811d098a378a08ecddf1bb2128402380431a7200ac164839710f1029607a84dd1bc618c4be940978c4e00e46f08249059e287495482b305fd00e60218d3901ea00e4313818d014a373434c8a1d1b96025c6eb86291bc60c541154097859e010c69c86cf012d029601c80f50c5618b46f18dd705a6433a038d6f5003a413201cc0431a7208fc0388de30cce010c69c80f5023a00e46e6865f044a436c0428dcf038a0b44022879b1ba641fc82e87570076010c69c8439088237546ee912f2dae4a4c6ef4039823a01c46f18667008634e407a90d702e2375c9bc842d014a376c25a84b91bb2377c1dd83810ff21d8420c90971b96007401c40a5808634e42168067012a08ec6e59097034e1c84bbd8dd5014a007c3fc87612ec9) (ReplayFast.packedGroup 6 0x37849da81cb1b9d002e00180ab1b9205940038dd7008634e40578ddb084e019c07a80f900d20cdc043802b0cfa189c8cc97811baa3764bc688a90eae41ec6f187e320fa5e42003c06701ea03e4034800300fa010c69c8007020642e400580b12a325dfa005c06701ea03e4001808700fa010c69c80af279a37447cb8e8f21be0af42f9872105da3732003c0030086001c937810e800f000c021800700163742003c0431a72377421e806701ea03e40348003010e01f411c803b0ec2206c00385c6801702ac08740078b965e22001c0431a7200e401b8dd700e6376c0038003098613146ef8de302ce37240818ddd087a172c8b0400380de01cc6ed80371bae00e40058dcd0576010c69c822300ce03d407c833702321d5c82e81f103ee000c3139683223a37640e28dd4823301bc0398ddb006e375c0218d390072002c6e6822302321fa2037c0731bb601bc01b8dd70016373401c80431a7215042a68ddd1bbe10f42e5862f102e171a003c0731bb601bc01b8dd70072002c6e682bb008634e411192dd01ea047c6e7816b1baa007c2198119218e1d5c023800720ba37640f884bd24ca0ce46e9416b806e375c1df811f1b9e00dc6eb80f502d6104c93280850822374c16c926282d7010c69c802b00724b740058dcd057600dc6eb84bd1bb2088c2618ddf252a41e208fc0731bb601bc01b8dd70072002c6e682bb008634e411192dd005601149b4906f0c4e41ec08c8dd5077e45b43bd4119803e10ccbb2407380de00dc6eb80390016373415d80431a72088c96e802b01ea12dc03984dd010a0b646e78045023241bc9b4907b0c4e46742a2411980e600dc6eb84b701ea021416f811e80e700dc6eb80431a7200e40058dcd04464b7408c86271f46375400f8073100641ec0194073806e375c25b81190c4e104c1da80731bb2378c07a816b023e49946e7869d00de114c23b9130823301cc6ec8de3006e375c25b80f502d6047c9328dcf0d3a002c6e681a500de00e415d80431a72088c033879b0f3a418c400826d06c2137c23b84550ade04641fd416b8072002c6e682bb25ba01cc6ec80431a7200ac6f191a90f6e088c9e3411f9ba612dc07a816d1bbe15342e240739bc601cc6e980371bae5d547de4073806e375c1e384b7008634e401c800b1b9a088c07a92651b9e3e5c90f862703f21e6c6ea905d003e1d5c9cf8437043101be01b8dd7008634e401c800b1b9a088c96e806701ea01a407c85410a9a37746ef84a5096612ac6ed8de31bb2137483284412d6e443c16c87571ba645946e7403780ce03d401b807300de149c03480f8812f12d40fc40378016373401b8ddb012a010c69c803904460aec04b92dd266610ac6ee96932f7d025e0058dcd006e376c04a80390576010c69c822325ba019c07a806f0a4e03e419b8862812b18c404a406f812e12a42578dd900de377a04bc0371bb600e40058dcd0576010c69c822325ba031c08f80958c5a13746f1406f806e376c25c80431a7203d4832806f08420d6a037c0371bb600e40058dcd0576010c69c822325ba4fbc6f184dd05b218b46e7879b0f4a41743fc8757080600149cf403787ea00e40058dcd008634e411180f526fa01bc6f1803727be373a01bc00b1b9a010c69c803904464df46f183f500de00dc6e9807185be443201bc00b1b9a06940218d39084e00e40058dcd0576088c96e803703e241740b5403780160ce46e6400b8072010c69c8071056e0b746f180371bb602546eb80970c4e08e40054097808634e401c92dd00e20adc16e8de305aa373c01b8ddb012a375c21381af1b962b546f082e3115a06cc6ea801f0472010c04b8d38812b00dc6ed807105aa373c16e8de3056e020c01c80431a720254b22864b1baa487c00f84331bb2081c0b8409580e200e401b8ddb05aa373c15b92dd008634e46f0823d087e281c0d782031b96487c04a4097814a1d7c3de93c080172b546f082e3008634e4456800b012d06be00e822f051659b201bc07105aa373c16e8de300724b740218d39006e378411e81af1b961ea486186930d3a1eec6ec907b190e46746ea41af807201c401b8de1008634e411e8067034e02540d793111baa10e450341af808634e411e82dd1bc64b74101921f1bae4f1c21687bd2eb502560d38039008634e411e807105aa373c16e8de30106019c6ec869d06c646746ea8017077e0f146eb86b5085a18a4502820318cd00de03882d51b9e0b746f18039006e375c32590a31f36487c1e58dd90d3a025412293d30682418204acdcf25ba010c69c8dcb045e1ea201bc07105aa0b7401b80951bb2321c1e0848d2c7a0fba04ac07105aa373c16e8de300724b74171869d012a085c1229690812b01c416a8dcf05ba378c34e8037035e00e496e82e3012a5a440d9c1a70c364ee49e9403780e20b746f182db1ba60b546e782b700724b740218d391baa007c2108207036637641b28757047200da103d2dd008634e410b8245006e372c3af828b2d5106ce0218d391baa10840d7807105aa373c01c82e303664f4cbcb8dca8367010c69c8dd50842007c03882dd1bc612c416a8dcf008a0b6c6e982b7007214e46e4823925ba010c69c90c705d2461c16241af80e20b746f184b105aa0b6c6e982b7010600e496e80431a72189c324863f0406082c10381af1bb207e46ea801f076e)))) (q (q (ReplayFast.packedGroup 6 0x30da2d9c5f10bea0a1a2d8c6b30d5a0b6436e45838bd2558a2bac27d0371151e18283830655151616d8214834b06943a245398296175a29bc3091de1137e183888489bb13e48f244d981f60eca26ac6bf0386214c3e195910c1912ce03586f923dd0a6e363829a89631a54b1544ad801a1972255c265236d11562ab80a485873d441148eca846b08d41614453ab5630ec1eb8c7a8853167c83b44198b3655ea202c4f308c65b4429144038ad213342d88fe880d317ac035852b25da06a4154806888031914b3a43ff8e324a9c31c43fba03622bc3ed88331f0a0daa1dec38d070e2a2a1dcc705242d0ede099813902f6161a1c0cda108fa367a1b4c3690702283a1cbd17f08210e06505836907aa28021b4d3bb14150d9e05e949486cb15841fe951f20390d8e35087df06d10d6e18494fd25490cce05c813485df027c02e42eda2fe1052175c50109fe3e4a174c6650cc21b1465842d5a51a3222162c6b3056613049904235845208d2004c009058a19d43378d24858b2bd469542c3846a089c10d8d6e8583025433a9576856f005413f828505b24e5a156c6290a590a3600881e485170a2c76d8eb5043a3712145d7431b0608dc744426d817e53ba135c4f109ea55aa134c6210df60cca133c3df271108ee2f9840d0cb508ae2d08962844b12fc943422399121af4683421fabe233fa10cc3112a1d081e38391be83f336f46e087391b3107ce2a584331b55072e2f885eb0d0d07160578fb2836713cc38592070a4615541e99722828b0c1435b838b03865b8413293dd028a0caa0d7c4f12d8d05c62b591f282db0e3436094e882d70e34360804b0b4653aa08fc6c52c7904662768ae681eb09941838393070a0da2063c0d3247d026e38f86f523de4794091809a815b0e1458240a589ce0f7c2cf850c8137556c2e240958cea184a03ac1810b8901ce13b86b280df4bb41f2806d802e17e413e806b88c61aca034c05b00f6028c7f6828080cf5c7c2d0859d1985010e00b8f6b157100eeaf195d3198500e624a849b006f028c02d40358e0a2e92006c6fb0de60d2a005c1dd2701002662f927f18e1001e36a86dd09821aca002c45d2335000e248805e8003001c0798001000e000c0218d39000a373433e871f0015001600180010156001c0218009000a1fbc0018001015637240578ddb000e149c04380431a72019c21384a3253258fc2028de31bb2189c9e28dcf05821db40b3867e801700143f78003000202bc6ed80070a4e01ec0218d390cfa425c3138dcb003a002c98d85491bae5e94935400b8006010c69c80010cfa189c0578ddb0156001c29382172342002608785411bad00160018001015e376c0038087008634e43ab80051b9a19f438f80091bba150429b8dd72042109c005909d042e00ea005c003000202bc6ed80ab1b92001c0048ddd0a7a377c2e780051b9a1e2c04386328013001c00180431a7200040028dcd0cfa1c7c3ab80af1bb6021c033843d006a581404d40058eae010c69c8227000600040578ddb000e021c0218d39225237742a08dd7084e00ea000c0070002375c2a08ddd1ba2002c6e682bb008634e41118003010e002421e8ddb000a099c3c886272c01002600380011bae15346ef85411bba010c69c8dd10016373400180870c5e1e3c40b80051bb612942e584d8800b001c0008dd70a9a377c2a08ddd1ba2000c0568dc902ce17343bb40019ba2002c6e682bb008634e411180070a4e00043ab87ef20ba0014004809503e6003420140098086000c0ce80b0800b00043ab8dd10016373415d80070a4e010c69c84270856376c6ee80950a7a00246ef4001808634e46e8800b1b9a088c0018087000200ec213842d085649bc6f085bf1bb900060218d391ba2002c6e68223000e149c0018087066e00046ef853d1bba10ac01d40018576010c69c8223000612bc00081671b9249bc14680a500ea00148be87a48003000c04380431a7200ac06380951bb6109c89380010149002e003800300f6019c079800b1bae15242a89021042a103400b400b800e03cc6e88003010e01ec0218d3900161d5cb508dcb034e083410b82452f3200ea005c7ef000e03cc6e88527008634e40058ddf095e00dc15f82b91bc65e6c6e74037808634e46e88003010e01ec004862704264a747b386591b95002625787ef0006021c0218d39005610142038427001249bc3ad884e8017001c293800300f6010c03385470a9e4614810926f051a085425186270809001e0018087008634e403380f501f2001c6eb800b1ba200dc6e68349068208e4bbc87571c76000c03e86c8806f002c6e880071bae019c07a80f90006021c03e80431a72088c01b80951bb6109c01d87570b8a38ea01bc00b1ba20aec0218d390446001c6eb806701ea03e403483370006021c8cc933303ee218c10f8dd5084e41740358de124de1d5c9918dc88017001c6eb806701ea03e403483370006021c0218d39015e376c213800b1ba60d0c6e6822700761d5c82e93d1000601f403d86312f0a378a005c003015637240578ddb000e375c03380f501f201a419b8087008634e4015816500163734163916f1b9600dc31386310c5a378c6f0824f00723754a8c96051bb241ec9e2918c8073186c34540378006021c0218d39058e45bc6e580ab1b9205940578ddb084e00ac8cc806d1baa) (q (ReplayFast.packedGroup 6 0x3adc44787312bd6323275bd2c70e16225c4268a3b09c6176c2d582d49d13401437e80e3061e39f400b8ab900f60bcc16f82d907660ac40cc805c9d0f1bec37b86fd0cc247849bc4bf38d2219825f8c0e3200a1bf428f4a93957615845494bef848a5bea5f2c385070e24425b8c6ad0d660b64b5849ed9f8a0e1c47a89eb86a224f2401c2d71005025680286fd01c60254291495387ae0b023d4d3a30f5236ba04ad007183a401c071900d012a2b9c4a989eb06a22daa4a9c953200e038c19a8e7d201a401437e86f7061e02545738017157207849fb83d3037615a44f6856916da2dd435e867505821b3c38785a72b022dc24f6c71106a227c44f686bd058102564a99005061e39f404a801701c60f4c80286fd200e2ae41f48bf314fa2a145f28c15099e255438092e8812b254c8038c1d200e038c19a8e7d201a401437e830f012a2fa253ec0e3201a40244f7d251199d02561e981bb0ad219d49888017157227bc2cd84cf0d9e025497585a7238a01247fc49ef96da29f438886bf058102562b487030b361af404a82c110ae1c4441e8a65071a24ea4a9d00701c64034802833503760c3c37e8e7d16e63044743871107a62f8c00b8ab907d22fc460686bd13de0b045418bf10d7a19d41e98555240e3f045f78953071a3f124f7c0e3200e40346088b7315ce27ba743c0e31b0539f618690049b970fac9bb46798716372a10ec5df0cf2087272ac5d9288938ee2f781a70c3d38ce97e869fa4361a7a716cde11635378ea0382ae9bc30d3c5c54ddf962e0d3c5c24dddab5e34c253acb3b14ea2d1a6edcf25045a0da26ecc4a7206d29fe529838314fd2b4eb5c8ad318c619ec51f4dd78b9a4ef22e9ce7d0ba63d526eacd2328ee33026e9c1711ba3041c1d94dcfa2fe59a220fc41f2e6d37367928f3908363d426e5c63f019a204a505cf371e9e10947ac42438486069c5058fb102025a526e4c21906f204ea6e3c1771aea0cca6d5cd1711b233aa6cfc7030e0a33226c1cf6b0a4534f669e96689aeb1bfc6b7c50109fe005a69ec3cd29f928962ad8565144934e609f80b5011600843c68fcf009934ce119939a998717ac658c84f0b6118e628c8fb6843b215c3fe88610c1e111410e8638990f01cc26091c298cf07749c085eb291d317e5ab854718212e961c3838312712dde7b3825496cf345c2d68cea969717e413a86ae95eb09dc1584ae783b60cd256ad4511a3d2a96770903f06952a8e417897d0b3a32421b9c17906e65cfa53ac5b5167928c62fb85f90f6d17362b385651525172e2e68e750b965882505c03f00f608322e6c5cd2c4125d62dd922691d30e0c48748d186861512467c453192d23362fb846b0d6922fe1c68a7e851f3b9c70b828f1df122f603f807905fd1f9e3f387a727c5011602282b920dd22b602d8498915722ac64c86c115bd22ae35f86bd154d22a635f86bd1549229e33585df1ca5229613a85f92a75228e231919a872f0e5c33248a18d8a1eb244fc68f238122763818fc291371f6c419836b0dde3dea44cc5971899224e2b2935e910750044db487992c649dc4ba43fb8b560fea434c6b91651219e13096de90cb004c073486397f21af4609484f8da6466a1fdc1170b2e0fea422c1cf002d210e0d181a11d6d21067f280e6811b0234172408981124ae241fcc110b3a256a417c59b0b4626aa413d4b316d105266f788490e0a0f5426785630772176c0a492e6903716644994819a112169ca6d481797a21adc5ec48159ece085416e963c9027209c195480d8a7a463c913480596ba528c69548038dee1bf436b47ffa95626c23fcd41707060e2c4ac47f781825a023fac6fb0dee1bf495094071d7a19723f4d4190fd224ca3f8cf491e9e386c6de87ef88fa4aba3f4d419070e2c123f3c0c502711f7e7bb87bf872642323dec39320251ee6a0f882a8f6f035c00b47af81d64d9a33ec6bd0cf91a6e2ac869a8f5b1c54a9147ab8b26474a3d4c4252e751e9e22f97268f4b0234b5347a18e1a59da3cec01128811dc61c48770895312a469e4799854e57da11dc71f04751e4e15493b28f230224b4f478b8e3e599a3c0c21b2c15055e0ab82ee8eff05dc81d477d8e0a3c0a3bdc70525a51de680d8d748eef1c0496442c9859241aa3b9c7072a011dc635f93dc8edb1adc90e476b8d6e52823b4c59311551d86189958a8ebf0efc1e485228eb730fc2d68c4c8e9f3ef49d484988e931ab435984c527bd1d1e27890091ca91d1615595f48e8706541d94739878212441f7466986ea01e403d947d1d1602e4ba8454b85b21aa48da41f383e6152c2158423083a36820f9c1f30cd210dc2178da88cd33c5c21e8d9c83e707cc78c42ed8de61bec176465b8bbe19a42ad865a8dc7166c1ef85652d9d1b3e2b484191092212c429889129164bea364c5ad245d1aae2d6839320ed1a9e2d5922e8cb7196c9a14143a14e050c904405380a602c2352c4e50a5d1a6e2cc882e8d3308240dc46958e0a4742345cb670e591a0e2cb81170d3515ee27492bb14ea15ea340c5e923d919fe1e98aa28cfb167ca9c465b8dc6182a0f9c1f31e5d196617b94e28c9f15147b383788c7f0334b1146338c1a4b0c2a3462f9a5e1b1c698461588be0f9c24d402b808200ac044934e8c0f059c0b2927a8b8f54a4234943e8b7f0e3402585a31f020a8a2dbc7030e0a) (ReplayFast.packedGroup 6 0x37c0af8159252230cc6eb8a8e9867037cb959751007d2f2e6318c3b258e1c2c1c287350e6619f45c5839324f6169c54c8c2d1796316a115cc711e7608ac2db8fa11f4e2fa45c58c3b0e160c1c6198c5109d251dc2ff4c338726313c619909518a93e9e7d08f3b1f4e51dc61d4fad90ea1f648444fa78b6e2e2c3888be9060e4b1c1c9888f0fb65a646198c3b0ae631427d0cf3b1f3f2fa41c3896c9f3b0e14b958a988ae749ec963888f103e164c9c285730c021dda79dc19901be3cea619d4bf189d08ae1158c3312bd3e6669c8c62986716842cb8c329f0b1b447c0c6d301093df63689325097a466a5c9d2a1050929ee53d8b9315fd3dee07081991e771dfc0ac4a6794ce293a78bc26100d53a2617e82f50109006e071801b0a75309e2cb85a3184525762ca895c984b038c806496592ca168c2ce8c2492cb25942cd895c85f30bc417c808495432a847448c269b63481c28f84f71ff10e061c08db108f2120c6a14f038a3e149427a83ee94f70e0c1c48a7a9de316447f547dda9621f72760c59b21353ae63af93ce98af55848e24191821e064407c4c4598ae157c622426b8df209aa1cbc6f90dfa0e5a0b9c17902e53ade1c5838d149d3a2635e8c2c9cfb1adc6364c8b89ce156c6454d398d7e2a6232dc3df0cb534662d0859912c9181638784e7060e34642ffc5ff0bfa18143bd4d198e1e139c84d872d111e207c26f86012685336e25984e518da178426f4bf1a8c62c3a5f2d01f16292f4e2ee8d4a9797016444791c710a6481427286eb07a6161c3068d4908b606ec22b82b484cf1bac13346e38b3e0f7c37186e50dce4b449c4467d8cfa50425b5c38f2c5d22ae4558b6a82bb0164aa5815d0896515a5d9c5f12b3908ae2c9822a97270e141c18a4e972301641594b8d869e2c3a5bfc01125612a8635e8c6280db0f940364a7d84ee55b40394a35a9a22d22513c0cd25590dd6513837523dd28be26387e4944f118c03586b10be2451a507d1e527d61be4231806b2302162a072cc3d01ca31924f6cd6f2caa005a036c3ef23de04c403649138ca61bfa473c56b240d23961a78b12823f098408f48ab869e2bfa42dc3e50a3904de1ba813687030e0469f485988423b02408c4e70d29202e0f092c48ff7078415a47df87520eca2bdc68f0c39063e38b83932461062e2cc85ab0af501960c7806503151d4e2b7846c8dc71af437145ff8bfe4832355c5930af516beb6e91b88893352c37c91e487f3066c66d43918dfa35bc15cc27d06fd098e428885b0fb21ed43e58144830b13cc7ba416f92420e2c53040458dfe0ddcb58401ba00a0cd4187912317e215ac04a90050dfa2b9c8068ab914fa006c022870115461ffc1c3816f15ba2f446758d17192e1b04089416f870e1c0433a88a91716316c62481138e3a1aaa022d00d17e2401437e8ab915ce29f42b5809512fe22ac02287031a462f7467c871d133e1aaa022c09515ce2fc480286fd157229f4455897f0ad640345e98d19193233b456f8c651366133c025956709161f7c403401b95ce0cd480286fd157229f403183b517e215ac2aa81bb201a025410b891312fe22ac4cf88590ea62f4c47288e71a3232646768adf18ca26cc02580012ace012c267848b101620443fd87b50892110c15182a100364e541fc82b90126098c83d8045022616bc1c8818502dd1d4e80286fd15720cd45738a7d17e225fc2b581bb201a27b43a9899b1586312c6418a0f19cd27b64bf8a7917962e744a68a0f17191d4e381809515ce0cd480286fd157229f44cf897f037627b43a986ab1925283e1eb804b099e4baa4f6c0950d56317242cc8ab0dca27b43068859101e283c5c6871d1895283e4bf8a270e3a266c5618c83141e339a513c97f14f22f2c5ce894d141f012c26783d7091527b65e9871d19d9267e1c283871245244e57390050dfa2ae453e8bf10ad6403438089130e1e1c44adc8bb316fe2e445368943099e0f5c9744913a00a1bf49f8833515ce401437e8ab914fa2fc42aa809503761bec37b8e7d200e25244f6909b133e0e141c38be512260f5c48e49ed991a1cb4b0e8d82933f426c1c2838717ca0b0448e494996e22a8229dc53b200a0c3c73e80e3066a005c82091828f531ea46dc962d1e651d9e2d684e28a7740141878e7d01c6005c3af853b07621d9a47dceb9044e361a3b3c0e3066a14ec15588fb03c2401437e86fb17e22b9c3488767061e39f400b8ab9200e4a0c3578e5715a64034743856b0aaa02540dd80f9231e05846c183d3129218bc7278e231cc634e473f49498e024b1c44788530c263234b29894891f7038ca14453ba00a1bf437d8bf101c60cd40f08ae70d221d9c8068e8727a60c3c73e8017157215ac2aa80950376401c47d8183033204046868d8307a64c44356972515a6267c72b84db0b7a14ec52448fb81c62fc42b59005201a21e63fb83b28ecf038c806833515ce401437b81e10d223a1c9e98e890ece01f489f47679d12038c806833515ce40145f881e10d220c3c73e80170ad61554803803f0fee1d9a29dc53b146a28045078a2f144e133c7f5453b8c263f144f68859070e14ec42688ff10f216a447d499fab2a267c646952d17262f0a3b3ce8727a61bf455c81bb0df61bdc569913f0daa020426384c10ece47141e886b31a1a0ecc93083d30f2605740c18a49258e))) (q (q (ReplayFast.packedGroup 6 0x17bc06e501f80f60172107c20f059e0aba80ec35316c1401e66685991a35289651d8599143d285e69686bb15c519c650b8a070ce231a250bc67b0cde291231cca25142d030e29686670bd2187439080c3077e14de84083412675030e333852d0a6e17a4a8d801701864ff229bd007061214dc29685e90e4245ac0ec8d751562407484086392019401e29b852d0bd21c843339007204e4084ae145378a5a407c2f4853722d5407e803852d0e42199c80f933b204308240f1501fa00e409c29685e90a924ff280ec52d0bd2567a803c52d200b17a495e4def9bde287a7f5c5e927f137562b48dd49fb7496cae74fd58cce552430e86f90de640527e9c1dd04bd39de70d8e5d028239da54ec81f10ee145454e4fd181d647327e7c05d05613eee37d8fba9f9703241dc4fc98cce3f0e31283e723b53eeea4e861e9f73199c7dbd54907d6372c30e85ef0f6d06be2b581ae9f6b3e6c24b4fad8d721134a814fa78716033434a42ad8b5a0ab27d0c70125b13e7e0798f6e9f3b4ec425f8e2c9f03064c09192ee9e7713e4a1b41b7836e1ac24e7c9cf07120e0c4df4f03ab32316273ec30922d615dc1a54e2d89e65b426f7c5990b3e28324e7c9cf070a26f219dc0790675377e27986fe9baf58544574db18b3216b438088751052139c2974a17942e157c50d45b385ae16ca6a9ccb31aa536ae7b5851f0a3a0f943db4c4f8bea313a68cc5c502f61632627c6f90be61edc28f4c3783ce0aba612d14d092930262c985991811209e07080429037168440d452d81e614b233bc0b9027114b600486770cea1c2c62d8ad3040a312439087010cce14b461d8d190ffe3094413838b248e2fa46278d391cfa0bdc2f88c371efa597432e803d1f0134663338c5b189208142968c3b0e4203ac2af85ad01c24d34ab5875f05d1313e2d6859d0e42594c83b88af071e313c3d64cdba8e253ba296c4e70b5a157c296800d071e1fb2296c70b0e42549c32e83f50d8a14b48488d528b7f1b042df40dd81ba005a256c2fd07650d6e075835a85a31c8416882d309591bc620595268cef345c33b901916ba1bc41a98a3e8de3002433b87010e162d749238c13060a08143908667033203cc6318ceb0de2331c070826b02b2057c28f85230e721dfc3338127238a4d3489795268de3139c34d88b50de21eb42ee9092989f1b14256472781b6360a33bcc4f0e4e19dc51f835316ba45ac68c900c8e4f336c62742ad8e4e1cac06684e7246a20747bb8829055a354a68cc721062253bc92080b9035251c49a68d7499b7491c0044c4f95a6002468b89b10b3a304c1c38c4f0e02199c66d80090e5603cc68c80eb269934665b38ad3001208143908c630cce1974a93956b0d8a569420583bf1b56171421881051e45336e1028d2720b2096c17182f703762b74a3a947e991703ac00b4c4f80121c8433385f115a6081432e86d10d8a549c68b89b10b3a03cc6318d171f7a10446d583bf0996133c24a8c96986f199c390820520b2197417a86d1186d204e27380cd1026143a61bc66704ba0bf4547c0ef01092696b8e85a11349259e7d5832e916f2a3c5c5896704562b4c00488b72bae3e6454c900f019230cc624872b0036404461d896d09ce0e3461ac5a10d2930ce807830b065e309e0e88bcb86ce03549b94a8f951e38b2550d403069e2eb2547caa11f321c2c1158a990036404461d896d0b420e34a3b909a92c713ec9b9495f9a322a3c4af495d984e25744b14aa184562e2c1a783511636575c503496784561c045c28aa115a600241a7872b162e0c2caf4900f003648a47cc8a950192035461b89670b420e343c48695191613949b98c42971b323ca334aa1970a1c2c115834f06a22c5c500830b2bd2006c9148f99152a30dc4b385a1071a5b9c84d489b870e0e4cad685ab022e226c45743fb870e0fea547cd191865239635b961a91570e14aa9481988d61ab23adc75b0b5616d4620460580b2056a115c22b18e116de1c98f770fb2404c2d385b72d3117fe2d593468b6f04449d8422b845638b22b9c34f1635137e08b85971f5908ae00d822a89673c0c02c8db0845731c411584b3171a2df2259c5ff0c0a08ac40c8b8b0ae622dc2db88ab07261c2c963867d24f6223c2d387db21125b0c08882610b12139426f85e1069e2c342598b648ae708ac5c588190ae622de1a788268ae708ac30285ff171620642b988ab869e500a2b9c393060e1c2c2db857311c920661158dde8c0b08ac2ff8383163517fe455822b98e230eca3b8bcb187622dc1158a8f17d21c2c631896d0b422e2c1838ad30b6e18142ff8c4909ca20645508f991cfa118cb688ae690330e4c43a90770fb220625e5cbcb187530ce2ce8c34979708ac45b8a8f28ee2fa46318c3b258e223c3ed870b0cfa2e2c84496c3022209844b68c2d1bde12cc73e48b7951e16dc5f488b718762b4c5c5972b1f32066406f8159022242243f087370b32316a45bcbe904562a3c6198555175a2f2c1c98f6f0332037c91484f902be056419a810f0dee0c3c088901504864314aab908904a2117c3f0878b0b0e22dc2d3877898672fa41158a8f0b6e318c61d8b8b0e164b1c33e8393111e30b493d87db0b4e4224b61811104c2336c2c44a8f9f3e2a3c6384bcb8aaa066406f8c33021d2a3e5478ad31f3a2fa2547c22b17d20e145e585550332) (ReplayFast.packedGroup 6 0x21bc10385e92afa2a8c06195bb040e030c0b786cb0e0222244269087069e29845948937099e106497485ad0b560f4c5a1907d1699421e53b8b9b1296133c20c92e90b5a16ac1e98bb7178241f62b5922084d309a48fd902301bb0fa418680dc8957199c43782070bd255f438084ab086a158421d856919ca2b5c648900920f34ba44d544ab90de081c2558a672ce112ae333886f040e17a4abe80c3095627be80480e113dd12ae365870102de2a8c43b887510921f6483c84ab179141e638088750fb20d3c6cecb6514c203d458444ab97b229dc57d894b17362de425584190222045c2d393b1178121be33a80c3040e006c4374115822a4d646ce84311b5141ce2b584f110b634b63db817095ff4f8c06e833094cf077c29d47f5ac5622ba103c7f5040e002c33396cb2be641ac061867b2981081e1038c3b0fea081c33d8a1f0cce299c10380c317560d3c59b420781862bfc5c582070fea34b40ef8351140d41be2cf838d28ee2bba57fcaff009e081c3fa867b018634b40ef8a3b1396279c52392cd13e92bfe57f90058b4216644d54f69ab4a0ea257fc6670fea081c18e867b15fe3da49aa4aff8cf6081c3fa8aff200a077c7e5c907071a272a629ca77071a252a57fc5670cf61fd42f4866715fe077c0ec8a3b120e052450994ed2cd12bfe2b883d315df3f2c19a4a6783be4d52103c72b040d25de63686bb1531081e10380c302de314c5308385009e2c22103cd2d0fea17a4061820714ce25dc8358b6515de013c5aa92cd15fd41ae0618de092ef030c0dd86670c3a0f4c8378b1a840f030c33d8d2d0fea17a4333897728e6081c5b28f6915f62984835859916a941aea9e8b4d0e021cdc1dc87e1019203d40cc933f1611081e1a78bd914ee066410385991791081e35d953d17820ee4064933f02b22de4088820692ef19ec0dd87f50bd2030c380866720d6074ca39906f16ca3da457d893714c254f44bb85a1169a53b439b920d1ade1f8427380f516862c2438f8e54a0df41cc1a786ef17b229dc4a586bb1f4f16847d34eb7869e2ca2696d0050fe9244675b8911071224a20b7c16f1a5a0e3449b497792ee030c90686ef20de41cc594893702922d52839c34f0cf2252a837c701164e0ee41938a61165224dcad88b54a0d7030c33d906393ce0d3caf950618b42166447f48138716204a5adc07f07462d6a82dc5a12a4128e61c68389124d28ce062858c93e728e44f98905113628ca3ffc387070a23ba3fac7f5018622dc569867519d6331c3ff88b71a2e2f4434d88b50f7e21bcaeb8c128fff030c45b8675198e1fd467580c3116e19d443780c3116e19d456e94751bba345c06188b70cea2f4438092cd0b321a6c609888920220e343ff503f871a535281cc67510dd1fd681f90390cce2b4c0ed95d7065e1fd4b3c50578186413633a88b6a07f2b4c81c8c33018608ac33a8ddd17a22b746638c13259a345a81cc0c3204322dc33a80c310dd3fae1a98b169fab199c7438fd3881a4f8a4c2c3e9200521a6a1d89850b262b12107d2a9041d206e4348b648afb17a499d83bf2b8514b640d892d0b3a2cc227ec017239a4182156c3e91fd5030e2be82ad018614b4333965709fa40ea134c1df04d115f62968667018615f41569549209a4702696c31d071205ba5a4c6671b96189406d8fd491b34c042f7950c8ef7166c83987ac8afb03cc156852d0ef619bc6368c49207e0fac61686b90cde178c36382ad0e0234b44b680e1033205640888c5b0b5a166c3d688d92aaa15f4457928d089621dc2798b4907062fa2696c6b90716168c7d68c5109e640823bdc0c30ef60ab429686671a5a40fc1f583e9193a1ae47e9838907060e2c5718c17136a546c81c4fd398d21c041f58c9d07a63f4c070819902be346c02492329fa70fac333905728b60bdc9db8fd2a0af26d464e83d315c64ba42678d1aa07f0ab4061852d207e199caa4904d81d640d281fc6670c4913f62f484fd2a9255aa81cc39f2a110ab629680c3055a1dec81c503d873e0eca3bdc0c30a5a199c390831f840a4cec2f480f32a8a55aa156c2ad063e1dec81f50078cde2a623bdc52d0cce0ab48af831f0ef619bc0798f6d07a61c2c62d8c490b3216b49a18ffb103a18a465ccf770f591dee0798f6d07a61c2c6788d1b200e16b465c431f8a5a199c8af80c30bd603cc390820526760efcab542ad863a030c1568383071640b418f8c01131a0e7c17b897a863f0ab481e80f3063a030c29686671eda40b40ee96c90c4a17741e9831f0cde316c6248c6d28a60c9491c431f8e6a1c2c67884e7063e1dea156d03d055a40fe666866f18750ab60798f6d207a0ab481f502190ea21ac7bb9543204253ea6d8cd6f0b0d0ab6337870b018614b462d8c4918da36c415686bb0d7225b454c8c2d208f0164a2d503f81e63db438580c30a5a199c6788d1b200e16b46d88a1703ba18941e98cb998d232e42128ffaa07b030c29686670e420814aed933b24b65694262808505a6199c3908205267617a407582572a8a40d281dcb610cde2c6a81cd0390cde595c58d5039acae2d82593cb271982166c63d4b278b322c9a81bcb2916ca11345a6502d87120e0c0b7804f151113f633385e9040a1e2c27e902ca06b074c00b502d8cce559400b50218b4e5a6a310cbf70e79030e061867084d3199c31082690bda)) (q (ReplayFast.packedGroup 6 0x4d7c5374a678d722e6a51cc6bb2e110b4616782d08dc7159437144d587121352367c6750d9d26be2af8ef0932b0e1451c401b94ce006a09bc179026d262e00e8d328f3b004c3ce49578e02367a401c37110051fde19f87f6929f13d455c49438e0e593243cc2891de90b1616286ae8efb15bcb66474d805a1d321b2c66f06c905b62d1816c8dcf06a4b21467f87aa1df22e3c4f90b8d1736a8e974c8957024c9a0435784360d5a227c5cd2779036606c8cba84771a142554191889e06448e79019248e25620c8c44f129e064411d8c331ba22f7c1c285cda7ce17342b48aac847706444a78f6e8323296c2f981910e3e30cc206867f06c2037c7c681990476093c5f783b305be05cc1d4423b83323e346198a5b0f1608ec10190972b4a1f7a33fc1911866113c4a780951ba2247c45f86e72e6224720c8ca5b0026253c33f922901be3e340cc856d0322093443c467f889e296c2f9894f0e6a02544ab8dd11286247c45f872d0dce223c48e881f0d0a448433f91fa930f09549db949692af1cd404a830b2bae3f1c8079023128606ec064872d111e207c4c38bc31316255c1c68a96930f1cd44c389951c560e3455e4957903e1cd43998095131626bc1c692f31565253e965801a8dcf17ec373822a917f253c1c388be929f253c1c2891492871c3c3888a6d071a250a48fc91f071a0e144ab491f950e0e1c48f49af95b60e344d749978e162f0a373c7352a161b9caa845718d0a15c24c5c98b1c56265a227c44f1ba357a457395d703b60bdc15794071006374412a509380ae5b6a835c3d10dea1982794cf291e7a10846e14f9d8e3e1bec84993e29edb1bec37b86fd07a251ac3324ded9c5a11bc04092251f390bc610182f104ad113eb98844e996b1bfc840851907d92fb61ec83d717d92e862d38f78889f0254a3a844f203203cc00d870b1c4a3db2227cded003642f45d08ded003638947c681bb0332037c0af8b27217a296c2f9801328ea22dc6ea8cb5089d37b600d9475012a41ac6f68f6ca0d730cc8354f6d9eda426a835c70110ea1f6404a870b20d64e9485150bd809e3892835d06b175542e65e4859d1295428e56b8d1f179203d46075095979216645d55093881a1992848c4f926e5421e65f859d13152e865d080df281532d6206871f2616117c02a960723223ebc8c24ba1930625c43d38a5a928325042d08593128925065d085971281113e04a8bfd1ff2113c43480490e220a84ad0872c94e324342ce8a7098133bac86a8ed497fb21a45fe954f04ca30225feccb504ca2ff42c88bfe889f55642cc844e996b32d465f4a5ba7c6296a837c35120dd40b659b838318012abe4ed838313e926fe1c2838916111ffe3ff88f3071a26fa542c04f205905761e9815c92ab1cd4b13491d923a25541c68a84923b0e141c3891c930f2abc1c68986a05b40b483ecb09070a29824acd07d12b20e14490507d870e0e345444f8180f23e0283ccb530b322cd2837d4b915f529ce539850c94b759a40088a5a939351d4aeb81db05ee2722835ccd1156a03d46004bb18556490a5d1c4ed0b6a1a0a4d2c17d2791249e4d2890b070a249a5cfcb9f17622e8a5cfc5650abe2e7a65eccbd0b3216844d34cbd997a16744c450619356416e2af8998a00f03347154b3d8aca156c59e44df870e137a4cac9871c562652802c38b12953f262ce8e5192960d3c49b4e25a00a26342ce8cc09bdb1c3c3888bb69bcb02dc0874de38cce1bd496f8f6a979b0c0c5bc4bb18ab62ec2508c12f1422162c37e8e00942304bc2c649c99bc60962095c01328ce57b4137812b0109259e1858967201d084e109825c920b24144e4804b14212e5e7128de51bda3942288c6e70e221c342888b972a9a2f325dac70d176924fe49f834f125523c647889bd87160e2447748f191e20e344de437386e605e45cad2250661299653283850706292a532ca6507122bb2268c4d11662167c5924b8f971e2e542cf8ba2970f32ec0e88b86978f2f1c2cc8ba8971f166c2cc8b8e9ee757948d84cbba7c60cba5c3d3e327d20cc249fc93f0b3a168c5ca4aefa0b62e8c2ce8940949b16742cd88f694370c2c7e391b506f1285e03f828114051d2e3a58f7294070e8c8dc49a5871a0e1c526493f927e166c4a34573ae3a269465d4269a0c25d0450d40958cce02542b98009101602542b980090ce20d8450b897712da280c8038a17012a15cc5778c2d142e15cc04a80090ce2077c333902304d21bec61d91d520dd2bbe0048b870ce1280e50b80950ae6280c0044a17812a00242b98667101602542b980090ce20d8433780950ce200242b98a1704d2333250bc66f012a2b8c4da8573001219c450b8b87193a168c1c681df0ace0f545774b8783be41ac7e44a038186199c5c383512b1a280a5dac70f0e222ed2835c30f2045418e0929509075e05625a4c3eb169140ee90c953e8ae7025481d906b012a40ec04a866f01860d3c5ea453b8106083204fc09f0561081e3628ff4812b025410380c3116e15cc134853a98572a641c6896c8ae702542b9809501862e2a437c111029d19ee33d8a8d0d722a5a33dc6bb0d8230aa255c5e92af9025633d80c30cce21bc04a800b2d96418a1b0c1df1f190256333886f040e17a4abe87010956013c04a8435087615a456b9079192102562558361040e0254255804f0cce) (ReplayFast.packedGroup 6 0x179a1b9c03f00f201f405485c51ede15b4b108d2285032b4c00e828107663dbc2b680671af636fc77d80c904722884504835ba2222902140c01d15a6428414090971ede15b46df8ed5044e2922140cad3063a0cdc184872106b245343ea875d039b3dbc2b68f251c3a36fcb7587911ea24db40e3c4b708ad007634a803322d60cbc1868335063a0d6c2fd8685003a3dbc2b681cd020e095410a8f6705ba18bc77e8eb11dda071c6e041cd8ada3dbc19786fd1f8e45ac1d9837321fa162431786d519ba3d6a00ec217065e0c3417a825304920bdc140831d06be1f443cb8f6f0ada18bc36a8eb11b82210c00e81cc86b71a54019916b066a03247e3866704560d6c7b7856d00ce17cc0838255280e37448ad905f052917ce0338335019245ac19783b3134a200cb869083052a456a1adc03322d63f1c11586870d2a296c19a80c9065e199c17a82fd04920bdcaea835b032a02147b7806708163db41e99161199222fc44e435b8492094c17a8217063a0d7c3ea875d22d60cbc37d86f70dfa1a1c7b7856d27922694040933502ee05fc36d85890cca42ac66e81f91dba5bac7a740338d2a077c34381db28ea255c12881d1049e085c18e835f1ede15b403387d30faa1eec3ae85f317d6060c0ca819d00b640fc01983f100260f0c1ad80f8806700cc32181f2a07f312c4b78a9b207e31725f5c10f07660cb40be915117d61c848bc91328be71a54127856d04a2076c0ef868703a2136c99a8fdb17d651b425b8a5b002617cc5f7872101f14586888891d0771456e55b911115bd2fae08793c907660cb41a38d3d229a00e234acbeb0d2a43e68b58c3d9f8e0cd4083803f0fbf01ec03c80a70fbd1a563488beb21f2431434785e9020200fc7d891030486186c0f081d9076601ec03c807d071e59a4b598f6f00ce1274009914f07520c2c8079131019219943848aeb22b6312c4b786951879456e6918cf9194a133c364514f81fa40325f5c69117d60cbc18686f70dfa3f1c87c856d1ede019c8a7935322ae2e4cb3483e700c60a5454d8923156e2b645538a8b070e05228abcfc721861fec157805d00f61b5a8a7cbeb0ada1a448a4c3b1228f0cbc1868fc722d64f24764807921860174ada5141865e0c3426d8f6995720f9cb344beb8d220784aea861b0d1e3dbc2b680671ed207640f0861b17d644cc198810f061e44ee0ca80f8a267032419680d5226207cc625896f187a2a6c34ac4e7071a1a52898c64722112fae2f4900d06121c8455880c901aa13946e394ef225207cc4b78c3d18b22faa894c309221345fc00b4f698ada078426d93351ed24f240ce946d00b65a1a7b4c4db03c2076469e80389d9322f49e44ebf86121c84705c3ad0695355e34881e122ce020c22b48fb91f6355a704ce092621355e89082291aad38261e081d907e108fe11f82271d8e109c76747d7822a3ef447d8df30fae0d7a47dc23f044e23ec76d869d1d91381e1138eda9aef35dc6be4e0385be3da26c2cc5b221225b234fc69f26ad35de6bb841b1af135ee3fb83309a8b0d7c3eb911c9a83089c42cc8590866109c75f485990b23b0a69fcd3f1a8a106c6a04d73a80a27f26abcd731af51ea66be8d571c06361208ac1150f51380e3cf8d969be30d7c3ea875d273602246f84df3811237cc219843f1c1537ce70b84391c0d00ce6f98e03011200cc00f8e08a24f3b7c6c687a51a8944866d98d870d3a37126f9cdb51b1e4f046e04df19be6109c6f8511d9c0602249b78000a2374db49b2474b8df21bd43a54f2d884e3d5a771cf411e5a1a74771511987d6136a10fd5f1043d445637d83d0a2230f64a7092fea21f133c652421f99ca16d410f510997d22e2c44d8c50a0cf020c83350fd830201d404183a88db30b4c36c4ce389ce316261ac01b186a334a62cc5a1070e1a522acc559188e30e42ab8c588ab343f4a10855919c543f6a048cbe8037006cb3850f9abaa430cadf50ef988e30e49168c58a1db347c67a922d19a143ae382883d10ae0f6430586eb2419439ea3b8dd5187543968e692cf260531fe1f594bc92e731fc2cb8972933b166c2ca85a3133943861f590412952360c67e805b00fa028c23a8fee8a53178c36395430a5218d267dccfb1262164c4964cfb8b42165c59747eb89e6335c1e0858c8b4b28342d188fe88a316943f58450934f269c2cb8cfaa1bf23fc2cb8a2ca1b70c443d392cea1b3497c843d34d27f90d96387836488f311e42418e1297771c3c2af909a8c931b1c5ea41b9aa36075c13986490371251e4a3859717752dd69ba8b73a3da035c8e64b6f8bd21a1430e45118a22426a5b6cb6f16e62dd43718b6c95ef2bcc57b86e315e126a684385990b4226a285ec7370fc251524a1c0c92179099e1338942a1a30fac67e8d8282bb4d7c9c280c902b92e568c48b94a19f5c8445b50c383c2430a0cbc1972ea1432e2b59174a18f01e402e50c3865e1bec187830d0c4643061f3801699c315a42b08ce0a17f294c2cc8a58967b431487482b4965b2cf4596855f166142f61e99202a14733f47b596c686cb178c1b24ef586fe5d141994ef1a9ea3e4c7e14d9fa7c60cc266bc4f3288e4ec25ffc04f17fd264e4c9859719ad34ce1f3944c95b717a4b994ab9a6a61892559c4cf16512a5e9ba91ed150f036c8e64a6fa05e5a148dc4a6d9a924c447c84a6b94d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x512c2198e8f1ea11d8e34e8f5c8eb310cc7cb8f508de322fc3c4405b812a25dc378402ba0ce4cd481884e0803b0074015805b039a191e07e8334839b025418e8fb104863dbc2b68ed51df608840e681db229e296c009968107663c4c0838339201e52b460441cd84863b547d88efb0442040401f807900fa02a42e296211475016e015801d012a063402d916b1f8e0cd406481070fbe00fc0c88a5b176a0eac4b8805d1ede516c90792c70d960f4c44781cd2135016e00e818d0056025430d8251220607848628f6f229e127438589710d96426c62983511f9500ae00e802b065e45ac186805b0c8e064412f825b05ea08520abc0fb02ad191e00e802b066a016c07d832f061a45ac04a815782ae0b461d982c38ada26920abd09d1ede15b46df8e791d5e3b544d2898b1e261d5c82e878080b700ac19a80c91f8e45ac00e80950e0206341618f6f05a2064452d8bb5258e223c40f83ab12e2191c0ab87fb241e1b2c1e9805b2135191e17b86cb12b221da1d5c3e7241d0b4600e82c31ede0634015833501923f1c04a82c712e2055c16887fb241e1b2c1e982e18e16426c396935b117d0b461d882c2858f0cbc1868f68858700740c6802b066a0324197830d0dee1bf47e3916b012a1c047b7856d27922694928807f02fe0ecc2c496690dae1c2c4c1920f228e1cb41e983e72cf2223c54e81cd903e016e28a88be8057007404a831d039a077c0f0856d05c200ac0ca819d00b63dbc6df87d7058e3c4c1d88efb04720a04161875d1daa1f5419c8354858f38741d58fdf205e3bec7758d0d0f4a42ec140402b83be07841af8de5012a076418e8f6f1b7e39e41ad8f5106e60ecc78990a105a2059470e8a1d0daa3b547ae8227058e129c0154373866e3f7c1a18ed5044e30221adcef109b50b862b681cd03b207840ef801d012a186c347835b032a067402d8f6f06e617cc1d7849d12e21b2c385909b0eb2190c323864b05c20c2c6e742e1a95a0b84b34840b01091d660f081f318551bc6615909a8be7067402d84db2d0e51b21b9c3b106b715b40e681e103be0d6c1afc9a51d920eca1adc1cd03b200740ef868f0ada3794087832d1ede44c430b80950e420d641d99695071e587c332435983be1a3c39081d90c2e043c1968f6f1b8e3794898861b03c242846ab8ebf03e60b3c17f833b1aea1d6c6de8f4f1c363c8c73b808e839b007404a831d031a07340ca819d1ede15b4049821703b6016c140875d0faa0d5419b8a5b06af004c07c40938ada3dbc6df819507623bec11c8093051a03e4172c31d066e15dc9d98c0881273bec0498239032a0a243eb82c31daa0aec17287bb20f64dbc07d8e48858740bcb428a6f172a4a7c4fa41f981260aec17287bb20f641fcafe41cd803a063404a831d039a06440e8856d05863dbc6df81f91cf10b0e12e88d1076507e610b90a104820bd470e97d1215e302472f833724a107362b68de5003a063404a831d1ede36fc0e693b30aee3bac76a822721aa0cdc19c96811e25073600e8095031a3dbc6df8de5021e0c740ea81cd07663bec4d28239066e5a541cf83a5050e30220e6c289003a02540c68f6f1b7e0cb485082a51c3a3bac02883f107e6453470483bf08ee3d2c95781cd0d3a21f48ca8f5c839b0fc439090970d2901467b78e1d1b7e073479287590ec601444408f5108ee136a0c6c68703221a4200ec18d003a4b140c6833501fa06348b58fc704560cd4064832f061a00740fc8195033a04247b780670586097c12d82f521ae59a410a840b0de24de2161cad31d5e36fc119835b144107e60c6916b1f8e08ac197801d063a0b0c10b825f06be0bd417e82f70faa016c3ae8f6f0ada4f244d28081266a05fc36d887d27ee37cc0fc42c3a2d60cbc186831d15a615b49e489a500fe3dbc789820d1d5e0d5c76a418d831a07640ef801d1ede15b41ac803f048602a4b3494f518e2348c5248ca5099e0b0a1acc56d1ede06340ec81df003a202c18e8373033a016c1d88a491a1a17cc9e9902b257e0cdc04183590c5e51b420b87d51c3e370443e875d0f2117ce2f4856d0c3a17cc3ebc0fb201917ce10680832cd251b41df887d18e10dce0ef837307662694b4a8d0d14910dce6f281d903be202c18e90a11d920cdc1ac87d50eba0b443178a1d0daa387c76b8e7b1b820064113939a85a3202c39082d122520bfc92d935c831b0c740c6821706be1f543ae87d30f76076caea8957003a3dbc2b6806706e6060c0ca819d207e016c3eb81071f62090c8078331295a1bf49f185f300124f3c7de910727ee102c2e2858719ba3d3c2188f228faf06740ca856d1ede085c140800914b61f5c12e8203010a102ca25887d07820f0c882858719ba560a3ebc2f504820214205865f0de3135c43e4373831a0dcc7d883b314b6004c8a796808d2b0fcc1e083bf09323f6c32f45f39c3a3bac3d28efa86e715b40c6801d06e609741d9969513490dce2b68f6f063a063410b835f0faa1d7400e82f505fa428412097d10502002418e8f6f0ada296c087832d1bca4d341b991b929064f24115933502fe569443e83bf0fae07e21b9c9a50de24432140cdbf011238720c6c01d15a60a040ca819d02023dbc2b68dbf031a3bec11c8a48831b2b4c1d5818d23722e5494f8c1c85032b4c00e8373050200747b7856d0c5e1b547ae45e7854a) (q (ReplayFast.packedGroup 6 0x740498241065e1bec187830d1f8e0bdca5782c3050245ac9f1822b0d0e15b41af81f31f7a190c35a42c38a564c4487d4281a6221aca120c093003a0b0c120825d0ada3dbc14082d1033a065452d801306ae084c7b382dd13150d5e7c282032336119c042428183be4164140424186ae15b404982f504820b0c0ed81df003a043c6f2832d075a3dbc2f993c924a2194c99a93cb04564a0443e8fbd0d6517ce0ef948305030024140435f89b6135c9cb42c38126076c0e881df003a093c0e5868705860d5e0ca80fb0ec90b0e1d982d113e634f4114cff30d65024e049801d058643e486281011f62090c01f83b300f601f4054833b0ada3dbc1c7804115a6457c40581d92cd2004c1e083bf034227b48a986e70192022c6b9875b04523b4a045c21f141501067ac96211c3a3bec7a88ed51cf2059c2528041057600b404542c381261a4487c8093007e0764b34914f00f20d5a0e4cca519aa331469141a193164ecc3298ef12969055e6e182271db1024e049916b003a0cbc19a830d0342470456981568343024c197830d061e0074348868f0a564c448f3884f0da206840ce90f283430074049832f0dee1bf434886fb1f8e0c3419a830f0a564c445b882890d1e479c36886450d8a234416391410bf6199c8b5831d05a25c3caf7856d02fe3dbcb6881a10eb61fc20d0c05110b2068410d82c303924e2c3c042c3a0522922049c2c3012603ec80742c3812627cc00e900f01aa194c30b82c303b207848af8e0921f609ec4b585f306bd23d647a89fb138227e438285be93e740f416847d7847e08a43eb42c381260074b8591b924820b0a4e4c0070d5d25ae0f0915f05fe382403e85b091a33ef432191e68c2f1a3c348861703b2024c185801d2cd225ac13d88d1033a065404286d108ce1ab2468c0930d22076430b868f0be607841afc56d06bd17ce807830b0e42371ca7742e59b4a4e1c6d640ab8156565a049c5f305ca00740ca876501aa024c40581d922be382487d91e7117f0b6413f409385ca17cc569809285cb15b42f9810f1bca032419688bf05a20eccb4a838f068e3dbc6868d7305ca202c77891f50dbd0b961968ad3229a0b94a2581d5225122fe2b68de50be6007494188bf0bd63bc44e448bfa506043c6f288bf06be15dc0f280150bf22344a6f8007131522fe94181d505e60bec45f89e5931643fc00348bf93160cb445f86d10c9a4364270887d0455272690890fa9317194c35748d18e42570a3d2c115045517ce468856d0d22186c0f081d9003a1a3c1d88667032a59a43b28f6f01920cb43d2896b1dc20adc0c684db12e217ca4b5d0fb2c7a0f3431d48d1803a23441d986910d1e0b440ec81e1074a34f413f90fa91a30074941856d0d221a3c87d81d903c234f41af48bf8be23eac1e686b291033c9478f843f1b4517ce0f985f290b335ac75284271d351f5e6bc84251af91d9680695e08dbf3efc37f90150bda07922f9c9fd13f6509450445598c36210a045c08b209d0d664f989e483df07bc6be84231af107be215843d1d8507360f78c28831b063411082271b1d06366bf82391d7501466bf8ec5084e3b2a019d28507a10076028818d258a06347e3801d00a200cc2ac81cd1ba2247c19a80c913523774a3a835886b70bdca6e418d803a00cc028818c839b43e40c6c1cd1a61014600e8559135200cc333805104a2094c1978fc7066a1bf437b818d0192296c8ab83ab06b5014601990f9006600747d88101007e453c1d987df071e403c06490ec806700cc028801d0ab217cc8b5832f1f8e0cd412f825b061a032417b82f5042a06444dc8cf719a6306caea8ce28be700742ac856d00a200cc0ef81db1392377414086df1bba17ca36fc1db16b6454480745f392ae15644d4891f04561ddc4448cf719a61a6c690428183b6085c18e8337201a0d543ea875d0502417c850969504b90dce42c8d76806701440198a5b066a03247e38667003a26a42ac818d07560dcc1adc91f06b50dce19786f70dfa0bdc8ab418d831a34c2019c05103be0634019430980560eca028c56d00a20c248b5833501f60d7a1adc6cb06b31ddc4dc8cf719a6139c61a430980a215b400e835906120d7c0ca95e101aa0dcc0ec835b0dbe21f42f982ed15f2187236fca050d2b2e241a88c6e8be717a443e86df0c390dce2b6805106120d7c1ac801d1bba024a184c359003a15642b6900d01920354184869506b634c404a876515f221f46364309a01a0354064801d06120d642b6855900a21c841b981d90bd20d6c558910909ca371c43e8fe112d630e44bb8c5917cd0dce18e8ddd1cfa0dcc6df43598ada0144348835906be0654af0856d00a21a44347835906be186c0ec8667003a26a406487a50be607cc6238c39284a31ba1acc01d11021f5c1ac83b291034034064838f21d901462b6801d00a245ac1978335061a22043488ddd02ad220619786f70dfa45248ab405180a215b400e81e11bba1a44049810f01921a523b2c79118d91a5636a8ddd0d2226a42ac8f5d0c5e1c2c396888f103e31b43c883d30a2a3342028c56d003a07846ee86910126043c0ea82890eca0b4485090971f561a5402847658c4e15b400e8ddd0d22024c087832d1bca1c8469e9129229a3dbc6df8e791e723d2c3b28f249087208c1f84803870e2e8a3d2c32d01aa44c23c8cf251b7e) (ReplayFast.packedGroup 6 0x6348e68f930a7e3ea41df89f323ce33a447a81cd0116381a0eac1d50039016e19681bb27aa1a3c17180d5059e078452091cd1f2a1bfc7d4870900b638248f3838119d20b9447a43818d1e136c2a1887c80b70b3c34784db22be045402d8ce905cb022c7038dc4859f0fcc34641678d1e0cbc21b86fb0c3e0da2000c01b00e2007438f82cf066a0cc484b86fb0002197474382d3098a059cbe1810e82cf150400e4001866a0cc400e830f061a428484b81bb0c4e0b8c26d8527063a1a4430d81e11f3a59a4321915d076a01e4043819d2312461400088f5004227ac4b740219a76089c5cb400180020e046a08d5b14160b9469f816703121294010878f0f1a41b405a84071aa90e060008906859f00741c085e9059e0cb40ec8886859f00741978fd300e2007438f8381065e1bf4167970f061a3f1c2f48d050cca483c988851105f656d40788f848a6b32942678d228a230b4c52094af22a510e634e89048703007438f801b00e20b8c3488369086e425c196878b01aa10e4288822b12ce0e02288c01d09b627cc9a6853e88731a443a59014886f0cbc11a830d213907560ea80170aa245fa0c6ca411046104a038c4db063a006c4b8818d042e01c421c8335201e0cc48fd8ae70376074411586fd0dee1bec1f980090d0e018c08a843704ba487c93489490d5a14446a2862f1b891446288870b0dcd10e626d8103065a077c0e883f30d0e084c12e82db0c9e0ecc11581090881040e1978255061a151426c4071831a006c26d801d0e3e30cc21c8335066247ec57386fb07e608ac03193e3081a541c08a81f317de130408180708873136c00e8439065a309a21cc01d1866097c12a86850c960dce1f9822b048303fc0f9418d8036136c29a8335201e0cc437e86f70df60c3c186818d0d1e4f4c686836903c23e4c0318a07119e0dcc1df915f050a292404a824086e70784347900f09b6233c08a8e0916e20a143308241851e272a0c6c53506620c3437d900f066a006c26d801d087207847ea93e3081a2f9c2ac9507031a083414b808308e209041b98c7106a22e2a2a5c35117590dce40681f28483281c3ff86cb12e2136c0f985550eee29220c6c01d0a6a0cc437d83350036403c37b843903c24f8c2068be70ab2541c031862709b63e742a584c106e609040c6855500e22e542d382e918e101c61d980b100e106360c68bad06a231c21b9c4db140e233c1b98edf0f3641fc82e87bb0eae4474893443989b61a4456983f304563a1c21b8541087114d600d85350ff60cb406a868f27a634341b491cd140e1a3c26d801d0a8627ca330c6711491016e347836912e2136c08a915f13f628244ff856500b50da626d8ad307e60da433087648ff71a3c7e3832f0dfa1bdcb238d0d258a136c56983f304560da4330c8cf1e4114d600d84db003a03543fd832d0e3e4d349b988871f2a069c3488d0d0cc21d9429a89f28ff70cbc1869669065e0c3437d86fd1f8e035400e871f081a2f9c34880fb07665b6460482df0ff6431c1d44c098e3e5a8c16196c117d703fc2a94be7881a3a1a5d1c22b0a8211025cac0fb06621bf437b909897131c7c9a6866496f710ac7ae4a9d808e3762537c493266a38123b1c6731a5d185e7a587631dd50b3e167931a87031d9445b8c6512de30bc54d87030c2d07366c0838103992906041807d05fd285e73a84271ce127ce43e912d088327cc21c8441086a10ec6d04a05a8964db49b8911a839b07345bd414183b217a444340019bd234ec2108de7000228140a08e26910f221c4b18016895f4c7c2d844a5895e12946d44a0b9a9a3542502ce2f084238c22d7d1c30b5e321c892468d8d1a136c4fcc115094527d62f8973293e710e421bc9f3086e10bc6dc49f39b4e10f4790496b881e13224afc68f0c3d247e24a921f0229247635b8a3e919f28ec2678a128ecb22dc504401d803a037c3b2801d201a0cd41988fb1061e0664b4083b2910345ac7e383a88ecb1d9400d856c901701542704765803a1d6606f96e28873220421c8431086636fa21ccdb508723d42373c91f1786247235ac30b1fba285c19946579e4a512c3ac8dbe8c2f06fc2df45f385be197a251c8b718e1007600d801c88f34a0435942dd9f7a4a148f34297ad0a1004b1e40939a5226e460d80931a2509061b982211a82362c6c6841b1b11024e38184de8117514c636401d803a0cd407e8240803b090404981db210607440ef825104863ec410b801d0ada3dbc045895f0be6136c1f982971f7a296c1da846b0eb616f47a78f231da63d6479b862d0946114ca92429789b63e6416e80091df638747a88f2508f22a34617870b052e426a16ec03d05ba296a2f9c03d05a2120e24c835788c2296a045cf6f0ada09440ef808b001238741ab84db07e63d447928483119d0d5e12881df011600247b7856d007a0b44b9c8f511e4a125c20d8fbd1e710b4627084bb272e296a045cfb11ede15b4128803d03b607440ef824314b60b4426d83f305ba3ef423585bd01150b762f8906b081608a43a187488453323c11442d18be211849cb884f0d663e1413f83a30e850906049824122d60cbc9f1830d003a0b7412f825505a206740ca8357102a1a1a16ec093048245ac19793e3061a0c3c37d8fc7003a0bdc17a94af05860a0416e825b042a08ac2b6835f03e63ef432b86b485bb))) (q (ReplayFast.packedGroup 6 0x4fdc7da40218032006c000801d0e3e103c2068457005632ec850832d004207848a6849c80430cb438f8021051a15249b9402b8032007438f801b2e6230cc115802b065e45340e8824f07961102015c01d1fa60062010c32d1f2a02dc36f40198426006c00c81030d1e0004038900f06620c3c3f393e31de21e9c0108093003a00ac7d28b950765024e00d801902061a3c10993d300e2000480783310fce0c3c77893e30f4e0084686822b0df6045443e8e090aaa2b4c3d381bb01aa1acc2d8879325c900868078ad306620c340f2801d0dfa1bdc9f193d303761a3c85082f305f60a940499335038a135c1af9065172a154c2aa80d511f600844db40d5930629241ac870b123a2f0c84d8901070e27c2049d00f04560074198830f0df60454704887d000e024a038c01902061a3c0008071016e3bc2038c2130036006408193d30d1e000456980d500e21c240ab83f11f56128c08a8a050aaa04240ea8d0d076600e41c796fd03422924963888d1eee18820eaca4108ad055e3798ad327a606ec347882302ae34343b281d5047e16bc5248241258e223c4298a4726ae28fa120c5672ded08fe01584d883ab1a3c9e981571a1a1d9400a86f315a6035408a8e0909321e4c14086d503a9055e411801d0de61bd4196868f15a603249e982f305f60a944e48007047e4cd422b81c520ca4c2c1e8898306660f4c9b5822b0482055c47d943528f24b1c447881f0a2a0d445d4424186b23b8c890842b01fe185a11fc823054a0bec17990a10de6035411f8e09093108fe00e9507022a11640428a03045501c600d8213065a0064081868f01aa4f4c000801d229a01c400b90151f5613e411f8d0d0eca281408a8109266a0ecc7ba8fe3005508fe8508a4108ae125ca328fa9034101c68a684fb262a208c5f582e500e1084e00c81030d1e000400e8fc7066a0cbc37e86f7061e591c07d8ef117d64f8c3d382130766060483385c2842708ac569868f046a071491d939703ab2fdc7a08f2d1b89040e00d801900020074081832f204607443438a5b03aa08fc12e82130c9e151404187a706e508fe00e8103065e0cc48118a5b03a20d9caf482f505fa428411f824106be120a120ca1b0d6a4c2c647423fa12e0bf417a86f30d0e0024064821704564a0c3d389830cee090499a84d705a24194015947507a20f4c07f823f059e18bc5bd8f40848308ac34380ff10f90756000801b0032040c8118a5b003a57a48a693150071040e00e830b061a296c3d3805b03be1a1c081825d0426151403f808306ad040e185801d061e1bdc37e8a5b00b6076c15b81df0d0e00240dd87a713061f9c18686fb042e0bd417e909703aa4cd40e284d705a20ea42a994750aaa040c3178edb1dde398c3cf8f1483ab0bf417a81df04561a1c00e81151c120a04343822b10fa1b5404941038e161b9c84d409381e214f4788405b866a040c1d582f50d0e075200cc01d0e3e000400c809304820cc402d81d9035a069c5f9424180020064049801d0dfa1bec187830b1d0e1a4430d8f932a0e1e9c2308459058e115c12042c7803a1c7c16396d906e71d0c1abc3b30b862e52163c01d1c0656941d990851729090674386910c36428424e41918e224e9a049c32f1d0e0b1c3484019803a006c0009731186608ac00c81db03a2016c19886fb061e4f8c15b8093279e4de410181911fb60d5c23c4191822a382414081908127007461981db056e06ecb98871f0cce2fbc36280930d663f6c0c8d25b1159024e61987a72e62112c230819128ea34ac34f809317b5016e1968bca80335cc400e8c3304561c7c19a832f0dfa1bec187830d01f6296c5f587a71f4a006417a82f72b1252bc120805b26f20a0499b424186e60a04120401984aa0ecc101801886e70bd4124933717110b967d98057093501c67df977b0dfe40541e7849480b7125c08a846108be1ad4115401983020ea2000c00101e60072000c4db003a01c400082f500b60064172837303be07441278381079627cc25143cb8a7e0f2cb344381803a0c2c115854113e50dce19781d527ee483c34342e580b6006490f807100020bdc17e82f5003a0b940e88aff08120f2c042837316b63ea4356437380e2000400c801d05ca074457f83bf03be093c26d8ba285cb00742788019065e4fdc2a0851c85c31c2c55189592135006602d807100020bd426d801b003207540ef83f313f1006600d805b00e2000417b82fd00c20bd400e8667049e1a1c1248fc7066a0cbc7ca86f7061e0c34b5882c317d6483c1e9801901e202142dc8d848033007419786f7066a2fac99b8fc7275e03ec0648217063a03c444086cb12e2136c167862f0a6a1ea46f880191c310b3e6ea82e0847f361c6c08d590f3e366a0eac32f04b60c3410a405b8002007402d840d14b5016e000801d186601c426d801b00b65cc40c6c3f30f49016e00e8c3309b6093c342837306690006038801b00021a3c02d8335201e0cc437d830f031a4fdc30e900f06624fdc34784db039b2e8c00e418da50642840dd93d50d1e0b8c16781e1148215ec70490fb0db2063447a88fb0d29063634784db02ce1f5c11f88fb1b7236cc6d78d471b8a360423e86311935059e34784db119e198470b8ee71e8a10e47ab405b80e200049ea868f00360b8c26d801d02ce06ec19690a100b6487c06a81d51482) (q (ReplayFast.packedGroup 6 0x1c645eb46b58e361c74679469fa3fe438234acac30096320a346ccf71a42155c669421184220a5c71d467f93961b0450946778b2223f2338c66722be0252330c53f15d519766488c891eca3202328c9b90b3a3482327cd310d6e34aa323c9bb0b3a348a321c9230b3a2b6231ecd6f08be16342c38d0f02aa44f424c4621889e2adc8758ade8a23158c1dc42138a22188a072c21301c9185e38190cc8b5f063404184ae8af707f4100818c8aef329466a8c710cfe348a06cc0d91949156622686e0851b0a3400b45538cd634722a6c2750451152e574889d15bd150623686b28a7f1b046524535a70a31ea293cd170d7a3242288d08126f513ee396888f10a6184c5e1923724f913161fe87a0814b1cb4447881f10a62f0c91b8cef1936029466544a5871e40a2146cd6f0519128e3298819002d120e16f82d70d5d11f637281d088f3177411544498bbe18da21cc4c70b6110de22f8038885f1afc53b441f86c21afc2b28ab4883b304c35f8a8888271af439b44078e064ada1e5d21f238a450c93c924c877b4c2c23185b08757169c3628448870317c43578ee10cb90dce0108aea86d34ec498f43618d7e2b5a1afc17f27910d6638f909128c90d5e2f8884f08f108fe11f8612866b530c24d43339ade1622198cccf1ff2017c03c813a865b0e3cb0f430f825213fc235858c861b0c342cc8ad4861b513c668430b82aa1632184c6fd22290b961258d2a85a720f41dc920d10ae4bc215bc5f7056e0502168c07b00fa1b72167c1f304a20a3a163d6e72dca5052147c2c72ade0a3c79084231e350b1e6e6841f1e3e109478c428f885e1074799428d88d60f42125c6bd194908a6b8882ae8427084c1148cc884834edc5bb423fa4ea3772115c6b3117e1ab2114c3d507b23262109c3d707b231f20f2c94f02ce5c9423293f283c3177c0e841df9a3a16b467941db9e1636642138f0681bb1bf406e851c83ab0f6473541cd86164f8c15b81cc83a31c0ca6541678026059a0e6c6fb02824f8a0e4caeb071a26ea0d0c7a7002d063613f89c882cf11acb924157849e13620a0c4610d65040e9ed858881bf11a48c940d987be3352049c3b102b501c64548add0d82325a020c3a32795008635f8d2a803b33747af401b95d634c460e8d2317ba4b3466a4001803a03cc0008021003643140cc80df02bd006e000801d170e005400992290332404400d803d01be3e341b0972b060208ac7d781bb1f62090c1d9830902be1e2c1c78ff32aae00240ac9067022251f489288cd08be5134a3a919107a6169c08280410ef222bc42987db0c26040c2b4941480833d7493d862e8043000400e80210082431400d80931f62090c080803f03c207641d9807b00fa02a43ef96690616403c00985ed12c6042c34791251de2187490891e7077e46d40388ce90ce21d8c0b340718d1e01c46388a070a960362038c68f02ce01c406c854b084618bc7a040d99daa088477d4093987a0002020c00101fa47ea010c00100420104080803f0fbe03f480740719df2088476740418002076c17b95d715ce041c1d9807129ba5c34833909302fa4992010c001003a420c06c802115a60794411803f0d2204048c1801b02160c3403c807d01521f7c4218093093a128c20983691b9a152c0e44021800203641218fb1003a09440e88141201e0cc437e83010dee1bec9f1878b003600f4b2f838f02ae4fdc204921f045204040049083220e487c24b897112ae08ac88381050a9a010422780210391055e080800904560c24833908301e204142a985c302ae1e9c1f94157871e37341e8844f097e323c932887908460a3a0a0c0fd00010366323800080e30cbc0008335020e3f1c00e824b04a61a1c7ce83b305be05f41d4400180e240640004071800201c406c81e11f190366000901100e2000400e81990036037c3ac972b247e1a442a084db031901c6000901100020664000807101b2004c0a083b30612037c0af817302b20ea4a3e807b1a66017a0a0c00100e2036400981411de2037c7c68bb102bd05060008071003a050419a833123f6425c3478f9d05a61d140af414181be0002038c001245201c4000801d0616066406f87590766057c078853d02b20ea49f1930700f6464422f805e80e30004038922881ab444c43e407180e20cb406a9182822b0e1485e4103978a30345688393070a0daa06ac32d06160c3c000801d05ea0bf40cc80f102be02145d8930b28b901c67c6800080b72ff414f886880570f5c1ec8c74800300740798000804351e49518bde8033267c1de895a8003006400d8001004200ac90f84b71f46577a015c02b243e12541df90ab0826078403e88ac8057487c00e832f061a4fdcb3484092bbe1252010c019003a10346cf801d003210342078021003600ac02d832d028242ac038933509c251b403d83b307523eac049c71f03ca0a347df8fe321223dd2038c32d005610347d586910aee079468681ad0eca14fc220405b803a103465d402b80560cb40e888870c7a194412e402b84be192c12a4021803200040e38021066a403c19890a1061e4fdc24b83c722463e4c34881cc8043000400d8019038e008490f802b00b6428424b83bf2156104c0f08a4080b7487c00e832f061a4fdcb34840908ae1252015d21f05ea0bdcac4802b03be42ac24b933521e100ae90f832f00b6) (ReplayFast.packedGroup 6 0xb5e8e085eb02fa1c84b2e82d7033a3e143568ef3176603cc234841085af0ecc14bcff3058505f63908311073e53bc9eb86ff0c8a161435641638e462e9a0a9ca1b06a619fa06fc5eb0d1e307c42786d10da64c7c13f86b2805b00040be829702a6037c5d6817d052e1dbc06f8b8f14ce21e44eb83531406002c32c82f71ece09540cc83b309b60b5c845870b0daa2b7c0ac909b0fd6042c19194691cca3a0c7508eb11d1a3a9472d8163005a2a724ebc00101be2bea3b7c29702fa000429585eb1956279c00582f7292e484c0cc83b320ce16c206fc29702fa000406f81538bca279a06fc34f0002500c000834f09a2037c14b881b06a21c4443c872d2136223c40f883302a6291c5268b3681bf0d3c1a8829702fa000406f89db0bcb196417b81990ede402a06fc0010a560f4c0be829719560d3c1a8871110f2282c3968add13b6002c06f8c1f1fca1c9418d8d6f12250a5e0be8abf13ae2eb40be8297009e00044eb8a65171e179443c877693af05f414b800110f20d3c4eb8ae90e221cb444787db069e013c6ce49d7852e00040be804f069e297c43c819093a7275c4e989cf274d0a5e0be8abf052e2eb443c8001052e1d2c5c7870b151229943bb4a8990f200040be82970e962e3c57d872d111e223440f8f770eee2a24192838914d50a5e0be8001069e2b9c14b8ae9a01225ba14bc17d15ce000414b834f0e2221e4396888d1eee2c245308b55070a0e4c80485b71676404a573cae700020d3c1a88a8713b52b9e000817d069e1c4429583d310f2282c396888d15ba3ddc5444abf81c24024a0542978a560fa465595e5052e2afa533ca6717b12b8e60b8c0b181e1b1c7fa4adf850e307c247453594d20fa4557827309170abc1d6946685ab439c29a848909162b7c22682d519fd2b7eade8d1e955f400c00b851b20c5054e0be879d0fd647343118001183e56d49888d6f0b1a054c557865905ee475c1d947eba85e04a495586230fd60fb41e196728f3f1b043cf4add911e2b5640f8a5a957f0fa480180170a3604946674a87a70217ac2958fe5183e06340418a86951304a41878f7307220e3ca4d91dc933f0f4c2b842978bd60a5c2ba9381133d2a1e9888cc294d3188c54396128a6b14d464440df9e7650bc06f85c72bde09c41574a5ba8be2cda526d03728922d320c8d07d0321291e5988b25162a0f54a824a2d872656b2056c0ad14b1286e53086c1165127864f08af2943328e45a94a0b8002500a501c00113cf41bc501493194ae0e34498493b87160e0c49d490d87160e24486417d800205f450589e706a62bea4f3c17d13ce282e000834f06a2276a4f1d44313c6275a504c35115e1280e4f3834f13b505f60be94970cb2002c17b824093ff2cdc9af8b4c83232cdc5aa819115f51bc63788932925b24b41c58389122924b6529838d125905f60be89fb93e200044fcc34f13d527c65e48569171527ae5aa89c78ad22c6a4e2c9110ad225ce378891b071224ca378c38d0de11e4e5b2838b0f25257658c856916a524764b9856112b905f60be86cb000221e455188fb82de1dda3c9d59b16c91bc61c58a5882fb00040be8aa1000214ac0be897107a621e438092c7111e207c0b788770f361d2c47d86c11d6d05f637891c10d0a1e4c06f899f02fa0bd417e910a82fb4704342891d04aa05f4892803d24ca58f24cfc5eb1ece20540fd89c88f2714ac1f486f10bd6470434284af010627243c980ed002e09f43808d85120a23fc2b486c1135633fc5e484df181d24766e9825491eb131c8f347938de214ac1f485eb23821a1425780831392000443c8aa3258e223c3ed82610e1605bc84d879304fa55e23c9c74b02de5b0c3c946f18bd614ac8e08685000221e4392899f11ea307c4208fe51ede15b4963888f1122207c378891d04a645e46b782c306e20ddc3a181028de325c47f28c1f07a61c0418d86ff09ca14343cd86f091eb17ac1f484f31bbe23d44db807f2d6227224dbd73f0205267e8e086850bd614ac2578081133e3f9407c499f8d0a1c942f583e9133e23d6af288f4933f12bc04189c901021c94b4e96b092df2afc2b4960892cf241436088fe92c709dc1624959a1520222236c275169643ec368846c92af017416884a292931c7ca224297862e0a5a48ed13b021d24166168569192123fe56b8569153123f62318d4b0b620b4425d88ac91f7298431f892091f3333465783fd187523d637f8ddf1ed612bc13e8083139123365fc8c0f180a305c7b08be8917f3e1425148a9ab6a407c1434297a3820a5c2ba48818d7a1afc53448798cce470404a484fac7a479c13f8083263d1e4e3c98a889087266c603889b1771208e13a82c490332b5c2cc8ab4901b271c2cc89c28d171c3c34547ff923a291a3fdd1cd1ae914862b585208fcf242450a804b13991f7e0b297908faf17c4b8247a988ba02123d2c56d0d1e3bea3d0c9c51c56270a3cfcac115c63d8454c400f8776003c254465b947e196c509479b98f61b0455a47938d822fe236cc6d9147d1e2e64e86bd1a491de66078bf918261b8c6004765920223fc47c86e311ed1d8e50c93a714591d66b4296de8eaf112c87d474b94ee1b045cd474591a21a4238dc8ef0b3a271a2d2ca4d0b491b9e37c86ac8cb7287c514865b14891b8635e8b9a8dbf088cb2946d98d7a284a35ac6b51772)))) (q (q (ReplayFast.packedGroup 6 0x16be06d935101b602ac14a802d0bd2013c1b681990b5d1a663f58dee8b5f1c841d383b30b5e017c92d83ed07860efcb6c45af9fca307c390815f02b632d41f6813b262235bc19e83bf0b0e5b043324295805a036c2f480ab052a0abc15a862300ba16bc1f48411a59e19fca03872100fa496c3329733082119fe13993f88b5f307c1f688a90786535a14ac02d01b60db455c802d01b602ac2f482950b5e00b432ec5e905060a1415645af805a036c00080ab0bd20a5424486cb10f215264b887768913249c4ca838b11d10db634295c6850b0c4c34c42838e423fc414282831f122e4c04195730a920e5a14ac72106224904a778cdb1fe24c04b7740db815600b40008879052a16bc06d82af0a6a0ad4130804914d20f4c804965d01c225ec0cc870b02b20e3c8eb872d02225474008888f02762024814927b0b4e161c225836d0e661cd42448bf5070657fa1b6c70b0e5a22543fe888f0fb60db446640db8b5e00b414a80db01c206640af955701bd036e2d782950d1e187c8e680db017e333a2d7c0ab005a1974236c2b5276e0abc2d7940708d916be2d782b48cbb00b405584a5000221e436584af95460a02252c4af0949169649583530b490a56055802d052a1974157903b0d1e25ec1d2839f15bd197614a857b8156000443c86cb0e024b1c4478a85164e21da14ac0ab005a0a5415782b5276e15ec12a94070b5f0e7c17783b28af71a3ca9f44f7873e475a14ac971015600b40008879052a1b2c14084af873e49047f88331acbe095214ac3310ada02ac0168879094a136c34787a50c3e47d47578f5100c61bcc5c9822d119e0a544e044a5873e3184379895e88db0954347951b11510cc6079802c85031fe43bb414da80e475c1a540dfad2a0952055c02d238214ac2f580df07d24b3c0a68555066243a414084a527021c849fc8cb508da02ac08744a5a3820cc487480df029a155425280e12dc5129601685eb01be14ac1f492cf029a1554981833123820a04a6f82e300021c04170868f13920bdc1308967138a0a7e41e87b311fe241414f804b20c10a060778280866300b429580df0bd60fa49679303029a00042aa91c12cba0a0425293810e424fe49fe8745196a0044ab9846d041215d46c886c512ce0cc41c782e1138a1c0438592b2894b00b42f580df0a560fa4967814d0aaa597414091c1094a3f0480180e10d1e13dc0fe857510460cc2252c02d0bd6037c29583e9259e05342aa93032cba0a04000889f095e020c03e89c900ba525c4e2827f0af60954b2f838f12ce0b12170c99d12390b16551821f20e90a0698184f305020b0e2e68102829b053401691c10a56037c9c085eb07d24b3c981874527f255cc36293fd041221e42528d90829b053401685eb01be14ac1f492cf26060f4c43c889f095e0b14041807d01020bdc4e4805f04fe0b0c745809285871c2c39688950ffa223c41982e105861974360879f15ad0b16016814d0bd6037c29583e9259e4c0c43c870b0e5a22347bb82c50b5e25ea162c02d0bd6037c29583e9259e4c0c43c889f029a12bc03e800100ba525c161870b0e5a22347bb82c503060ecc2d7c38f043e1cfa161c44b23ce1b1416142c5954605bc385872d111e20cc84d821f0cba138c3608ad68587087c7bc427f873e09f4b28414d805a17ac06f852b07d24b3c140814d04fe0b14161834985fa0ec402f88da858b0fa432c827519150b0e016852b0bd6037c1f492cf050213cc558814d04fe15ec12a95572bb909fe2799303031b03bc8c78102829b14ac06f83e9005a4b3c2798ab1113d037e0168f9f0a56037c7f28c1f005a4e041e985eb238221e40a6818d023612bc03e827f05ee09242d7805f06220e7c1a5819901e61c240af872d0192223c4469311103e3ddc8f385150d8a354a13fc0df029a14ac43c827f292e484c8f386c520520e3c4bd427f8a56037c9c0802d029a17ac0c68c1f0cfe16ba0c6c52b1fca307c9c085eb031a525c90984a3087227b20c6c741150d053629580df2702307c8e0802d000221e442082c304fe43a417b85eb29be063418894ef260204442b6870b021e5f0c396818308d222348f38f770d8a05344d587ad133105364b8816f0e5a223c3c2909b029a1e6c0668a1a85874e042f5852b0586525c02e807d095d0b0e2958fe5183e17ac25785af01020b1213fc52b01be3f9460f938104fe255ca4b427f8a563f9460f802d06920b0c25182d904fe0e7cb2f434981be00b429585eb00020f4c43c825512e20d041a486ff0e161394396888f103e14343cd892d21351fae1a984d08edf3b846c842c5826a53ba06fc0df1f3e00b2140c39f248209f4b8b40df8a5617ac8e0802d183e3f9406f868f050232ac3b787eb058a0a9c427c77f01251faea1780ef117d1dbea17852b056a484c8f38f85065b064c1d34281805a470400080df0a562cf4420828105af0ec414bd43d021d0a062958879056a0bbc90983b3065a479a06fc52b1fca307c2f591c1005a1a3c390829714820a0406f931f073e4f5c32291e6850305f4a578280852f00b48e082d70a560a5c06f867f873e25ea14bc2d7005a4704347852b1fca307c8e085eb02fa0a5c4bd42d78a563f9460f85eb238200b443c889f0cfe05f416b94df05fe0eb4a5780792c7a04cc36286451b222e842c4467f9fca037ca7781770269) (q (ReplayFast.packedGroup 6 0x15ac62b41e184ce1cac36f8267088615a40f082f7005a1de445b44438886099c1a78c5b179215840798ce48ef308144c346df83c200b42bdc68706b507861338001138a110c01682670aaa05442bd85690abe1b7c0388a8d12ca1de40e181e118511b7e133857b0abe15a4221802d0aaa054441786df0ef301c438088b7248e1de40798a908ef31e2442a81c3269607441e986eb244203cc4b08c3f0eb61a0c5f046df805a01c4380882f0f122154133857b088615a401680710d0e208c03088ff0386210491b89688af7324401680710e0220bc3c48855088626ac016807104ce15540a88ad70e02070c9a5816b07a60f5c1309221116e490462680f317c6200c620444384ce00044f5426784ce110c44080948887099c2bd838b135625f41c592c7112e213444a87fd111e2024429844312d915ee0008b29258e223c1338001110215ea2edc0011651099e1338675018600b445b45cd83865992133caa304cd152626a89432695099e963888f0fb6099c0a8802d0e021ddc35e80711cae25f417b9391055e218c13091b70b9a044408b965d0dbe13cc079810284cf000449580010cfe1dda0a8c02d04ce054416380c300020d3c81c8b84858f00045ae415184ce00b41638267005a15240a88481871626c20a8c54904ce25c4016877700e2395c293949705ee4e4402482af0ef20984963888f112e1e143ed881f109a44d41c783b30306176c2408c7702a225e2240c481136218fc663454984ce00040168b5c84cf00b482b90e7119a000401688cf05ee15241c592c712fa223c133898c8a9300b400088cf0a9200b472b86bd0a4e4e449638c7b12fa2fe444780cd0f86207ca1886090a8d233e4b8807111f5233600094b3000214d2440c001110122fe33f8b5c91530334a1248a78386012c6fb439787b20e5a440c16f2cb61fe242dca0913a1213e52a838d125d21060e1804b1bfd208e01e82fd04bd204e35f86bd14a22202252c735094902b6a3080ac8aeb17e42ba416789e6059a142c5f5050905062fb81408fd713d442d47cd97de1a423d2c593194d1e7e381904a8293167c0a4479d8002445a341c3870d051df623b877c8f372a140b747458b42204a1bac375141d1b260418cc28cd31c5436445cb8b4e172a09bc669026d1b6e2b893528a6b14d4594467f8d7a2ca233dc38b070623ca133c59f0d7a214c133465d9c021712312c97d2ca62fe22e6c7330dc25b0c43145af96b25c0c587457b90a62d945ac8b1a8acf0e3c36296108a6b2d543718b36890b3ddc399852710c62f442db8bd1145a341a221c6bd114e166c2b48419099e0f5c5ac85ab0b5a121486e844289933e04094810287230e44081426787be099a252c92d25e62442236c56908311046b969312872f159c46f436d8ec20ab21a4c4f327f90b1603e925b072d0a7e9888db0852b32046508c2d285a3272109c6c52c650616a4f8f0282c71edc90140ab94a64d0c52a402d81b61554055802d030a058c10982f715723e7c29a83e90af60a9c80180110b5d084e06d855502c600b41008f9e82c7061406d80ab005a058c17b82fb00ba3e7c33f857b1aca1a3c1cf865c81ef03dc1f490e482c702ac06d8213000227140b181850aaa00b41a482fd05ea0a5426d86d501e60a7c1b685bd058a0e3c2368411151d11b631282491b221472208caf92b6613221b6d6d3240e48841e08dec853f0b8c92082611546084c380829e8693036c000802d05db03cc136c96f06a6281c2b48a3a830b036c2aa802d02c6061413685352cba03840cc85cd02b109b606d8555040303840cc96e92bb906160b180ab005a061415782b508da4d542f4800b26a60fa4208805c830b058c06d8555015600b4000965d138a061410980f304da0db426d86d5058616f4162838f076651a40ce83310402021426482ed15f2188a161c4f305850a0e27989b71bbd09b601680ab02c6061455c83e904da17a4141828527f109b63478fd10c3d084e3e685690cf50616b2e831129de12940c28ab082c7439c06dc26d01b602ac016816304260bdc29a83491ef516be8e680170c3e0a14347457b85ee0bcc159867f0d1e54421a4cab907d21e7427991cd27fa257a109c26d02c6036c055802d0692084a14ac7210b5d084e1099243009e213a109ca411f02084c1f48ab884274b3c46c829482c709b406d80ab005a000443c857b05ee0bec55c803f07a6307c0b195b524260fb41e1821305ab066414b421380922c9c0aa858d04264b1c4478809103e0b52109c81b06a6593a0b1c26d005a02ac06d857b05ee2ae47f284db06220e7ca7781210e8257bcad986db0bd21c849aa821327ae058c322896a8db70bdc55c8c1f041e1a3c32ec00d0c3d16be34282050ae219742be457b8af609b606d80ab005a09b42d782fb00ba1b6c33fc2b30bd2188c39083e90cfe4b3ca038e0a8db716bc13685e90c46036c17d800b007e00b4000884105ad19763908685040a576c17a933b081f103c36d426d81b602ac01685af05ee0bec179868f00ba187ca8d82b3050e09b48e645af800202ac43c8aa30d9623ea14ac5c508de471206dc0ab005a036c2f482950b5e0abc311865d0a6a0fa496787211bbe1c26b2e80e1033203aca2e465d8e42307c1f683c3077e535ca038ebd0cc916be01680db06da2ae401680db01560a542d7804f0cb9) (ReplayFast.packedGroup 6 0x5a3d4cf850f511b4e36886d31f0a469c02a88b12a2604ea31cc63906a62cb2458c05507e24bb242dc1cb04ad205e22e8c8e8f531abc356964b0f511b862318d4b27d604a45088a2e8bb7118c6a585db1f0a16c204dc4631a9601ac11584c7247606d404d8457184919d62318d4b23ca176c37a86fd062a30922dbc5b71609176e23181230b1516de580818b1605120e0c084830751159e00a81e68acb2f3c64745499696128a26fc6e10e0617ec5c78b6d070621da268c8f32a11110e5b286b710a613445b285af25e62c7a037c06f028719d42fd88b680df000403789f90ac901be2218565069e2d94037957f09be152438592c70eee5c8c447889707a620cc4268b55126e2d348658143168515964f8806f0aca216c26fc4430bf61adc5b2834f102d110e000854900de176c221834f0b6e137c2b385550fd625bc8f987b72bca23a22b3c34f2afe4b1c3bb888d1eee159c0b744df8b6e01bc221834f0e06137a2dbc443069e01bc35f8a610ace22c444889eb258d110e2ed806f0e0616dc4f88565088516de4f885db0b6e240421745b7a58e225c426806f179210bc4f38bc112962de490582f7281e0fea221c7770b6e240422144df969a24dc26f8b088a9324340008aa100de260c2a485db00024b1c447888d10663ddc48088ff069e23643bb888112e624b427488bf0df62552480c277028249645c6946708ba0e3cb0f86b091ff1c0c21785b68a930004550806f00024b1c2a4888d1eee23fc1a7856691ff4b1c447883300de2de45e48bc11756252c47bc1170ed11526963888f00de1c2c2448549069e33ec46c909a8a93122421789412bf501be00089e7000201bc1a789eb11ee00042fd85db0a9201b4037834f16ca06cc9fa870b0e064b1cb91888f111a0f4c49b8b5514723ddc91090cb0dda04245a182f72c064232037c5db0a9223dc2fd806d13e223fc39a890080db13cc8f291ef00da04c47d980a300dd24664f0834f2df123de47b890d921a0d3c0008b650e1617ec8678b36921b2bbc5c188ff8bf6205c000885b8e16216c84d48f78bb6152400088ff069e14b447b92f9094b224c38592c72136129444748ff8bb61524449870315de10bc5c185b780021c2c963909b111e24344b989252e12292a2a4c00113ce17ec0008549069e23fc9fa891913d60a0439a85b6923300042969403050123fe2ed8549069e000423188ff2da615541d58393161123fe2ed8549069e000458492f911fd152600084430a9227c4480c5fb102e1c2c85c909a8a93176c2a482f708c62404b6991c50aaa169c1d58f79071e1b141d98d4b0d62466c08681cb1ece5162480c0010886240457d894b10462eac5c180cd258e223c3e1881f0656182431f4549800212242a4834f11b224644f585b692330d3c46c81908a93000448c89f1085e122438592c72136223c2a48a70923310bc000848912032bbc5d687768b6f1c2c963909b0b6e22322a4c8530a922bea3b6c76d2366240452e476d8aaa257491083d30ed9240638192c72366223c50c893491ff0e4c1d5d029075649ea47bc6bf11262982479c27d28cd02ae5278a5307b202aa036c4f300da3fb2474c27d1de9237e5a5907291b706ecb2d447989e6118c202972507a6004423c860a91b31afc53048cfa6260f42376c6ed02de21da466c7350e662c4c9798b2e917f3fd410992e29127118c0398a7d0df20dd2440c931071624c41c4891890c709dc8de8c8724b2323a221c93b0885216e8028afa8acb251c2ce85648cef437c2ce8676908321042c885971355210667f859d134120be41785910b2e246a417cac50b3a2462376cad70b3a24822b3c937169a2d5444d8ff52b5a159c58445658b22251209fc983126e2d3459b8b550aca224c2d58769027e175a2dbcb090b6e55fa2edc5fb0002176c376834f1735098e13193568bb7176c376d04d0dd9208e1828bcc901344ac0f446ed9046168c35e815103761c04404838b069e59947e281d10f1215541e983df07ae1bb47fb832b019214945be4809916e05440dd880916a9208e0a881bb10460d3c4d588091279208e0a881bb126624a4404c70b0d7a0f5c2b482c08dbf112c9714575862e15d2367c44b04c21aca1cbcb1f161a0e5c59044858be24ff20a8c02d02a21b3c242916b0dbe1e144ec838b12011e161a98b5c8d9f054436f848522d61b3c3c2835316511e164e8838b11ed1b3e242916b0f0a0d4c40480f3168616b43678b1a90130d4c8b58b548f0b121436f81510f0a0e2c4834785a2d6276a3bccb2506a6283236fc151005a12148b584818af6169436c848106a6030c4f587768903030c24087768db328ec1a98b548af722fc1a986d88a4f216c1a9834f13bd12160a88a02890315a4503444395da0e1c4924267838607420f0c70d16c105460a880c3005a0004810415183c20004016815109022d720a8c02d03c2325c0f08151088600b4293856918c505462bd82f704ce00b40f08c8d02a21ddc9638e57111a525c9c893b7090a081412a457b8e1600b40f08c8d00e2426c221c02d03c232342218bbb0ad2310c07988b6888700b40f08d1684cf00b42bd802d03c2000413384430ad2157c58b8c43069e03cc5c2444396a231541a78561178a03cc66f4267805a078464681510eee4b1c360889715a2213454a84190b4e16ac2d68ac7157a))) (q (q (ReplayFast.packedGroup 6 0x25ec0cc84db0d0e0e3c1d2839f0e42081407583fb07e615b47b78053285e095415783310dae395c8eb8b7f01fa05640888581072e00ac963888f0fb6110c193962f17da38f21cbcf6f0ada1c0c54f92c7111e214c43b839706460c9471a4397872e16bc5b240539ede15b41c785fb0d0e066417b81bb039e0944b7180c90fee442416792c7111e214c9ab90ef00a60cc21fdc6870e4225ec1cf83a5033203840cb900b0e120cc4a8e920307de4d343b086d7077e0a7c15793370f9900ae7328ea51d2a3ab42e7802a832f03840cb43319f0a1f5a122c2f70bf60914257924701d60fec3948331039e1cfc0d089828663491c17b965d040a1c84075813321260abc198926523ae00541f892a10a0650e49c1473f9ede000406181cf04a2039c14081a1052e1adc0c1870b043e138c68f4729840a1c84075965d0002149e3eb873f1f0a0674073829687f7091425782050e4203ac92382f72cba1b8426f852710820bdcb2e84af0e42081407584df248e1b8400080c30bf61ca4198838f05021adc4418c191a220fec68f47298002030c2fd88450502253c35b888302ae347c60c8d11071e0fea293c2f700021c0c2aa8729030a1fac35b884506620e3c3fc8841043e41da26fc7d71f0a424c33f8844895f17ec34342458002030c2fd815103761a1c92382451ede25c429384df2cc909160a882450bf61a1c075924705ee597409987210002030c3d482e125560a0a170c5fb1cae12bc0a881bb12de0b840c291e30fd20e2c82d47a98e4205440e782f72cba1f5c4228f6b1f0a497c0ce833f09591e9e7ed946b092d1cfe01e80ef1f091b8e85584948dc313cc3d3908680670f949cb8461006519fe0a083e508c219f6154849a8b930c8c3c445c78646171a283c81f0e621ccc2e485df0642182419385148643207c3e188530e06183ca3783210a0e221233accaf1982176e2d6908d281e175a2e4ccf1136a401c666453996a62d0459a89350b5a14e491a438781861cb44478853246e57ec5e18935070e2d94b788b068b8f207c42992370c1a57ec375838b064a143c4c445278d7a19fc63d897d1152320226fc0010ff1135e2fd860f0c26177c3c544839f0a0012223c1e90352447a222c30f056d10be0d481e887eb10e4356439188c2005a1b5d52f16610d7e8f886f90dc10d66a97938d16610b7e0008030828733644f64031828601bc0cc8031201249448054031806214d40188aa1069e1c2c5d5867d173500c6018806f0332279c02dc05902b60bdc47488f2806301bc01889ef1542016a16dc7892b26074202dc35900de00c416d81991026016c16f83b305ea0bf42e3811b258e1ddc447835f0a690b7e01882df06b201bc0cc838f07420e8c1b5830f0252060400b95e504fa4e821b5c0311026046c9638777111e22347bb835f15ee207c52395ad1199016e01882df06b201bc385872d06d6502c06484d1061e016a1b5c03105be0d64037838f07460dac094839086d71c2c396888d1eee223c409811b0e7e1ddc53a835f864a243216fd2c705be223a1acc06f0062013c16f888f15424b1a16fc535069e137a16dc9e312321b8c29342c181c2502a018c031157e01ba0c8c5f10f5105e6041845d02e606da018c06f033200c20aad38d09c500c6037815502f2060401886530dc1060609280d302b100c61ac803107a617ec55088b70e164b1c160888f00b60c9c56a417982aa00c42fd82b707e10556037804f0bf651d448e803107a605541d9819112421c2c48f9723150a426c5b2834f178d05560378031071e06440bc815502be05642488aa124a258948c8415580de013c0aa417982f206040ad84910b150556819906700de17ec0aa84e12e710556248815529c9064601885fb28ea0f4c55092c703221c2c447972310a62d94193861283234b1c385888f2e4624345b2409b82be056c069947c806301bc018809b0322057c0ac8055024a048432987a9116205cc6424191813601bc01880d30ca622c4362819109a20ecc23084d7092906461c78aa1205105ce22e84bb0929026e0378359006217ec0c8815902e60ecc3bf81270ca6026a0b9c173211648f41d482db05be262c357801103d2216c48e419180de00c42fd80c901a6194c1af83b301362a840c8409b813619d21afc031154201bc069865320ce40cc24185db019206421acc8d9069e10ba0c8d2c700b7223c40f890d13fd00c6037819102b204440af80550092013c2fd9475123a2a8445b925100b60ecc1c790671c0605cc27083a9092a0b6c1af812706b200c43cd902924f64b1c44a87fd111e1f6c2fd94750eee0c345c4909107ea0c04222844706d60f642e48bfe86bf529c09d405ba58e223c3d8804f05c62a143bb892100b50646064806f009e2a841af819107660e3c833903309c2127424a8155258e49ec44785a7244e4a5ca43890d002a5cb45b2888729750d6624a825511fe07a40d58358832301bc02785fb28ea24740c889219e764c2c7444191954206421afc56d0bf622dc55080c900de06448a89335024603f41af81f31f7a162a48ec9e312321c2c48e93a6923f2e7c1a78b2c83231c2c396888f0bf651d4037804f121a064248ec9cf06a22992486c81f069e1354535490191fe0b44ae748ff8d0e247a18ad5a5062a51ac7c848f385ee0eca474d08b25c122c69cb86af04fa) (ReplayFast.packedGroup 6 0x59047898f7d09ed069e11180770c7209a4052802b0512030c2fd91970ace039c12284770ada0fc47248f250052069c10d8fb1055636fc32b92af1c39086e78985fb0ace3bec1c382bd1b7e195c11c966e834f1c8401580c30bf60e7c1a195c30be20a0203bc0a5005601dc0a881a704360eb410e8721259e0d2c1048c8a843b03fc4a7421b834e597415a82af00ae56a4107c721073e0e9493285b31efa1b5ca0393aa834f1fac10d4077814a1c84111802b0bf6465c2b380770436069c15282ab24821b8407795ef1efa52a428b92cf2759069e01580a50bf6088c2b3807704365974ad481a7041e49620d3c02b014a17ec111856700ee086c2aa919703761c84061839f074a069c37080851efa0cb4420966484371c8422140778bf6088c2b380a50e4200ac0618077054a490410d84f30ec2079a10dc2e10be23df42a04077844616942fd857b0376030c03b85552cca086c0ce81a70765086e2fd8fcf041f06a40f341a7873e1fe203bd65d0446169401585fb0af6159c8cb80a5018601dc1cf82c30b7a09b47ac8777057e29d203bc721189e570c26c80770a49029607981a7044600ac0618f6f014a083c0cc870b0e5a0b9c10e888d172248fc41480fd067a4aa411a420f834e3dbc015856d01860294757822304d21c2c396888f112a207c43082e7041e0d4c10d8b1b098a2d0a052c1a70ada3dbc111802b0512030c2fd8567082a0fc479c8f25068a04f40528fb105561e44445434581861c2c7b7872d111e207c134820f11f20d4c565421d8bf61a642bd853506a6196a107c90713b628a48038a1e814b17ec38581bb018625ec1d281e7035a06a44e492e1065a02920d3c0f3044600ac06185fb034e0874b8d81992bba03842bd900b218a1c2c08780bf02ee1554396888f10a60d1417982a7075a372490183d32256198c97e820f13ca08d452143458332402c4bd839f074a0cfc1a382af2a3a244c36b421d834e088c06181510e1609b43968895111a218441482e7067a0d4c58d8b4307fa50b4822821d16ca2d341e996f108090cf65148a0714760ff42d6853085cf407452241a78446030c2fd81bb232e159c38581a705e6287415282ab01de4904aee813305ce0eb46c8800d0206272419694a907a6184c42888571eee217444a872d12de15240c283530a5228a20d3c5fb0446159cb2e81a72e3606644bd900b073e0fbca8e955c834f088c38581bb01860b9c19e872d111e223444b88531eee21341a283d3070e030c01581bb0e161cb44478853111a3ddc44b884d05ce0d141e985fb034e0fec91b96f106590d1630786130bbe1cc41a243fb8e161cb444b884d111a3ddc44788530bf6159c20a81bb034e48dc19684050b7a087c7948dc32d8a08e450341a7834e0d121c3d0c5007e02a424e41a7870e069c68689030b3a28da1c3c567186e058c9548d0d0ced0cf611181bb0bf60b9cb2e80c30aaa25bc6d58353035a06a4920925905620b0c15f803f0cee478c0c28b4b0d66281c248890085cf1c2c06185fb0af61694240858109f60e1cb7882bf86a619ea111c02b0186085c17b965d095e088c3908205248e571c82c965f037600f41d282bf01e6189c1448f6f0ada0cc476a82871dd6265c43f42bf85ee00ac1119059040a597c1c7803d2b8e06ec39080eb248e12bcb2e80c304d603cc19882bf0e161fe4173872d1786223467a94231a3d0b9e2aa8185058621048f142bf81c20fecaae422381e600ac11182f7042e0a240618703066e1c2c7b7856d0e5a3bec4478895111a225c44888611eee213419e84d704ae3abc90c81ed1c4a0d1433a8449057e0b9c3dd87d306aa141c2e444d780560cf411182f7095e030c0dd84d7033225ec02c923f073e026c06985398c7a211226bc70b1ede1cb444b884d111a3ddc44788531c4a0d1433a85df246e183c2838aca8967207c3818cbd0f12171c29c433d84463dbc061856d04bf17ec1f984531e49088e17b84af01e6088c6d5833d020a097a19ec0c30e160bdc2578dab0aaa1cb44478853112e21344468f7703760cf45e18731068a177c30783d31b0604243db83b30cfe0e3c67a908d1a3d0d1668d85db19e10cf617b84af1b5606ec30686131ed617741e98523021254cc06b87b707660d1419e9109119d088e17b965d095e030c2fd8223033225ec0708159071e0e7c6c184b32d1e4c442aa813b2c4a4712111c0f30e16030c2fd81510376073c2c0872d111e2234429882909ae0f4c2d792370d7a395c6168c812de24114111816702c516be2fd8c9d0f16254c6344581954605440dd890512de152435e85df03a20e2c830454999c23112257c1fd039e095a221cc4f2b8608246d543fb908a3ae4bbd43df81fa149208ec5bd043e3aca015c02b0239046e2fd869902a2066431c857b2cca1c2c1fd8bc301920c945b2942f07be046a1fdc5fb0af618e4963888f10a61834375881f2cca143c81643dfa13e05647c281270a91046e2fd857b0c724b1c44788530c1a1bac2ee8613111a3ddc419881f0236599481683df0a1e1de419288bf16450e5e230867d02810a06196828084d309a41a9852c865b1ffc1a993f4848b25c40dd80c30bf615ec31c96650a6a0d4c1c58764805703cc122802b00a7016417b897b0332525c1cf923f02b6073c075947d0c7a005a015c2450002030c2fd82f7065a)) (q (ReplayFast.packedGroup 6 0x8c04780ad0231046e0e180ae8233023c176802301e6023c03b80c3258e046c0a28777091223c4440831106a60464427411b81864b1c4478077004617ec04781eb02a213cc08d8353137a086c38d87768237030c963888f10da17ec08d924101d601b4130802b02c1051633b83532afd023e011808f0d7e05142278145011e030c963888f00461afc39888d9156a34e41ec81e6828b023c35f802301e605148128a92828b008c079808f0d7e1cc403b80c3028e4b1c0a28311158204645664145a58e223c41986bf0e62051435f85fb06c2107456096311599051e04780230bf6051c038806d28e9051e079807709e606320a2c91b121e22ec48b88b902a9023e0a2808f1f3d051604780770046030c963814513061ddc244892d12e6220418880f3299a1e920a2c0f301864b1c44b884d111a3ddc447886d10a622440118145248e0c442599237249206ec0a88e250eee12943c94145a58e223c3ed87c30f62214c24487770a5a25c4b9481691356168455681c309aa051430681471352177478b91b682d325c4963888d1eee223c429870b0b3216744c089150f5a070c3628bc30c1a2f4c4d4408f80ee008c079808f02d2336c01180f300ee023c0b487030912065c0c2896e832f40944d58ac51506200c55d41858aaa030c0e181851f8a342c0574185830a264c4d58561113106162ce85910abe26420b4c555018617ec91083d302d2491c9208261085e05440368549030a1b1c3b5416981de0b0a047c02301e601dc061808f02d255fc47d416999b6030c963888f0fb6214c24495fb105e25440e1821b09aa48dc27286fd02d226ac4d3814716d6423a0b4c59d0b22065c4c8408f81864b1c447886d0bf6008c03b808f0236491c9208261085e0544036816196ca4ffca09411b81864b1c447885309121ddc495847916ca06cc06b8e2d0056112c3b6408f89e6030c963888f00461c0c10d86ec80ef01dc011808f015b1afc46c83531395023e03b808f0aaa02b4067c0f30c7102be38182da815b066407093d92bb9023e03b81990046030c056870b258e223c429881f1066046c0b4877702c2023c52b8a5303162962047c0c300464b1c4478853103e1c2c0b4877702c220cc3d885fb03d6066409e83850b6e0e7c92080f3009e0ecc130827b14ea16f406782e305fe029c0df8d4f053a02bc6b6808f1d4d05861a9838902c2270a0b4c86906b21cd44298353269613543b1850b2b91046e06192c7111e02b403b80230e82046c3bb89cf06a6075452992f314f505569638897109a22347bb870b211a16b43d6839509c61754b2c953082371d0406192c7111e214c38580ad00ee066401185fb0d32046c4e990bf037e2ebc336860d16ca41e42ee8d4b056e03bc369411b81864b1c447885300460d4c406934b09aa142c50f40ad80ee066401195dd02363dec1cf92410f320eca03bc2390046030c38580770e661cc435f88d9083e2ad4963888f03ce1824300832080ef08e47cf80f301864b1c4478833103e214c0cc8239042e008c03b8777015a033c0aa816114ea1aac52b416186460c9497a4155955232cc53f8aab09da0c4463940cf8b7a030c963888f1066207c3858199066e083c455835514ea1f3c7bc927b0fc60b2c1ce81610c0e05a40aa8e590b6e2d1c59882190f4902b60618777258e2234414888f0e1604f401183370e8202b40ea8a7f240a0f84122835514aa1f44a1285ad0eea13bc067424587060c94a128a8083ab26fc3bb4077818608e4011807710d232dc1b592c7111e214c0e184d52696183428586eb19661a2c65440778472008c40c823901861c2c0cc8217027a008c19b856d164e09141aa80770fa61e3c59b8599162a01940ea42458e6a030c963888d1eee223c3d888530e1606640e184d526962f0c30680c90a1617740af804905420a8c13082e300d625ec6569223197d08e609e80230186402438582010aaa4b1c4468f7704721cc435f83611a722b0446188c1080642342d687ad09c63fa416595e68473008c10085550471080607082011b56481c008822c8473046c0db823581d608b20dbd5dd03323dec02f839f0959046e06192c7111e214c385819901c20564aee90090bf61d0490181b3213e481c09383d30e72198c8e2833b0b8a44bc02f8083098e010c0db957302362b82116c0e1129e06640ac80ef0276490413f804e84471afc5df421b90a61354aaf934a841f1afc1c485cc83cf214c40f850d0a2a1bac9a441a786be013a0cbc0c30b5a1a2a08dc72d111e214cb91934b16c902963eb8fed25da05cc40540778bf60f4cb918b65088a0fc2015c4f30dc20c4486c4023800203cc0d38223005601dc0cc813d014a0a2406185fb032e18e408d856d03ce016401141e78ada18e412f40239cf23abc70e83ad004654dc789411b844617ec061802b014a01dc0d381970c7225ec90c839f0ada0fcc08d8ddb1df5065eb8d95dd01c2065c15382851ed6360cb4783ef21b21d7c1a093ce832f065cb2e897b041e0aba0d3c0f3044617ec0528567232e1c8401581e7269a571203bc0f3014a088c0158289018601dc31c81a702a211dc2b68eaf04360bec11682351c3a08e401f8dbe847308cc4ac4235854e0a14645422d90ca00fc16b421b9d5e1c8431382892cba0ad41578efb00ae43141168dbf03f212ac76a82bd0412) (ReplayFast.packedGroup 6 0x1eb2072d2ed02f2202c7f640df977a3352068cfbd0e9e126a067cd2f1a4631c466a85630ada33e479283fd15f23ce2044c2050e4216646388cf90fae3f9c3628cb9103900ae38183b9064e0b4a013c56309ce16b480b401f8b5a2e6200ec0e51ede086c78f4019803a008c10b833706ba1f543ae87cf20ba033c2fd801905ee009c01582450daa18bc0048687095e36ac085851b021237147958e7f003e4e6a015c2f72cba035c0648721040a491c079802b09be268c07e85fb0c9e00043fc8118804f009c044822c815b09cc920408985ee597406b8217066e189c3908205248e03cc9a6828309b6086c056402785ee597410096f102ce03cc66e85bd004e136c10d8071801200f63438f54804f0a2410b86270e42081419884db043600f46db8ecd03f23bda00cc01d0046085c19b835d0f9e41743e88801019e01c401380190daa18bc07984770192085c2fd833700121a1c044856f21b60f2c7a084a91e9a117c22d87b7033e07f40778edb1d1207c415d8f008033035c92380f300564d344d18087074a006410287210bf60dcc06480df01a2046408583de82330814000905903be0952068d58901a1037e00083d307ca063403b40d18f4e19947de81c7092d021e1028d9101fe075428e4027819e007403880230bf608b406b8721248e03cc9a680ef0506009a038c01d019e008c03885fb06e60324381808701e606cc044c0010392052a043c0d7248e03cc0ea802b00320adc01c89a319ba21d4967848508963ddc418908f09ca15e41c791551a0101c6067801d00c6008c10b833706ba1f543ae80710bf6085c26d821b00121a1c70b808901fa36e2038c0f304be009e26d821b00e100760138023042e0cdc1ae87cf20ba1f443cb80cf0bf6007417b8087129e034434384af191503460b8894f0512085c19b8627040a03ac0158845002e16f466e819f03ea38e48248e84810f597410b833709b6086c1168627040a491c07980eb0266021c056c5bd19ba3b3477b82bb03ed021e27981e519ad007601185fb004e193c10b833706ba1f4440080cf0002021c23b894f02e202b400486870daa18bc20a8f41003a15bc90184a907a638cc3c98651023102b60b885fb0c9e1c0c92380eb003200ac4d18cdd107a215c06881bb047e0f4c05640d18e4203ac4a792cf002e2a941424087804e033c011821b09b617ec116924700e203ac07788e702660552013c027129e021c96781e71915021e01185fb06e6009c0b8894f042e0cdc1ae87d50eba1f3c82e80cf0002021c0048687082a02342de8cdd1c9a06dc75980d11b860934121965f088e3bfc76c96fd05763cfc0fb40d1a72a022477f90a11c41023627991e508c60cec7d988ac810f05c44a78721040a491c2f8956b04be03bc3eb80190cce268c66e86d11f0a3a240ce803d095a037c0c28196804f033c01382f70512008c10b833706ba1f543ae87d30f7617ec26d821b010e00243438e4506b63be49ca8db904864edc7678e1705760232043c2f72cba5bc410b833706ba1f543ae8721040a17c4079828319ba0cc42de8e43010e00f49b78db6804f033c26d80230bf6086c013807101e600243438cdd0b7a3d52038c217066e0d743e7905d0c4e081492380f319ba16f476696bf21c607d47868ee5033e3fca013c0230436136c2fd8071042e0cdc1ae87d10eea141400088e72406202412f80090d0e05847228ea91bea0c9401380d084bf1c8492385f101de0a0a122c0f31462080411cc4f5006508b636a84db00121a1c3178f570437348c8878c70841f4a84114420181ae1edc42292cf114900762de801c83cf073c45241df8cce06ec8f180af16c907561f285190f5d06fe2798a3102d347946a5806b23de0cec0bd93e0829717ec4d18373001205a40dd814b15d506de2fd800903760c9c0a58a62836728c447e418d8cce55aa03bc89d0bf601dc2a541698e0620f442b9237015e2d8a055c11901561c0c41e8857023248dc0c68aa707ae2a6a0b0c97f0e06239c90392030aaa0f4c41e88890232215c426816902c219ac2ef8b1d0c222a6a0cbc1bb015b1c0c291826b0cce11f405641198e06046495b8ae4831b070c3018b2b1ca62c720c2c703107a215c1c783d30c161b9483b415589e6040a067c5fb01c2033c0cc82f72e3605641d3897b073e547429183ef078a4512067c0e10002085c01185fb066e57741ae87d11002033c23b894f259e05540f48011035a06a41168ddf00d60d242b79203277e18bc36a868700121ce47a084a91e99055606782010bf608d4070894f259e06640ac84f3024e209c86c81fd0d0e0552067c0010bf6061406781b6830b0664aee955701be0bf402f41698aa631720b0cc9f03be10646354155820a096a0a5c5bd0bf6337434387c51d65051e8f2846307e904663818223256e2d8a067c0e11012480a056c6fd2a2e423a055cc6b07ae327a047c70320e101de1118b648047000403b8023011e02b406786bf089e030c01180f3258e223c40f86bf04d202ac1a981470f41033e04780ad019e04620a3c9c3019a23ba08cc0f3011e01dc05682690046030c08c870b0eee23c4496835314aa242c52c942502961d9a08cc08f00ee02b4134802301861c2c9638777041e223c44688f1125a0e3442786f110a620a46a794250b5a3fa427183e109de0264303878c815b))))) (q (q (q (ReplayFast.packedGroup 6 0xc440cf8576838f059c056cf6f0e0e2bac67c81c719aa0e2434d88b511121eb405695d481ef06cc0b381d10ad603da0efc62f0bc64ad460e41d183a2157467c41d18366059c0b181c78e0e2bac67c8389037d058e27983eb091e557421b8162837f086c33094fe83672da40d98a48836f53d43db8dca82ef17ac0bb86852af906ce0d9855d036d06ce19b835d02ce1f4c3838aeb071223ac4768d15019e34bc38981b30a7e57540bb8cd5004e06de0798cf8836716ac83481c7173217fc26987de82ef06bc0194169903a112c7bb920123cd059e00c8d2a81ef03dc910414b96ea00b201dc21716ea00ec390813989e6561201dc2170d1e0fac5ba915f215a00ea08dc0c3075605a4035838f0edd046627987210bd256148f680da809b117c02640338bd60fac2478f6b1b0600cc3db40d98afa1872067c7210d0a0c7a057c0c31fd102b636280ab8bd6352a013c5630b5a1a6c0139339116a20ac41684d3099a1eb4846881f10961b3491a85d7019a414a046c4bd0e9101de37e89b680771b543178edb1c0e08846e28fb10075013627f944d227a161a01dc6d50c5e3c0200cc0010031008e45e965c8033008c00c85fb15a5009618287150b3a045c27682792c621b1441a883b10f61f842ee96348047008c5b48077015604f41448019004617ec0cc803b062203cc920839f0e8216f4139897b19ba0a941539509011a3a4c7598e671bfa1a240b2804d0e4200948408e96807701dc05580ad0332006401185fb00761ccc125864f1492348c66a8c1d00b248fc0e0830502b6032405c832b0222194c3e088310fb21da41b78f171a2900ee03b80ab015a066400c8023015e3c9c01d811b00b248fc0e080c901b216646088c5f0c661f1c2f08857019e348206ccc0303be18cc3e385e110ae334c067c61307a64bb2057c077015602b401181990032292460e81c107063f14057949101b102b60cc900b2e3604647b580ad019d04660708019004617ec29186912256086c26d93b91c8a0c9c75440cf82ee5472055c0770032008c2fd80ab019e092c3278a491a4626ec66a941d2de2070460e85470f821f244188825246a33e447b81b31a29033e055802300ee006406780f32de2336c08c81c10296019c0e891e30dd626e43468fa719a50466033890903fa28848bd8a2b019a2042067c0230156019c00c8119149250740e080ae8157008c03b8019019e191c05540cf8bf61ccc125864f14925bc40e081b7183a0c144dd8d231a2a045c2d580cf0f820cac06481710d2216f47598e61232e04e2067c831248a429c36288df19f102ae01180ab02961c0c05781d11f8a032437583d32406336c290920319ba059a055c019004602360e08a4880ef008c5b480770156079c011819900322ccc2fd8373011a033c0c5cd230b32335208dca3d0b322882067d1e30e0602bc41e81d11f8a1e2444480c90f66177441088391a4634c466a80d90a12057c0c580491a2a3c5c3b8408d804617ec1b98ad9156e166404640ab80ee008c0678067003202aa067cdf52b1d02ae59985fb06e65074057408d8c422a6a03bc02316d2008c00c8b330bf607ac03b9241073e02ac04695dd0f3225ea055d5150e421a2436a862f1d690236046868919b601b410d84db1d51023618887210be2377c66d40778046006459985050bf607ac044808d015604f480480e12bba06640ac86911cd205dc3bf856f24060f4c85b873900ee3aa475191c50ba2128423d84510b8a130c1dd8e9c8157023401180890032079459980ab011217ec1b981eb0d22046a055c83f0ca2033c4dd408d8046006459985fb03d6023480480e12bba06640ac8691017e05dc3bf951d240642dc3298ea902d2086a046c023011200642fd81eb03ca02340554167983a04764dd86831a29023659985fb0d2217ec1b9811b134625fc27981670119046e08d822301920f4c90185210b7a337475940ab8bf61a2404481e5166607ac04485fb06e606fc06480ab134625fc0b8808c815702242fd8373044602ac1e990cb080a04720dfce37015e268c4bf80f3037d079659985fb06e61c0c32180af1f8a03241e9852124060792100cd491f220f4c2258c7883fb0e2c1c189090e8227da0fcd25d16a907de38182d283eb0cd426d41f1824a194a0f3c0232a55079656789231516200c56141df9672151c60141b389f206ca0eaccdd1c8d072615882b5035213da0e3d2d91a4506de27981b3a31e47ba0cfc44b16e1065e1fa91c4831b0c4c0f341859a46164468a41799a46166c6524167890a17c4206846107ca0f420b0c4612a95033e0e1826280571afc13340198032033c015414b871626ea08ccba516160e2c4ad40cf8232008c07980ce8233008c923800101bf30741c18b68811302245318385161502261c483831515019679380eb023100ae07980230032033c0328023003217ec075801d0232348c0118cd51ede00042fd8b6901be0224327802a82330bdc033803b0332016490c815f039e14e2032c02300320194067c5fb00121a1c06f80ce80cb00640118217066e0d743e9878f00021c0c2fd87210ada3dbc1b98cd500ca21d43c4882910420464a1383d900562d1208ccc5d1896139c2d687150a5d01962fd85a100ce16640cc8b5718ba2b6403283d903863994735879d07860fc200ec4db07e615b400e410b9bae) (q (ReplayFast.packedGroup 6 0x3cba032c08b001a02b40458f6f001a010c005807701862cfc3968897109a22347bb888f103e019404c83d3015f077431185ed0de61bec247865900a613dc0a6971719b501de66a8b6911d623b46918d2f00ee31c2032c00d0086002c59f808b1ede077463391c107a6199c032872d111e223444b881f1eee213404c80ad80a6389204cd34305ee19d2032c08b001a010c0058cd500ca2da447588ed1a4634bc0138c708117003402181dd16ea00b467c81dd16ea0264333802d0016022c6918d2f18e234c42d680ac8133196417b81dd2a3647041ad84f712f5022e0c68c6707d2322a021c043001a00640458d1719d6318c64b8d2b0aba166c26782f712f61c3c5b3838f245d022e00c8043191a345c6758c63192e34ac5b384cf0abe02ba021c00d00a6010a03bc599004d010e006801905ee59740218f6f0132022c92380771a0e345c6638b5d136204d46094077a48e1c8410280eb0266040c03b8d91058a0e94886845b29ee309204cc2f72cba00640458721040a03ac293408b8ae6345c6758cc718c6238c4708b5d004e3492021c00d16be00640458099248e03ac37080cf1a2e010c63140cf99da26cc60a864f1006342204cc01900122d9c6758c631a4a02b4693408b85ee59740458721040a03ac26f408b831a09144a78c8a810f118c9f2403b84a2188a011c7f50e790036079800d011600ec5f2803b001a022c08d855f004616442cc859b010e2fc400c800d0116033c08c8145046a308a043c0230b361644006808b00760064067868f02aa3edc0438c22804700ec006808b02361c3c061855f0e5a22344148019019e008c04c8a7b12220c443a08ab10eb61a9204cc70f01322a6208dc9fd06a62c42011c08b001a00ec0118019019e030c34781390ada3dbc0a4811d14f62444a779241009e049413e811b27c905264bb815327ca117423185c50eb63d6209cc08b0d1e003401d8019019e030c7db8153005a047453d8911248242ccaee411d8e1609b484d40cf9fd62802045c08b001a316a045c0f3023a00ec006870b01862a64045813907122c6a045c0cf0b2216642cd808b187e30c40b18c208117030c2af85ad1ef2022c6288185185904e662480998abe16b45dd927b1ef2138c7f486c10596181c04c84a711a62354864411d80320034631403b98e2003601d800d0db2003401d80191a2e03cc0678d1b0e1a030c6728561260a223c44a888d103e2184414942d208a347c67f8185005a32440e988dd023a330208dd31122bd03662f589c880671b1c5b2400d81e600ec2b480c30e020064385872d111e223444b8f77109a00cc006806d0bd203642b6813902aa052408d802d02a6055c90893e482af136c2f4872102fa234430d835703e6431408095851f62161433a815b198a18920aac599144a0d4c59b411b8bd2118c9f2817d023504e606185690e161cb444b884d0b7a087c65b8f5909c617540c1814911a204e20a4c5690e161cb444b879b0292426a09cc0c31eb217a43908f37084e36f417490e92d29036600c803b006601b400680c30ad21c2c3968897109a046410f846d01b22ca41a98a1281b3087c061870b0e5a225c426888d1eee08d434083eb1082138c2ea901b0306132c1c7849d21420eca036c785147d003601d803301861a3c006806d01b2021e011808681b3065c2f593e508c64842043cfb702aa00b4a3d81392162490409995dd17620d1c4bd406d8ad21c2c3968897109a223441485bd043e11b47ac806d1f6e15b2019c03b00661c8410280430d0a17a406c4043840a1c8406185690e161cb444b884d111a3ddc00c8ceb16ce423434d846d071e331c64b8d030696021c1898042806700ec00680c30ad21c2c39688970066055c2b6819f032e0b740c2802d09b60b3c30d8f511e72133c1fe8c80832f15a4385872d112e067c3cd8196833f33c434d8ccc832f15a4385872d112e05243bb93a7061a32bc1b28cd0829305243aa869b158106162f588fd0e82046a0abc0c30e161cb444a886102c600b40e9811d0f360a543658ec0823b17ac0cb846b191500ce01d800d018615a4385872d112e213444688291eee223c40f87c30b7a087c236806d006632dc2b685d50996047479b968315f212520a4c6bb19a21a6c67a411d91f2106c5394033843e00cc08e8b652cc62d82036c06d193904761f58b750066123c0dd81b71b0603240ab8547073e2b8c60c406d99024114644400d818615a4385872d112e213444688291eee225443080191a4a33ac5b3869b285a406c82283fd08da0ffc6638d27071e341c64b81ed00da003408d403b8076348a07bc5e3239500ee01d8b68815b1c54aa188b3285900ee08e80f7007603cc056403b803234ac2cc864702f233545a4803a815b33e42ae8aeb071200646958707015a06fc7dc803a826b033409a411d81e6047209ac8f720024d7a08ec0191a5634542d580f7042e06145b4811d19aa158c57581bd11da23ac2de8cf90ada009c7568d2f204e51ec3908503202904760118b6915d60e2468a85ab0e0e03cc67c855d09da06fc11a8b75137651ec09a94ef183a0094aea811c81ef03dc5248019030a1664695817902c6335207bcb6901ee29220a3c6c1029103de0d980f702ce071c3838aeb07122bac39180cf1a5e051caea8d312a2a077a0a3c4f90e4617ac0a393010cc2) (ReplayFast.packedGroup 6 0x39d450b84231ac6041473c402985ea059c0148253048e014404884c7247644fc744871f0dea343c2de409182360714014825300a23ec417b80d3051e0244aab95dd2a7e0fca048c02904a6014482880911f6204040048fc3024e03b42de4101823600a412981c500a2034c0b3824720a23ec409e8217020205540a68163075a3c3a0b1c11b04a601440bd842302c505ee1d68f0882c7094c1d68f1282ab3b1c76784231da905360a68f331e8a3d5c7a8800d067218c41648f6317ad05360b2815482033abc75484231d39034e0828028812306640a640519f62094c17a82fd038a059c17b80d280530eb409e816300520244080816500a20622080c02902c6130c040811b038a05ec21e842b1e0900a60b184c30102046c0e28101005205ee006818503b504060b18081098605ec09e8165208601463c7907f0986020408d81c5001a05f429e887d049e0924080878103de01420bdc11b038a365c006817d201214f46da887d175a092419c8d7c81a7130c0cc808524e205ec049815900be034c7e186e2831b130c0b141858a7a05f68a8940a82cf12fc0b1c17f1d11057e5ee803117a1055e218811a82ab1e0482a904282a715bc2de414d81fa05620a4c19b010905161fa858682832f9c443413980161964a2d82f703ba1794120405b8332016a09ac1af0581047600586850bd255f44f7411b8236000458d411b98e200346f0411989da16d48b9410f8bd632ac13b852b12c601acb89410387260d8a029c2f703ba014a080c8591ad210f42118d6681e7075c00b40ef8dfe3efc062931081d70e4c33440e7801a1c92072c4411f36281206dc1a9000207a2067c55f2989031e647837a816b09dc2f580a4814f47a437d8072814b0504af28862813f1c14214409ba1f61b2494040998e0e0e2c41e408b8b2a3eb203bc1c322b101b6447888d10663ddc45f404388c601a41af954b01c900a66ca84231b2d006626387f2801b0004079800d00da006403b87210bd2022c014809f00ee01b400c800d00860264862809b214a0e7c0cc85e9056a07240af81d71f5e186c46880d3051a550204dc97b05f600fa04cc66700da0064006804300ee022c2b68f6f0052136c2f4872105aa03ac0778099228a0cfc2729179015a1fec88485bd03e61d6c7a7811b043502660cc872112f657bc04c8741014a0fb404d83c107860c2a052c0ad002e1fec20584650611026e30d8c1f053e556cada409989b63dbc2b687210b7a02640ad82ab01b6086c66e8f4e813308646e49179054a4d4a014c0eb00b203440cc80670e4203bc014897b24325a540e4839f0136186c052402980b20bcc17d95ef09060c54ab980290131027e30e91f50afa0d04558409983ea29b2045c06d00ee17a400c800d0086066407095dd20164104862929127fa4fe428b80ac80ef01b400c800d00861a3c045856d1ede066403384db03321a3ca8d8077218a00fc053815f02b62f3c168897b0392034c251813680ef1a3c0cc806723ea54fc09e828901d627cc8e68ce9228a222c155897a80cf53d406380ae80530f9c645401981e6027c006806d003200a402ecc1f015900a600c800d00da02642f48721013e010c7b7856d09b6322c43280291572187433380672ba25bbc02e90c5020200fc7d88deb00f60ac41d98287071e1f5cb0f80ce80bb0264390809f00da15b42f480191ede00340218c8b10ca00a455c84db0c3a019cb7795d101de043c0ce805d066201dc27f810280ef136c14485bd076201dc75e86651f7a087c6de8f231e9e10cc3f8406781de1c8410583410c8a090c3258d75021e16f40ce93131e2100a639083bf0052186c29b402989b64d540168b3d043639047528db5064e08cc4ee401980da0264390809f001a010c2b680eb01ce00640eb951b062608241a58b3d075e043a00cc00d00da02642f4809f008603ac07387210c4e005c1da94f507ce1b6c1cb80192ba25bbc0d0802905523af40688664805316f42b68f6f24b200fc10f8e471cba36f47918ee91da600a405a82270349006604f809900da15b400685e900863dbc07580e7002e0f9ca7a86db01de0e5c333847700ce1c8400c820b0682191432582431aea043c66d85bd033a497c9899407010a139424f8119023629d41a9870b1966288c51389aa823736f47918f370d16108408d41198b7a33740ea8dbd1e463ba479b8f5b1e9200a4210869d07c5033e4d6898f0fda266a033c26900cd026604f800d00da010c14480990bda21947b7856d0d1e53d430e861f23ea5cd406781011f6245141d940cf89b61a3c14b89f305de33a470e8dbf1ea21fbc7a54099801a01b4021868f013102bea8d8016813f00340368043013e02bc067811906da3dac28c81d72a362cf408740cf80da003404f80af2146067402e80cf023302b4b3040cf8bd20fa49fe8f6b03ae531a057c06d001a027c39080af00220c4c0568517275902be036809f055a03fc6c140ad8bde075c311409f80860034036808b8d1e022a04cd51b1915022ea8d9549191501de04f8fce80db010c00c806d02cd01967df820e808703cc0214053a43200b2021c00d0086002c0ee808b1ede019467c8caf19e22d0c061802d260a014c4478999103e18fc1e98c67015d0196045856d1ede0034021800b03ba019401684db0436329466a8d231a5e31c466283fd15f2))) (q (q (ReplayFast.packedGroup 6 0x9a061c2170186085c0a8402783c2009a0fcc3030dd107d600695d8829707740a541efa99211ba0f6c3c7079e19920f5c71f267505460218151033d034e1a8834d16d102465dc80d3012107a6382914a82bb057410088492391079e59589390096298a0f2c6bb0535043e0ee810e82e711740b986ac83c300344768001118e0d3c46541df8e06104a0edcc8704ee15920eac39109290746079854d002d07361d682ae8393005caf28e98838f193cadf80672ba9061614593d5030906f60de968e838b0e2c44e4019a69a00620dfc55d023506f60088dab21ed00ae2ef802a827f0e2409f419f8002067a023c401008d01de35f8076834f168c0d341a58b2a06920d0c317034106e62c99170836f2ed435a404380862da2002c6d1000906ce2fd823e834f1b0471441a58d72499a0d0c5f50371067e0618a48832f44dc45786012c29057640f883302b905b60b586cf02d906361c9954683173e1ca464151801a0d345ee414d82a2043a043c5eb00d606a40a680872d4a42cc976414d88c60d5c45181cd05d618ec0a6858c815f53d405741878d2a266a0b3c5e10c2d051e27991f4828717b4311408b8e0e022a09fc6c10f11049e1578273002d033e14c832a813f3e14b1b406f98fe55f2034c1bb133d010e04f8a6100de2c240348b3700862d342c980cf0e02003457d8393060e4a8c5b28b5525f217ac385806d024e0134396409f80de2c240678069013e2d9404a800d13ce2bec005839325f252ea04fc0c30086033c0348c6703ba002c1e9887916c227ac56e930480df01a497c8b55019e01bc5b285eb166e010c5a684e9001a2bec388809f111e22bc396867107a6296c40e8831117d027e0068afb0e2201a497c8b55019e01bc5b285eb00862d3459b881f14b60f4c338806d0e5901be03487010d2602545aa92f9001a2bec388872d111e01bc530804f147224da037c06925f21a4c04a800d15f61c443968897109a223c419881f13ce010c0678053027d010e04f806f0086206c04a8069166e2d549d38711001a2bea04fc04300de033c016818d0f3501be0678043005a06340678069166e010c594859f005a286c530809f1686156c273800d13ce074c6b7814300de1dda0a1c9bf099205ba04fca610086286c0678069166e2ca401689eb16aa050c2d385b90b7600344f381d31d12027c4df816f061e55e204fc70b0b3e027ca078fa08287033c0348b3700862ca45308b5509f200b40b3800d13ce074c0a18937028e046a0b3c9bf23ba05ba0a8c5eb00e6075cb8a846b002d01be906804d87a619c2021c06900622d54026846313d6033c05586c50bd601ac59b804307a60f9c0858b4309f253e41de87a30e3e395437f92a102cd01360348b3728ee02545b280cf08ee01a459b8701118a231c0378151126e14b45aa92c7111e223451c8f7714c2062c57d8187168601340978974809b065c02692270b4e404c1c79718830f4b1c44b884d111a3ddc84685ad2b4650ac34d839907363fa4b2c8186833709bc1d0837c832f04c40c5804d2e3203cc1d6908b055d01361f38d3308be013430a91932b95062e18894ef24820e7c098812f04e65c6427e83e70099054603381a680df2d940678069166e2c240068afb00de019c53092cd16a901be584800d15f60c1c04a8b6500d214b43fc92c70eee0e4c44784b1205101b6274806c80d3033c034818b02a201bc0c6c1dd018501be03780c3801a279a037c11b031624dc0348b2914c2012c0b78063143601bc5aa859b0ad2133c26d8e170d0a078484d406f80d2062c0a8893716aa2ca438080c300de2d7433883d3163657cc26781dd25d229820c5c02f16ba01a400689e70bca27ba034c069019f00bc5ae406987d62d540cb818b00d22d34067818c832f003409a418b8d3e2d9449b818b031b06bc5a1418b96aa271c2ce83eb0ce21c04387872d111e225c51c884d14c233f40678b4d0b5a17542658d330f6d033e38783eb0ce226bc06784cb08963fba0aec4e902b9062610185f282071aec1328307020506160c281891b8a08bc75a4189847a08c46b841859e02364c11b8e9082fb172c2e9962082c33b3c7ab86311e6504ee768862d1e6904de68c85bc824715bc23a40479c763dc2018c00d212a062c000834f03f100be0068030801f00bc023800e817350745b4406780ce048c30d954b1a9212d4a368059024648fc30280b901e61854033861b2a9618146a484b508ae4b8427081370765048e0338161208e01645c89219152e0b3418a83b1247e181405c91cd0c460f9c59e801704e606d43478123027629bca4084988247048c84880d10ada55cc9e4416180ce05f491f8605017205845c8852b04ea43020b0c61b02c203ca0bec3b10336064c90c92e10c3609c4aa590651a91019e0cc806682f716443534167818a0c6a0b1c4ed0ee5055638b83930bfd05360988ef0827b16aca2482131731049e91595ac820309843ab857e81db0e2cb8340d581aa1102069c34d06a22d12048ca2b069e2752028c00d100900a602882530052066408d81c5001a0634048853d281603842b640918122034c6af84231ac1034e213842b1ce502467368d5d087a39ba028c0510332046c0e28029031a0244069842d084a357a069ce6d087e3572048c19902360714014818d020a3f5a028c19902360714014818d1ce2) (ReplayFast.packedGroup 6 0xa9e01388428417009c10541e7804e079a048c02701210546013815081bf009c06f41c7804e071a0bcc02702f1061e01381868173009c05c42a5804e34ba151c0270fcd02260138088803b009c00e42a1804e507210dc02704350a7e0138660853b009c172429b804e0dca00dc0270035008601380208533009c31740cb804e032a14bc0272b0d0a56013864e851f009c475428d804e0d72145c02719f10a1e0138ce6850b009c5ce4283804e2a9a140c027165509fe0138c8284f7009c6524279804e324a138c027121109b601389ac84d7009c4dd4269804e2c2a133c02715f9098e0138a3c84bf009c56c4253804e348a128c0271839093e0138a78849b009c4fb424b804e2852124c0271585091e0138a2a848b009c5314243804e2732110c0271271084e01389dc840f009c4f44203804e25320f9c02719a907ae01395be83b320c47bb8ac92025062601395d482ff009c698415f804e2f720a6c02715d501a6383878910423fdc1dc806928dd052e0138d2b045a0ee20a3c58f04b9051620484592a0d050e1f38142828333640fa413f89e607d209ad0c51f6242d2072c0e5023504ce3928410825b169c08ec4dd03e9009e006802681df480c0fa40d18b0e07d205fd3b103e902eeb798938815f0f5408d40ab9f1e434c5cc4095ac2209dc3589259102d024e27687ad04f222bc08888330dbe029a03fc11104c2024c970406f80b207d411f812903360fe43028085075e116c51a406d9ed60882035c1f30235014e5aa8939161658c45a2404d81a212dcae5404587d652f40b9806f08c216c2016c8d105b9009e0228231000201ac08d8027009a27ec016803100da010c061834f0eee32543858bab0016014c396864917aa394444788952052178c06687c3103e218431b86350a2a51bc28783f707b613ac109402d8002009c016806dab4e2d92016c001005a0d3c021402d804e00b403582310e16052c00089fb008a013464a909b179204d47e4404d8f36014c021838b1ca100b60138231000201ac01681dd009a013c0b7800100d608c4013802d009a0774027893f0d96011408d807f0eed01360008231004e01ac0268045023601b403fc56916aa0d3c4f8406d805a077403686cb0eee27bc49f406d93de1222026c02700d608c401681dd0d960114000811b006237543cd8776804f000403585eb008a08c408d8043069e1c2c4f8872d111e0134633861d14ee1a141c4802702ee27bc3a5893f2c19009e448834f17921c040188bab004e04fc0368bb717360ef40fa404d8e161cb44468f77111e207c021834f17920f4c0268031175601fca18863f0a1a07d4192894b09ca1ddc02991f90e950136021834f17921c040a583eb13de29dc5cd893f02de0132022c231000201ac380811b0cce1cac337809510f219c40ee83d300860d3c5ea8a7707122f24022859100fe2eac7dc811d173601360268e5080ff31e49c2844b103a479c7bb820680a30004028406b80d600041a7815e80d70b7c163404583ea011403585eb22be051c05580af002a307ca42951b0176162405f9467139201fc09980e9801a27ba05fc0af290a58f48e081d92a3655949f28469224902ee05794852c7a4704ab2806b028e3efc2f5915f0236025c168803f01aa00342998724815f01ac0a380ab0bd6457c9888144815701ac0a385eb0156161c8e0915f0b1203bc0088fe5002600346968724815702ac035915f1fca004c0088d2d01d21712055c46911e901ae2f591c108c602ac03581a91ade10e48f240458bd607d4022951b001635bc05d94f5000a118c055806b015e47942428243008e07ac09b40bb808a04b42f5951b1ade002c8af91c10282004c7f280bf0176161c2c484691f9a03ba05dd139225e221c80480ba817f011400585eb2a3635bc8af814100261214023865f03d61b440bf85eb008a546c6b7915f0016050405f8588828335bc00b931113da0034aad8141026d04b6449814c808b0114118408785fe0eca022c087008a5524ab28d2d238217ac04380452a920d24ab29035048a0d5c7de8247025a080c0c483a88407021c02281472382552481a8247025a5594122835721ea11a474483b3021a067412e82030109091e8e08087008a5524ab29035048a0d5c234833302ff05fc2e242458bd657944a494d92ab61972043d1c129ea118c04383572aca5c5c6b78374808b17ac8e0814724221b248f390fb0b0e16341ab86d1008a0ddc38f865c84871aa4519864c808f011c3ac424187ae046a11fc193291107d668a81f500022d32026c6c1099e4ba40268776847b17e4008827d062e058403594ce846f0e2400089dc846b10ac08d4233887a046a017c02f106d08c6061819e845f109c08d422d87b2046a113c47f1fb105762d5815c83a7136c38381d31a6d0826273877283a708245aa406f80de47b41f5868f03a61c9c81a4161862e0ae209dc13b02c1088e0e981fb04a900ee01d915e827704ec31586291d8508862919041155d087e1f48142843313d488041e183c23762109c1e10e99083e26380748417328c553826517f5025e16886d522ee12ec04b8cb08203165c3ec8831022e04048db40bba40e4884b6980bb26210826559811a840322f43a141fd8002010a0cbc393060e1c0c38b84e70b5a42342ab81970225030e00080c2804f00345d58bd51192)) (q (ReplayFast.packedGroup 6 0x5437e83010dee1becaf2808d02e60fd41e983e707ca0024028829b0bbe2fac065879e802701f400a804f08ba119c97783af09a1000ea778015009e01dc037806d02b600a490a800300f2015404e8753002617dc1e383c100d6017c2a180f880bf0054027807700da056c0149215000601bc02a8753078e0f3403c82df0142056437b83b317d61fda001c1610006017c063831903a900a600a804f00ee01b4037809f05be0e8c10080290765027e00a804f00ee01b40ac815b02c201bc04f80a30142027407380ff1ed60d9c05e82e107860f242b6806a81ff0054027807725ae0dc40c089130ca616c435686410caa343412e819e81cf0054027807700da056c0ac809f01420eca04fc015009e01dc037808500be031caf282bf09c203f424a80f101fe0f9c85582971ede3cdc7a7822f1b7901be00a804f00ee01bc16782a705aa131c3734077ac960dfc1be86fb2dfd01be00a804f005605840368159016e005a036c193029100ae16182cd05a9007602882a500561dc41138076802b027c037809f025201b4073809f0252066c1fc8141002a323c25f80bf0039039e04f812906f61bf40d0409f813e06940bf80e70612027c129811929de057a08cc27b089a16ac00a80510bc21c0c38b81190dde0c04971837b10720e3c45a95ac81cf027c07341a584ee47a41be86fb03b5027e129801500a21c0c088800d0002010c04f817f0bc20694b8d81b98b56057c0f98717060613a47fe8f7e834b05fc2c885ab02be1c5c181811984f611348b9811909d20a2c80481f2813f16ac090811104ee069453e961108961b148b18839116a1cec38982a5179e027a0d2c1f103b505762c882e302b906860cd83f905aa07d411284bf02b6323ca52837c828308e402481f481cf0664302405d8b56094a00ac0150252050402e84bf00db0b5416182c103910176094819b07f202140638c8f047e1bf437d8319062e0df415482d52622188a024c2c5058e021200ac0670436019c655817f056200540a990091956019c2d3817f04f607cc05781b92376069200accab02fe019c024900900ba0034036800b09b6086c14b827b089a3d0c16e82db01ce020c00a820d03d9039e26082dc80db012465586d505320a94033831303ba0bdc10f405d8092402407386f503420af4036851b2ab901260338cab00921bcc37b817f04360aec056963b0c3a1a3c443805d04f602bc0f942bb8436136c0bf83d31fca307c02e871f05321b549888f470563113413d405d86120c3a024c06700ba01241528cab05764904a77839f0562179c4bd42b18622019c10d84db0bd247ac0218cab02fe071c9a88cb5056209ea15dc067043601241528cab02fe0b5c1e982bb04f50b5e10d84db001605fc13d81f3089a02bc78e82d70a760b72024c0671956189c14c86d500920c4e26d821b062501266558627053205fc2f180670612071c32c945b04c2012410d86a110e609ec407933c8627189c34782eb1ead0c3e13d80cb089a06944038831052e15e216bc44d0efa3c7416e84c103d90aee22681a5100e20c4129944903e50ac6226826102220ddc84082db1c7e113415d83291d3d087e157827314d2087c557414182520a9c0a081f5079a0722153c12905ad0a164188f770be2094c14582a708962284356409384a6024cb1b425989ce144a127c0c305450236040807d0119052e0e586ae80d301a40a5424d849e012c14240c181821bfa125c7dd01e906ce0d98050840b178401786168153093426d83e52232081412584e10152115c569871f09e2199c69681ff1f7e0962126c20509c2136c249848d07ca115ca36911904a62b4c12584cb27520a2c6f181bf049a0cec068424d9bc60a2c000804300a21c0c27685910b5209342fe8295053617542428af510920a44158424d8b52164412694992c2d0936000804300a21c0c135838b20d1081688c824b0cce12dc25d865f049a081456942a784a63d94145424d849612dc25c824d097612d488c80510e06494405f8001054e1554129815f0516010c8cd83030e3a16a4276817f0f7214ba153c667049612dc25d865f22322b4c26d81ff1b55014e148805310461d4427682a7050d09c608882d48497446400442138496090c109973d04e10c3609f851e85d70bac0cf430b89724dfa184c5910b2a09e217fc2d104560b5406880112d2d0be612092e885eb04fc06842ef85a20b5a08dc41b02350bb621d811a85d719cc08d42e987ba046a173c43502350b961fe811a85c7158c08d42e18ade140a16fc56f0b850b762b7847085b715bc23941f58b1207d216bc58b03e90b562c681f485a7116c0fa42d188c607d2167c46903e904be09781f4859b11ac0fa42cb88ca07d2164c45f03e90b1e2dc81f4858b16ec0fa4131826207d2094c12903e90b0e27f81f4858314040fa423989f207d208cc715023103b638380ec842317dc11c41ef896a07ba085c5570215011e023821084330fa410c403b8bd600ea146c0c305190afe27a8b4e82070e14081410b8b32042a15ec9850a390aee2ca855883cf1c1c0f38d34857314ac1e9851102350ade135859d04a5035606a811a8563208c44240938d8a024a126c4f10ad647da0c7c5ab031d091e103824d0226091a156c8d702350aae00a90728177211417c8126804f009c05d4053804e014a11bc027046d) (ReplayFast.packedGroup 6 0x12400c84c3054a0a6434496bb1e820b94048405f8df6188c18b83190dfa017c4af865906ee4c4416a40579f8e010c3838015056e01a40bf826b04a60e2c03b805100ae07ac04c80ed10e222bc92482a500da0a2c10d82ac80af050c02b83ad06f20dec1398131002d015e15a812700ae04c4160808505a60b5203bc043002a09ac1c5817f0e0e0adc35b8789104201dc145800703e602e411682e30a2901de00a82b7008609ac0bf86b701da22bc1c587070b5a42341c7815105ee06fc3ca83b280db08e42c1406984ee07348de402180060082032c4e900da3e2a010c25303fa00340af830304d6053400381f305420c740b78707056e054401087891fee0cac02a806500ee0b8c034407782fe22243c382a5006a01dc149886e80cb1c1c3c48ff7065606ec15c4021801a057c38b8253029a001c0f981fd05420adc010818900ca13a42d582e30f5605a4287407d85a21252032c29b053e17ac08e82d1058a0b1c3f290fb07ea1c7c0c540078ad6001a00ec16702fd001e27891df001a057c0008065000e0074004871f0cce003403e817f13ea021c8f987eb019257941c086c500aa094438b87c107264b52043c00109e2001c032801d00121c7c88b80512012018c021827b005e053413588a7009602a46fc82ed1bf501f603e8065029901f6000800700a247cc06481f900850196003801d15a6001c00e80090e3e199c278806500fa47cc28e87eb1b56313c06b884503fe4b7c04e82f1081e2e0203ec0010086402415b800700a20074333800d05ee057c13d826b06060e2c0ef87cb065606eca6e4065819247ca00ed0cb00ca007404b81cf07a600042b59009056e06ec00380511b56021c03e8fc4812f15ac278851f00ca001c0008567003a1a44021856b201201443db81ad035606a4b9980a301ca0f4c050817f0d5e025c06a40a3800204d2050c2b7038a09aa04fc24525d20882032c00700ca00042b590cb037a0f4c80482ab056e05c4028801d20e602740bf889d0ff257941398379075a049a04ec2751462022e15984910d650076003800120120adc86583d300a2007414d802f1f89019686580012012021c03e8064810f001c14e407d808601ee1c5826a80cb402415b83d3000e014444e817f2d1e44ac0068fc5080e0a944fa831b2e2600ba01fc24d0405001e2b591f3000e035c86583e901e613c40039009035e035c86583e9206a186430d80e300c63eec8588065007e01ec03e858313921b74152829905d6093c7114065800e432c30d80e309e240240d780d707d240d47dd80630ad6160c15282eb049e351c70e8233046a385c7cd8e1080bf4e040a8404784c200d2003c0070006001c05b800d09e2432c1f4805f002e57942ba827d0b06011c0fd80d880bf02dc8e6800721960fa407880fd0ad62dcc05b84f100be579472a85830a9e15443a3846f03de130414c821b1e6a36ec11a8f5280bf05fc00390cb07d203f4071856b056e2dcc05b84f100be0c5c2ec81c90b06153c2a8816f00c61b2c15280bf05b6019404e80870116088204ec2810e0e01da043c44d0096384c6a182351c190196122808b0505017e86583e91a59001e00680b709e2432c1f583e9002e001c80480fd00be01940318583054a227c34782eb05321b54711818505450196a8d8adb0d1d017e00390cb07d60cbc80487f9056e02dc1f4805f0452010c0e8800b04c21c1c0f5803480bf432c1f5829f000e0cbc80480630ff20adc1e991190436079c444880f04f605340d3826a800f13c486583eb016e0fa400b86f72012019486583eb0436446428d800d01ba0fa405b91cd20121fe415b80fd002e06c40da80fb00c6079c02f808300fa419c043829f04b61a1406c8299000e00d40a68e1905263aaa02fd0cb07d6446428d80dd01e24024031821b01fa0f4c07d805f01623a24061821280bf432c1f480b7239a03c407e8017036206d4042805f2382052c7c294df028e227a02fd0cb0a360374078974f0dee13c4a5b82d505be13c41f5821b20120f4c5f585c101864e04109401180220c5c7f181a92e8a5aaa019c17f04ce091413480330205017619580c30606081a02ac01d00a200bc02194f102bd0076044801d02dd0066041931b0031013e16180d0808b0a9438c82e51ff500d6152804f02fd000e001804500bd00a60af80d3033d000e00a829f005201140f9806f000607f4088838900ba00d2027c29901ed011600e80150006013c090809d008a064402a95dc813b0054074406d911220e4036401d801a00749288002803b402402f8015009e0284018806f00a21afc381809d0bee07cc00181fd02220e2439b8789013e1ed442a844b0d6609841bb95cd00390276804805f002a013c0509579002217e404e40a1825200ac0b09578813f164c8d7409d802e09f44c586b309821d4a03bc6c70e2603dcab892b280df00540a6406d8bba1b9409e405f8006094c00a804f001a049408881fd0002506c01485ab03e6057c0dc87690e2e177441c88b50e761b144584029825201ba009c14d00860e249594003a9de0054027807702c201bc001807d002606640ac92ef000a0a9410a871300520dec1bf83ad00be03840c095790062194c0a283e700121a1c1e9805101b60a6c12b8e81080e08dc121405f802a013c00287250302194c00b8913078605ca014c005054a)))) (q (q (ReplayFast.packedGroup 6 0x3d9c845813b017e1a1c3a991e680570a940a586af027617e42a240278462004c0038021033a0654084810d02ea021401380ef07de088c40a8146804b08c40098007004200940ce819502ea0214013813f061a14741f787b7020e088a013c21b09b6004c0038753052e1b2401e40258436136c1188013000e008420a82a50766269403a802502fa3ccc1728286804b44940098687029600ec8f3908b06d1008e172828a8043004c00385f70042084401182190d5a16c40048013000e12ec263821b0d0e0bd414b8f548047004c003808d082d008600982310782008c0038461059a054c14b802118ce086c03840218782004c27a955d0046001c23082cd02a60a5cb4182a500c6086c79880211c29008e23084da80430b940c340138026006e00080158086037c1c5838900de09aa009c0130006094c01881f30e0a0054444882500360a2c91a80c9201e02e200dc1f30e0a00c400a825310ea20c40098021001a057c38b801b0b5613a4a24876903b2112c0888301014e02ac0bf401b80260084006815f006207cc38280150e6e1f2c00180190376000402180b929e1004e0fe825103e6004c13582530e0a00c400a8875106223dc444882510ee22bc39b87e1054248d4006828b02be08e4012401384a200c400981f30e0a005439b87e100360164006815f2d8601fc844401b84a2008c006801a804705340f98705002a00c41298013008a0c1c1c9871702aa04540118111009d004e1188013005a07cc13d859f0e0a0054129802b001a043c0af802704a2044c145402b802a07cc13d859f04a61c14444882500a21154145800d004f005400081f304f6167c021802d0026094c144870510ee22bc39b87e102be0c0c38b806504720094128806f003206ec0134025a11200ac3de401383e6005413d859f000202bc0098051005e01dc0fb401383e609ec2cf8705002a2224412802d0002010c057802504a200340af87170e6e1f841c996c3023e004a012c003004209ac012828a805b000413d81f3005a014400a87050b3e20f442b8453111220940218077292500b60bf81f304f6167c3828015018600040cf802d0cb2002c023402d808607cc382801504f6167c4448825107a21c439b87e10f12053403682a5001a01ac0af81bb01ea00b4013406d829a178c0f2826104ca09440109241051608240af406b829a07cc13d859f001a15c40af83d301ea0944010828b1ede4d0a027c2d105de0b5437c83f480470b442f8919b0d661b141308022806f219c0bf402b8222169c0fa4015802a0a7c061800d03d60a740af819f0bd61c5c0058c67021e516c60f825100ee086c7f2921304a60e4c0bd801707ea013a012c0cd04b1005601280510d6e05fc0f9829b045a000402180770056094400a800d04d6057c181867911b60542015c02500a21adc0bf829b00ee094c000804303e608b43988733006e09ac0ae805905a21264265804504a60e4c38b802b025a48ba01bc3050c7e19e440e800d02a206ec3ec815f05ee5864b61402b85a20a2c129819704a202540398a7d0df2083c0684025806e09ac0f980250e621ccc0008043017200ac010814d031209442f58305010e13a408b81010f061f04067814e8057094c144803704d617ec23b806b0d2602d403d86c304a200ac3e8889b051901ae006800100d6002c0a8406b806e000405c86d5053205440ee865905ee01dc7b3825501fa04147254037805a019c001802503e6071c12980370b5601b4a24844b013601dc29583d3270a20747bb806a80db20e445a806b8f7a0116006815e806f17ac168811d21f608ac1fa81b500d900b60018250804b00941458f6f005a09440e3826b03e6139c129817f0d760534397800d02be1c748f5804301720c0c91a8745103a06ec418875100321a5c971402d804a05fc35d814d0516430c0e3825303e602e491a881d001a3ddc3df815e804b0a2c0f9802504a600b416891e70d8a00dc1e9810a806f0b448f385eb0d660b64311807d09364a040018036805b01ac129828b0b523dbc0f985eb0e6215b402283d30c3a00b43478285108e175408d807880d7094c14585a91ede07cc2f587310ada01141e9861d00762dbc01682a500d60b9499a830b1e6d0116129828b0b524d0c40e8285008901e614b81531e6d0096033872f051602d4861826b04a2010c03d8253004a00ae2f582d123ce1acc0158079002e0b0406280d10dfe131c09b871f0b61021e11c82fe80f717ac05681d704ea022a03cc3e70cfa050a015c02b05aa0b0400b407784a60b8c0f940698bd60b4429582ff09360aa487d405f876e0b5202bc27904360be2026c4db04360b94707404982c23daa020cfbd092a013426d402784d6057c13d81f301720e2c18194f303d1006600c812f00f2020406386fd07460df413b817f04c2010402183170df604ac00a82b705aa112c9888623004e014200cc01905e609bc157401980ae579402b86fb009257bc643801900be07aa024c0571f8e012202fc14300d101269c8817f0086017c02882af0dfa005415b826106ee0b54225802780f6503200ccfc700ae010c188805f06321bdc37e801505ee0becaf782cb00a21c1c15b80d10b4e4cdc0248019036e0a6434496bb17323ad41c5802680d3015c18c83110dee1bf47e395e505920b540688377266e0abc92c82f72bde) (q (ReplayFast.packedGroup 5 0x7c37a8001000605bc006800904761a048fe81bb01920174021401f800200340048231006200845af800302de0adc39b87cb003e032402a401f800200340048231006200840288b5f001e004c001816f056e253c00f83d3040a05fc2f8823d0065007e00182b710ea004c003852301de139437e829703b2057a007c0210462000c0008009006201445af82b702de00dc10d8035003e003c2f8824104d600bc0b6403780022d7c028825f00ae09b201ac2b70026001c156824880673dacaf286fe804308c40048013047600c410b8001000605bc15b8007001a0a441458253051e010c0a6815f04d609ec2d6870727022e643628009037605ac01080368063004c14f823b053500ae3838042804f030c012c013000e091c1314021809622245cc907702d616fc407839b0d3a0784243401f856e003c120801d0386027a007c013000e09fc15682788013008436a829900120094010800903d6003c14c86d50026001c152871300060adc118800103a6003409c816f0516007c1294009801e008414c8013000e0a94389800302fe178c118800907d62dd434f848f03ba035c00b818900720b24225829725ed002600780210532000c15b817f046200040288b5f052a002401382f711ca005441e4027856e05bc01791e2801f08c4152802102fe178c0008013000e1c4c36a8299004e11dc015805116be0a540048687001a1c94007805b01c200cc7278823064e023c75a84e50f39003e14c8013000e0a94389817f0bc60adc3fc8035111221dc43a84072612478c41c885f05d2112c0d180530c6a003c09f80b300bd00ae009800707d62dd424781dd1b0603843db800d026600e2013c01300420a6436a82310002001c0f5802703a6003409c808913de0adc01a820b05161dec129402780420a6436a802589b6086c00486871ead008e003813f05a204dc0134021801a08c4009802502ee001c01084150d0e00241528013000e00ac14b8153004500ae009800724a2013a011c0231e79009e16882f4804b003410d84db0462004c0038001004a002409c828b04a600540bc829f13de018c0f382ac804b004c0038021082a08c4152802505ee0bf44f78061005a01340a6827b009609aa012c013000e1c9410d84db0462008420a82a5004a020c0408027033200ac34381cb0272018c06c8f67005a0b940268ec3007e0ce478296812d3a0302016c013000e0a2a015c21b09b60a9400980070055009e10d84db0026001c0108415054a0ecc013802b80463cca013d0670106004c00387250d0e072c06c908b06e2012437f40258436136c0098007004210541528025004e0ecc89280750056) (ReplayFast.packedGroup 4 0x4c3838003056e00443408051052a17843c48013000e0a2c0b1815e8023004c003829702fe000c15b81bb002200ac0288295003a478c173825302ae41a2015c013000e0fac34f804104321eda00bc013003e005c10e87ea802f112c00980090006003c00f8029003605fc0008043056e001c01582d3052e005c3408051281a098424540178026000c15b81bb0022005c7b5802d01ae47f2016c17f0e0e004c02882950bc21e24aba8f8e8057004caf2817f00060adc00381230cba006405f81bb025e04c405d80f315a6478c02840298be209dc052401f8002005400f800f0012000402187072c6e1b142f880730026000cb8982b7000e0a2c129827b01261dec166829d2e2a03ca00fc00100861c1c00182b70026001c0bf81eb003621d400f8831051609ec7ff813e803f07ac0bf8001001e010c3838003056e003400980070e6e1e2443a87cb10aa20c4145815f0606007c7ff827a803f00040218009002600640dd832b01920544291800b07a606ca007c01f001d0086009800705160ab4129401f80060004010802b003d0086009800900020a6c0c480310d0208f40f1401f84a6007c37b8001000605bc15b800d0e6e21dc3e588af00420144016908d0f5a06fca6a82ad071e05940a6837900520a3c0178261042e07847c140218026))) (q (q (ReplayFast.packedGroup 3 0x5fc128814d02be00bc125400b8002004400a800a80230adc0bc971b0025002e001800d0012004c005800f0022001414a4011802604fc03383eb21a233f4034802b05921eda007c013000e086c12982510516057c0df80ea8017000c006800100861c1c004800f00a2002c013400f8002010c383800f04360082007c0090026003c002c0050045003e00080430e0e000c43a886b0e6e1f843c4800d1046004c09f817f0bc255a40dd81c1004a0bdc15782610d4609442258271236d000e00680090002004c0038003056e003c021801f0052006c00b801100320bd40dd833b1f663fbc24a8051052a0f4c00e401182fe) (ReplayFast.packedGroup 2 0x2400080130016022400882b7002a00140bf81890086208c00b83d307d608140284017856e004c00281890e0e1cdc3e580ef01920cac0dd868100a2070c0a6401580220adc00180010016022414f84db0436018c0f3802080230034005801313de004c09f955d07a6000c000800b001a00241f58051000a)) (q (ReplayFast.packedGroup 1 0x57c2c881bf1136063c0c6800f03060444302826a8013000c00680010112002c002800904a61c1c0af815500620d340cf400b80060942002c003001a) (ReplayFast.packedGroup 0 0x980070516002c0028003001a0004021800904a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44253 : (runProg 6 (evenMask 217) (s44253,get4 s44253 0) p44253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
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
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h56 h63 h64 h66 h69 h75 h76 h94 h96 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s44253 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3663,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z948,(R Z5132 u100 100),Z948,Z948⟩,⟨Z1788,(R (R Z5548 u56 56) u120 120),Z1788,Z1788⟩,⟨Z2566,Z6978,Z2566,Z2566⟩⟩,⟨⟨(R u71 Z331 71),Z3830,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1072 u69 69),Z5226,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1936,(R (R Z5722 u56 56) u120 120),Z1936,Z1936⟩,⟨(R Z2691 u56 56),Z7490,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u76 (R u75 Z577 75) 76),Z4915,(R u76 (R u75 Z577 75) 76),(R u76 (R u75 Z577 75) 76)⟩,⟨Z1235,Z5330,Z1235,Z1235⟩,⟨(R u121 Z2128 121),(R (R Z5821 u112 112) u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7732,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z751 71),Z5012,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1499 u125 125),(R Z5446 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2334,Z6816,Z2334,Z2334⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z975 28),(R Z5155 u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1822,(R Z5654 u100 100),Z1822,Z1822⟩,⟨(R Z2610 u122 122),Z7034,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 Z363 71),Z3875,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1101,Z5262,Z1101,Z1101⟩,⟨(R u7 Z1981 7),(R (R Z5747 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2741 u61 61),Z7553,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z628,(R (R Z4934 u56 56) u120 120),Z628,Z628⟩,⟨(R u28 Z1291 28),Z5364,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2186 u122 122),(R (R Z5848 u112 112) u124 124),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z3059 121),Z7810,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5033 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1581 96),Z5465,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u62 Z2367 62),Z6858,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3754,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z997,(R Z5181 u124 124),Z997,Z997⟩,⟨Z1838,(R (R Z5673 u100 100) u112 112),Z1838,Z1838⟩,⟨Z2644,Z7163,Z2644,Z2644⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R Z4241 u56 56) u120 120),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u7 Z1141 7),(R (R Z5282 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),(R (R (R Z5771 u56 56) u112 112) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2792 62),Z7607,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z654,Z4956,Z654,Z654⟩,⟨(R u75 Z1381 75),Z5385,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R u75 Z2224 75),Z6724,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7832,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z879,(R Z5061 u100 100),Z879,Z879⟩,⟨(R u65 Z1692 65),(R (R Z5485 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6880,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3563⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3789,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1023,(R (R Z5205 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1903,(R Z5694 u100 100),Z1903,Z1903⟩,⟨Z2663,Z7395,Z2663,Z2663⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4681 u56 56) u120 120),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1177,Z5303,Z1177,Z1177⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z5797 u112 112),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z2935 57),Z7668,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z705,(R Z4993 u100 100),Z705,Z705⟩,⟨Z1447,(R (R Z5409 u56 56) u120 120),Z1447,Z1447⟩,⟨Z2250,Z6789,Z2250,Z2250⟩,Z3359⟩,⟨⟨Z908,Z5092,Z908,Z908⟩,⟨Z1732,(R Z5523 u100 100),Z1732,Z1732⟩,⟨(R u57 Z2512 57),Z6899,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3672,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z958,(R (R Z5136 u100 100) u124 124),Z958,Z958⟩,⟨Z1802,(R Z5559 u112 112),Z1802,Z1802⟩,⟨Z2579,Z7012,Z2579,Z2579⟩⟩,⟨⟨(R u7 Z335 7),Z3840,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1076,(R (R Z5232 u56 56) u120 120),Z1076,Z1076⟩,⟨Z1949,(R (R Z5729 u56 56) u120 120),Z1949,Z1949⟩,⟨(R (R Z2714 u120 120) u124 124),Z7500,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4919 u124 124),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u121 Z1265 121),(R (R Z5337 u56 56) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2151,(R Z5826 u124 124),Z2151,Z2151⟩,⟨Z3018,Z7780,Z3018,Z3018⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5016,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u62 Z1518 62),(R Z5450 u100 100),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6831,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 Z979 28),(R (R Z5162 u56 56) u120 120),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1826,(R Z5658 u100 100),Z1826,Z1826⟩,⟨Z2619,Z7061,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z367 71),Z3879,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1108,Z5268,Z1108,Z1108⟩,⟨(R u7 Z1990 7),(R Z5754 u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2761,Z7559,Z2761,Z2761⟩⟩,⟨⟨Z635,(R Z4940 u100 100),Z635,Z635⟩,⟨Z1305,(R (R Z5370 u56 56) u120 120),Z1305,Z1305⟩,⟨Z2194,(R Z5858 u124 124),Z2194,Z2194⟩,⟨(R u28 Z3081 28),Z7815,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u65 Z843 65),(R Z5038 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1605 u127 127),Z5469,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2402,Z6864,Z2402,Z2402⟩,Z3519⟩⟩,⟨⟨⟨Z247,Z3759,Z247,Z247⟩,⟨Z1003,(R (R (R Z5190 u56 56) u120 120) u124 124),Z1003,Z1003⟩,⟨Z1844,(R (R (R Z5677 u56 56) u100 100) u120 120),Z1844,Z1844⟩,⟨Z2648,Z7168,Z2648,Z2648⟩⟩,⟨⟨Z440,(R (R Z4357 u56 56) u120 120),Z440,Z440⟩,⟨(R u7 Z1148 7),Z5287,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2024,(R Z5777 u124 124),Z2024,Z2024⟩,⟨(R u63 Z2839 63),Z7621,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z663,Z4960,Z663,Z663⟩,⟨(R u75 Z1387 75),Z5391,(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨(R u75 Z2230 75),Z6732,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3322,Z7837,Z3322,Z3322⟩⟩,⟨⟨Z886,Z5069,Z886,Z886⟩,⟨(R u65 Z1700 65),(R (R (R Z5491 u56 56) u112 112) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2456,Z6886,Z2456,Z2456⟩,Z3569⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3800,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1046,Z5211,Z1046,Z1046⟩,⟨Z1911,(R (R (R Z5699 u56 56) u100 100) u120 120),Z1911,Z1911⟩,⟨Z2668,Z7409,Z2668,Z2668⟩⟩,⟨⟨(R u76 (R u75 Z520 75) 76),(R (R Z4699 u56 56) u120 120),(R u76 (R u75 Z520 75) 76),(R u76 (R u75 Z520 75) 76)⟩,⟨(R Z1205 u56 56),(R Z5308 u124 124),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2089 57),Z5803,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2941 57),Z7682,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4997 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1469 u61 61),(R (R (R Z5415 u56 56) u120 120) u124 124),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2259,Z6801,Z2259,Z2259⟩,Z3382⟩,⟨⟨(R Z915 u66 66),(R Z5100 u124 124),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1746,(R (R (R Z5529 u56 56) u100 100) u120 120),Z1746,Z1746⟩,⟨(R u121 Z2535 121),Z6925,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3679,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z967 u67 67),Z5144,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R (R Z1813 u67 67) u100 100),(R (R Z5570 u112 112) u124 124),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2585,Z7020,Z2585,Z2585⟩⟩,⟨⟨(R u7 Z339 7),Z3860,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1081,(R Z5249 u100 100),Z1081,Z1081⟩,⟨Z1957,(R (R (R Z5735 u56 56) u112 112) u120 120),Z1957,Z1957⟩,⟨(R (R (R Z2718 u100 100) u120 120) u124 124),Z7521,(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R (R Z2718 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z599,(R Z4925 u100 100),Z599,Z599⟩,⟨(R u121 Z1274 121),(R Z5354 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2160,(R (R Z5832 u56 56) u120 120),Z2160,Z2160⟩,⟨(R u57 Z3022 57),Z7791,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z785 76),Z5021,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1565,Z5455,Z1565,Z1565⟩,⟨(R u62 Z2351 62),Z6837,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3472⟩⟩,⟨⟨⟨Z141,Z3733,Z141,Z141⟩,⟨Z983,Z5167,Z983,Z983⟩,⟨Z1830,(R Z5663 u100 100),Z1830,Z1830⟩,⟨Z2632,Z7075,Z2632,Z2632⟩⟩,⟨⟨Z386,Z3883,Z386,Z386⟩,⟨(R (R Z1126 u94 94) u118 118),Z5272,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1996 7),(R Z5759 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7563,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z644,Z4944,Z644,Z644⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5375 u112 112),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R Z2214 u11 11),(R (R (R Z5869 u56 56) u120 120) u124 124),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R u62 Z3191 62),Z7824,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5044 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5474 u112 112),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u63 Z2409 63),Z6869,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3528⟩⟩,⟨⟨⟨Z270,Z3775,Z270,Z270⟩,⟨Z1012,Z5197,Z1012,Z1012⟩,⟨Z1893,(R (R (R Z5684 u56 56) u100 100) u120 120),Z1893,Z1893⟩,⟨Z2655,Z7294,Z2655,Z2655⟩⟩,⟨⟨(R Z466 u12 12),(R (R Z4487 u100 100) u112 112),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u71 Z1163 71),(R Z5292 u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2045,(R (R Z5783 u56 56) u120 120),Z2045,Z2045⟩,⟨Z2863,Z7626,Z2863,Z2863⟩⟩,⟨⟨Z678,Z4971,Z678,Z678⟩,⟨(R u28 Z1403 28),(R Z5397 u112 112),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u75 Z2235 75),Z6743,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3327,Z7844,Z3327,Z3327⟩⟩,⟨⟨Z892,Z5077,Z892,Z892⟩,⟨Z1706,(R (R Z5496 u56 56) u120 120),Z1706,Z1706⟩,⟨Z2469,Z6890,Z2469,Z2469⟩,Z3582⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3806,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1053,(R Z5215 u112 112),Z1053,Z1053⟩,⟨(R Z1921 u69 69),(R (R (R (R Z5705 u56 56) u100 100) u120 120) u124 124),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2675,Z7472,Z2675,Z2675⟩⟩,⟨⟨(R u76 (R u75 Z526 75) 76),Z4905,(R u76 (R u75 Z526 75) 76),(R u76 (R u75 Z526 75) 76)⟩,⟨Z1209,Z5316,Z1209,Z1209⟩,⟨(R u121 Z2112 121),(R (R Z5808 u56 56) u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7707,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u75 (R u71 Z736 71) 75),Z5002,(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1484,Z5422,Z1484,Z1484⟩,⟨Z2304,Z6805,Z2304,Z2304⟩,Z3388⟩,⟨⟨Z938,Z5109,Z938,Z938⟩,⟨(R (R Z1762 u66 66) u100 100),(R Z5535 u112 112),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R u121 Z2544 121),Z6939,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3694,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z971,Z5149,Z971,Z971⟩,⟨(R Z1817 u67 67),(R (R Z5581 u56 56) u120 120),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2596,Z7030,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z343 7),Z3866,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1095,(R (R (R Z5255 u56 56) u100 100) u120 120),Z1095,Z1095⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5741 u124 124),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2729,Z7547,Z2729,Z2729⟩⟩,⟨⟨Z615,Z4929,Z615,Z615⟩,⟨(R u121 Z1280 121),(R Z5358 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2171,(R (R Z5841 u112 112) u124 124),Z2171,Z2171⟩,⟨(R u57 Z3032 57),Z7799,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u96 (R u76 Z796 76) 96),(R (R Z5026 u56 56) u120 120),(R u96 (R u76 Z796 76) 96),(R u96 (R u76 Z796 76) 96)⟩,⟨(R u63 Z1571 63),Z5460,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u62 Z2360 62),Z6852,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3495⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3739,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u28 Z987 28),(R Z5174 u112 112),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1834,(R Z5668 u100 100),Z1834,Z1834⟩,⟨Z2637,Z7104,Z2637,Z2637⟩⟩,⟨⟨(R u65 Z418 65),Z4053,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1132 7),Z5277,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),(R Z5766 u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2780 62),Z7576,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z650 u69 69),(R Z4950 u124 124),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u28 Z1346 28),(R Z5380 u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2220,Z6713,Z2220,Z2220⟩,⟨(R u63 Z3231 63),Z7828,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z859,(R Z5052 u124 124),Z859,Z859⟩,⟨(R u1 Z1666 1),(R Z5479 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2438,Z6876,Z2438,Z2438⟩,Z3546⟩⟩,⟨⟨⟨Z293,Z3782,Z293,Z293⟩,⟨Z1019,(R Z5201 u112 112),Z1019,Z1019⟩,⟨Z1898,(R (R Z5689 u100 100) u112 112),Z1898,Z1898⟩,⟨Z2659,Z7304,Z2659,Z2659⟩⟩,⟨⟨Z472,(R (R Z4637 u56 56) u120 120),Z472,Z472⟩,⟨(R u71 Z1171 71),(R (R Z5296 u112 112) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2055 u56 56),Z5790,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z2874 u120 120),Z7630,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4976 u56 56) u120 120),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u32 32),Z5403,(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R u28 (R Z1417 u12 12) 28) u32 32)⟩,⟨Z2244,Z6777,Z2244,Z2244⟩,⟨Z3352,Z7849,Z3352,Z3352⟩⟩,⟨⟨Z899,Z5082,Z899,Z899⟩,⟨Z1726,(R (R Z5503 u56 56) u120 120),Z1726,Z1726⟩,⟨(R Z2478 u64 64),Z6895,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3589⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3821,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1060,(R Z5220 u124 124),Z1060,Z1060⟩,⟨Z1925,Z5713,Z1925,Z1925⟩,⟨Z2682,Z7484,Z2682,Z2682⟩⟩,⟨⟨(R u75 (R Z545 u67 67) 75),Z4911,(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨Z1220,Z5321,Z1220,Z1220⟩,⟨(R u121 Z2121 121),(R (R (R Z5814 u56 56) u120 120) u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2961 121),Z7725,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z745 71),Z5006,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5428 u56 56) u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2316 u61 61),Z6811,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3443⟩,⟨⟨Z943,(R Z5127 u100 100),Z943,Z943⟩,⟨Z1770,(R (R Z5539 u56 56) u120 120),Z1770,Z1770⟩,⟨(R u121 Z2551 121),Z6954,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z950,(R Z5133 u100 100),Z950,Z950⟩,⟨Z1789,(R Z5549 u124 124),Z1789,Z1789⟩,⟨Z2570,Z6987,Z2570,Z2570⟩⟩,⟨⟨(R u71 Z332 71),Z3833,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1073 u69 69),(R Z5228 u112 112),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1937,(R Z5723 u124 124),Z1937,Z1937⟩,⟨(R Z2692 u56 56),Z7497,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u76 (R u75 Z579 75) 76),Z4916,(R u76 (R u75 Z579 75) 76),(R u76 (R u75 Z579 75) 76)⟩,⟨(R u57 Z1239 57),Z5332,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2131,Z5823,Z2131,Z2131⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7772,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z758,Z5013,Z758,Z758⟩,⟨(R u62 Z1507 62),(R (R Z5447 u100 100) u112 112),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2336,Z6817,Z2336,Z2336⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3712,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z976,Z5157,Z976,Z976⟩,⟨Z1823,(R Z5655 u100 100),Z1823,Z1823⟩,⟨(R (R Z2611 u118 118) u122 122),Z7036,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z364 71),Z3876,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1102,Z5264,Z1102,Z1102⟩,⟨(R u7 Z1984 7),(R Z5748 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2744 u61 61),Z7555,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z629,(R Z4935 u124 124),Z629,Z629⟩,⟨(R u28 Z1299 28),Z5365,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R (R (R Z5850 u56 56) u112 112) u120 120) u124 124),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 Z3060 121),Z7812,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z817 1),(R Z5034 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u96 Z1582 96),(R Z5466 u112 112),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u62 Z2368 62),Z6859,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3756,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z999,Z5183,Z999,Z999⟩,⟨Z1839,(R Z5674 u100 100),Z1839,Z1839⟩,⟨Z2645,Z7164,Z2645,Z2645⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R (R Z4243 u56 56) u120 120),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u7 Z1143 7),(R Z5283 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),(R (R Z5772 u112 112) u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2795 u56 56),Z7613,(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨Z655,Z4957,Z655,Z655⟩,⟨(R u75 Z1384 75),(R (R Z5387 u56 56) u120 120),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u75 Z2225 75),Z6725,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3318,Z7834,Z3318,Z3318⟩⟩,⟨⟨Z882,Z5063,Z882,Z882⟩,⟨(R u65 Z1694 65),(R Z5486 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6881,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3564⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3793,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1028,(R Z5206 u124 124),Z1028,Z1028⟩,⟨Z1905,(R (R (R Z5695 u56 56) u100 100) u120 120),Z1905,Z1905⟩,⟨Z2664,Z7397,Z2664,Z2664⟩⟩,⟨⟨(R u76 Z482 76),(R (R Z4683 u56 56) u120 120),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1182,(R (R Z5304 u56 56) u120 120),Z1182,Z1182⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z5798 u112 112),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z2936 57),Z7671,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4994 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1455,(R Z5410 u124 124),Z1455,Z1455⟩,⟨Z2253,Z6791,Z2253,Z2253⟩,Z3373⟩,⟨⟨(R Z911 u66 66),(R Z5095 u112 112),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1735,(R (R Z5525 u100 100) u112 112),Z1735,Z1735⟩,⟨(R u57 Z2518 57),Z6900,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3674,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z961,Z5138,Z961,Z961⟩,⟨Z1803,(R (R Z5563 u56 56) u120 120),Z1803,Z1803⟩,⟨Z2581,Z7014,Z2581,Z2581⟩⟩,⟨⟨(R u7 Z336 7),Z3854,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1077,(R Z5233 u124 124),Z1077,Z1077⟩,⟨Z1950,(R Z5730 u124 124),Z1950,Z1950⟩,⟨(R (R Z2715 u100 100) u120 120),Z7508,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩⟩,⟨⟨(R u76 Z587 76),Z4921,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u121 Z1268 121),(R Z5338 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2154,Z5828,Z2154,Z2154⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7787,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R (R Z781 u12 12) u32 32),Z5017,(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨(R u62 Z1519 62),(R (R (R Z5451 u56 56) u100 100) u120 120),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6832,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3718,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,(R Z5163 u124 124),Z980,Z980⟩,⟨Z1827,(R Z5659 u100 100),Z1827,Z1827⟩,⟨Z2620,Z7064,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z368 71),Z3880,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1114,Z5269,Z1114,Z1114⟩,⟨(R u7 Z1992 7),Z5755,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2764,Z7560,Z2764,Z2764⟩⟩,⟨⟨Z637,Z4941,Z637,Z637⟩,⟨Z1313,(R Z5371 u124 124),Z1313,Z1313⟩,⟨Z2200,(R (R (R Z5860 u56 56) u120 120) u124 124),Z2200,Z2200⟩,⟨(R u28 Z3091 28),Z7817,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5039 u56 56) u112 112) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1640 96),(R (R Z5470 u56 56) u120 120),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u63 Z2404 63),Z6865,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3521⟩⟩,⟨⟨⟨Z267,Z3760,Z267,Z267⟩,⟨Z1006,Z5193,Z1006,Z1006⟩,⟨Z1871,(R (R Z5678 u100 100) u124 124),Z1871,Z1871⟩,⟨Z2649,Z7169,Z2649,Z2649⟩⟩,⟨⟨Z450,(R (R Z4359 u56 56) u120 120),Z450,Z450⟩,⟨(R u7 Z1149 7),Z5288,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,Z5779,Z2030,Z2030⟩,⟨(R u63 Z2840 63),Z7623,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z664,(R (R Z4963 u56 56) u120 120),Z664,Z664⟩,⟨(R Z1389 u92 92),Z5393,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2232,Z6733,Z2232,Z2232⟩,⟨Z3323,Z7838,Z3323,Z3323⟩⟩,⟨⟨Z887,(R (R Z5070 u56 56) u120 120),Z887,Z887⟩,⟨(R u65 Z1701 65),(R (R Z5492 u112 112) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2459,Z6887,Z2459,Z2459⟩,Z3570⟩⟩,⟨⟨⟨(R u7 Z308 7),Z3801,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1047,Z5212,Z1047,Z1047⟩,⟨Z1914,(R (R Z5700 u100 100) u124 124),Z1914,Z1914⟩,⟨Z2669,Z7464,Z2669,Z2669⟩⟩,⟨⟨(R u76 (R u75 Z522 75) 76),(R (R (R Z4721 u56 56) u120 120) u124 124),(R u76 (R u75 Z522 75) 76),(R u76 (R u75 Z522 75) 76)⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R (R Z5310 u56 56) u120 120) u124 124),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u57 Z2093 57),(R (R Z5804 u56 56) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2945 57),Z7683,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4998 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1470 u61 61),(R Z5419 u100 100),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u76 Z2272 76),Z6802,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3384⟩,⟨⟨(R Z916 u66 66),(R Z5103 u100 100),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1755,(R (R Z5530 u100 100) u124 124),Z1755,Z1755⟩,⟨(R u121 Z2538 121),Z6928,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3689,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z968 u67 67),(R (R Z5145 u56 56) u120 120),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R (R Z1814 u67 67) u100 100),(R (R Z5574 u56 56) u120 120),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2586,Z7023,Z2586,Z2586⟩⟩,⟨⟨(R u7 Z340 7),Z3861,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1082,(R (R Z5251 u100 100) u112 112),Z1082,Z1082⟩,⟨Z1963,(R (R Z5736 u112 112) u124 124),Z1963,Z1963⟩,⟨Z2719,Z7536,Z2719,Z2719⟩⟩,⟨⟨Z602,Z4926,Z602,Z602⟩,⟨(R u121 Z1276 121),(R Z5355 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2161,(R Z5833 u124 124),Z2161,Z2161⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7792,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u96 Z787 96),(R Z5022 u112 112),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u63 Z1566 63),Z5456,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u62 Z2354 62),Z6838,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3473⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3735,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u28 Z984 28),Z5168,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1831,(R Z5664 u100 100),Z1831,Z1831⟩,⟨Z2633,Z7078,Z2633,Z2633⟩⟩,⟨⟨Z387,Z3884,Z387,Z387⟩,⟨(R (R Z1127 u94 94) u118 118),Z5273,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1997 7),(R Z5761 u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7564,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z646 u69 69),(R Z4945 u112 112),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5376,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2216,Z6029,Z2216,Z2216⟩,⟨(R u62 Z3192 62),Z7825,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u65 Z853 65),(R Z5045 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z5475,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R u63 Z2411 63),Z6872,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3531⟩⟩,⟨⟨⟨Z287,Z3776,Z287,Z287⟩,⟨Z1015,Z5198,Z1015,Z1015⟩,⟨Z1894,(R (R Z5685 u100 100) u124 124),Z1894,Z1894⟩,⟨Z2656,Z7299,Z2656,Z2656⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z4501 u56 56) u100 100) u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u71 Z1165 71),(R Z5293 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2048,(R Z5784 u124 124),Z2048,Z2048⟩,⟨Z2864,Z7627,Z2864,Z2864⟩⟩,⟨⟨Z680,(R Z4972 u112 112),Z680,Z680⟩,⟨(R u28 Z1409 28),(R Z5398 u112 112),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2236,Z6764,Z2236,Z2236⟩,⟨Z3328,Z7845,Z3328,Z3328⟩⟩,⟨⟨Z894,Z5078,Z894,Z894⟩,⟨Z1712,(R Z5497 u124 124),Z1712,Z1712⟩,⟨Z2472,Z6892,Z2472,Z2472⟩,Z3583⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3808,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1054,Z5216,Z1054,Z1054⟩,⟨(R Z1922 u69 69),Z5709,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2676,Z7479,Z2676,Z2676⟩⟩,⟨⟨(R u76 (R u75 Z529 75) 76),Z4907,(R u76 (R u75 Z529 75) 76),(R u76 (R u75 Z529 75) 76)⟩,⟨(R u96 Z1210 96),Z5317,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2115 121),(R Z5809 u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2955 121),Z7713,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z739 71),Z5003,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1485,(R Z5424 u112 112),Z1485,Z1485⟩,⟨Z2308,Z6806,Z2308,Z2308⟩,Z3390⟩,⟨⟨Z940,Z5111,Z940,Z940⟩,⟨(R (R Z1764 u66 66) u100 100),Z5536,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨(R u121 Z2547 121),Z6941,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3696,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z972 28),(R Z5150 u112 112),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1819,(R Z5582 u124 124),Z1819,Z1819⟩,⟨Z2602,Z7031,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z344 7),Z3868,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1098,(R (R Z5256 u100 100) u124 124),Z1098,Z1098⟩,⟨(R (R Z1975 u110 110) u118 118),Z5743,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2731,Z7548,Z2731,Z2731⟩⟩,⟨⟨Z620,(R Z4930 u112 112),Z620,Z620⟩,⟨Z1282,(R (R (R Z5360 u56 56) u100 100) u120 120),Z1282,Z1282⟩,⟨Z2177,(R (R (R Z5844 u56 56) u112 112) u120 120),Z2177,Z2177⟩,⟨(R u57 Z3033 57),Z7801,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u96 Z798 96),(R Z5027 u124 124),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u63 Z1572 63),(R (R Z5461 u56 56) u120 120),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u62 Z2362 62),Z6854,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3498⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3741,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u28 Z988 28),(R (R (R Z5175 u56 56) u112 112) u120 120),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1835,(R (R (R Z5669 u56 56) u100 100) u120 120),Z1835,Z1835⟩,⟨Z2640,Z7106,Z2640,Z2640⟩⟩,⟨⟨(R u65 Z421 65),Z4055,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1135 7),(R Z5278 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),(R Z5768 u112 112),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2781 62),Z7584,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z651 u69 69),Z4952,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1367 u11 11),Z5382,(R Z1367 u11 11),(R Z1367 u11 11)⟩,⟨Z2221,Z6715,Z2221,Z2221⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7829,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z864,(R (R (R Z5054 u56 56) u120 120) u124 124),Z864,Z864⟩,⟨(R u1 Z1672 1),(R Z5481 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2440,Z6877,Z2440,Z2440⟩,Z3547⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3783,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1020 u92 92),Z5202,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1899,(R (R (R (R Z5690 u56 56) u100 100) u112 112) u120 120),Z1899,Z1899⟩,⟨Z2660,Z7316,Z2660,Z2660⟩⟩,⟨⟨Z473,(R (R Z4639 u56 56) u120 120),Z473,Z473⟩,⟨(R u71 Z1172 71),Z5299,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R Z5793 u56 56) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R (R Z2875 u120 120) u127 127),Z7632,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4977 u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u28 (R Z1418 u12 12) 28),Z5404,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨Z2245,Z6785,Z2245,Z2245⟩,⟨Z3353,Z7850,Z3353,Z3353⟩⟩,⟨⟨Z901,(R (R Z5085 u56 56) u120 120),Z901,Z901⟩,⟨Z1727,(R Z5504 u124 124),Z1727,Z1727⟩,⟨(R Z2480 u64 64),Z6896,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3591⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3823,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1064,(R Z5223 u100 100),Z1064,Z1064⟩,⟨Z1926,(R (R Z5714 u56 56) u120 120),Z1926,Z1926⟩,⟨Z2686,Z7485,Z2686,Z2686⟩⟩,⟨⟨(R u76 (R u75 Z573 75) 76),Z4912,(R u76 (R u75 Z573 75) 76),(R u76 (R u75 Z573 75) 76)⟩,⟨(R u96 Z1222 96),(R (R Z5324 u56 56) u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2123 121),(R Z5818 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2962 121),Z7728,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z746 71),Z5008,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5443 u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2318 u61 61),Z6812,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3445⟩,⟨⟨Z944,(R Z5128 u100 100),Z944,Z944⟩,⟨Z1771,(R Z5540 u124 124),Z1771,Z1771⟩,⟨Z2560,Z6955,Z2560,Z2560⟩,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3670,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z952,(R Z5134 u100 100),Z952,Z952⟩,⟨Z1790,(R (R Z5556 u56 56) u120 120),Z1790,Z1790⟩,⟨Z2572,Z6988,Z2572,Z2572⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z3835,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R Z1074 u69 69),Z5229,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1945,(R Z5725 u112 112),Z1945,Z1945⟩,⟨Z2696,Z7498,Z2696,Z2696⟩⟩,⟨⟨(R u76 (R u75 Z581 75) 76),Z4917,(R u76 (R u75 Z581 75) 76),(R u76 (R u75 Z581 75) 76)⟩,⟨(R u57 Z1242 57),(R Z5333 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,Z5824,Z2136,Z2136⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7777,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z762,(R Z5014 u112 112),Z762,Z762⟩,⟨(R u62 Z1509 62),(R Z5448 u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2339,Z6824,Z2339,Z2339⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z977,(R Z5158 u112 112),Z977,Z977⟩,⟨Z1824,(R (R Z5656 u100 100) u112 112),Z1824,Z1824⟩,⟨(R (R Z2612 u118 118) u122 122),Z7055,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z365 71),Z3877,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1103,(R (R Z5265 u56 56) u120 120),Z1103,Z1103⟩,⟨(R u7 Z1986 7),(R (R (R Z5750 u56 56) u120 120) u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2757,Z7557,Z2757,Z2757⟩⟩,⟨⟨Z631,Z4937,Z631,Z631⟩,⟨(R u28 Z1300 28),(R Z5366 u112 112),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z5854 u56 56) u120 120),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R (R Z3069 u124 124) u127 127),Z7813,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨(R u1 Z823 1),(R Z5036 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u96 Z1584 96),Z5467,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2370,Z6860,Z2370,Z2370⟩,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3757,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1000,(R (R Z5184 u56 56) u120 120),Z1000,Z1000⟩,⟨Z1842,(R Z5675 u100 100),Z1842,Z1842⟩,⟨Z2646,Z7165,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4301 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1145 7),(R Z5285 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),Z5775,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2825,Z7614,Z2825,Z2825⟩⟩,⟨⟨Z657,Z4958,Z657,Z657⟩,⟨Z1385,(R Z5388 u124 124),Z1385,Z1385⟩,⟨Z2226,Z6726,Z2226,Z2226⟩,⟨Z3319,Z7835,Z3319,Z3319⟩⟩,⟨⟨Z884,Z5064,Z884,Z884⟩,⟨(R u65 Z1695 65),(R Z5488 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6883,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3566⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3795,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1032,Z5208,Z1032,Z1032⟩,⟨Z1908,(R (R Z5696 u100 100) u124 124),Z1908,Z1908⟩,⟨Z2665,Z7407,Z2665,Z2665⟩⟩,⟨⟨Z485,(R Z4685 u124 124),Z485,Z485⟩,⟨(R Z1203 u32 32),(R Z5305 u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2083,(R (R (R Z5799 u56 56) u112 112) u120 120),Z2083,Z2083⟩,⟨(R u57 Z2939 57),Z7679,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4995 u100 100) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1461,(R (R Z5412 u56 56) u120 120),Z1461,Z1461⟩,⟨Z2254,Z6793,Z2254,Z2254⟩,Z3375⟩,⟨⟨(R Z913 u66 66),Z5098,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1743,(R Z5526 u100 100),Z1743,Z1743⟩,⟨(R u57 Z2524 57),Z6919,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3675,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z964 u67 67),(R Z5141 u112 112),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1805,(R Z5566 u112 112),Z1805,Z1805⟩,⟨Z2582,Z7016,Z2582,Z2582⟩⟩,⟨⟨(R u7 Z337 7),Z3858,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1078,(R Z5247 u100 100),Z1078,Z1078⟩,⟨Z1951,(R Z5732 u112 112),Z1951,Z1951⟩,⟨(R (R Z2716 u100 100) u124 124),Z7518,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩⟩,⟨⟨(R u76 Z590 76),Z4922,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u121 Z1270 121),(R Z5352 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2157,(R (R Z5829 u56 56) u120 120),Z2157,Z2157⟩,⟨(R u57 Z3020 57),Z7788,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z5018 u56 56) u120 120),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u62 Z1520 62),(R (R Z5452 u100 100) u124 124),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6834,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3470⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3719,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z981 28),(R Z5165 u112 112),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1828,(R (R (R Z5660 u56 56) u100 100) u120 120),Z1828,Z1828⟩,⟨Z2623,Z7069,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z369 71),Z3881,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1123 u94 94),(R Z5270 u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1993 7),Z5757,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7561,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z638,Z4942,Z638,Z638⟩,⟨Z1322,Z5373,Z1322,Z1322⟩,⟨Z2210,(R (R Z5863 u56 56) u120 120),Z2210,Z2210⟩,⟨(R Z3092 u64 64),Z7821,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5040 u112 112) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5471 u124 124),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u63 Z2407 63),Z6866,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3522⟩⟩,⟨⟨⟨Z268,Z3762,Z268,Z268⟩,⟨Z1008,Z5194,Z1008,Z1008⟩,⟨Z1879,(R (R Z5680 u100 100) u112 112),Z1879,Z1879⟩,⟨Z2651,Z7170,Z2651,Z2651⟩⟩,⟨⟨Z459,(R Z4469 u100 100),Z459,Z459⟩,⟨(R u71 Z1158 71),(R (R Z5289 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2035,(R (R Z5780 u56 56) u120 120),Z2035,Z2035⟩,⟨(R u63 Z2843 63),Z7624,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z675,(R Z4964 u124 124),Z675,Z675⟩,⟨(R u28 Z1396 28),(R (R Z5394 u56 56) u120 120),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u75 Z2233 75),Z6740,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3325,Z7842,Z3325,Z3325⟩⟩,⟨⟨Z888,(R Z5071 u124 124),Z888,Z888⟩,⟨(R u65 Z1703 65),Z5494,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2461,Z6888,Z2461,Z2461⟩,Z3572⟩⟩,⟨⟨⟨(R u7 Z309 7),Z3803,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1049,Z5213,Z1049,Z1049⟩,⟨(R Z1919 u69 69),(R (R (R Z5702 u56 56) u100 100) u120 120),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2670,Z7469,Z2670,Z2670⟩⟩,⟨⟨(R u76 (R u75 Z523 75) 76),(R (R (R Z4723 u56 56) u120 120) u124 124),(R u76 (R u75 Z523 75) 76),(R u76 (R u75 Z523 75) 76)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5313,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u57 Z2095 57),(R Z5805 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2946 57),Z7684,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4999 u56 56) u100 100) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1471 u61 61),Z5420,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z6803,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3385⟩,⟨⟨Z917,Z5104,Z917,Z917⟩,⟨(R (R Z1760 u66 66) u100 100),Z5532,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨(R u121 Z2541 121),Z6933,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3690,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z969 u67 67),(R Z5146 u124 124),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5575 u124 124),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2589,Z7028,Z2589,Z2589⟩⟩,⟨⟨(R u7 Z341 7),Z3862,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1088,(R Z5252 u100 100),Z1088,Z1088⟩,⟨(R (R Z1971 u110 110) u118 118),Z5739,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2723,Z7542,Z2723,Z2723⟩⟩,⟨⟨Z605,Z4927,Z605,Z605⟩,⟨(R u121 Z1277 121),(R (R Z5356 u100 100) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2162,(R (R (R Z5835 u56 56) u120 120) u124 124),Z2162,Z2162⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7796,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u96 (R u76 Z790 76) 96),Z5023,(R u96 (R u76 Z790 76) 96),(R u96 (R u76 Z790 76) 96)⟩,⟨(R u63 Z1568 63),(R Z5457 u112 112),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u62 Z2356 62),Z6849,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3475⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3737,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u28 Z985 28),(R Z5172 u112 112),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1832,(R (R Z5665 u100 100) u112 112),Z1832,Z1832⟩,⟨Z2634,Z7091,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z392 1),Z3885,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5274 u56 56) u120 120),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2007 71),Z5764,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2771 u125 125),Z7566,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z647 u69 69),Z4947,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5377,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2217,Z6081,Z2217,Z2217⟩,⟨(R u62 Z3193 62),Z7826,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5048 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1659,Z5476,Z1659,Z1659⟩,⟨(R u63 Z2413 63),Z6874,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3534⟩⟩,⟨⟨⟨Z288,Z3778,Z288,Z288⟩,⟨(R Z1017 u92 92),Z5199,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1895,(R (R Z5687 u100 100) u112 112),Z1895,Z1895⟩,⟨Z2657,Z7300,Z2657,Z2657⟩⟩,⟨⟨(R u76 Z469 76),(R (R (R Z4503 u56 56) u100 100) u120 120),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u71 Z1167 71),(R Z5294 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2052,(R (R (R Z5786 u56 56) u120 120) u124 124),Z2052,Z2052⟩,⟨(R (R Z2872 u120 120) u127 127),Z7628,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z683,Z4973,Z683,Z683⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R (R Z5400 u56 56) u112 112) u120 120),(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨Z2242,Z6772,Z2242,Z2242⟩,⟨Z3337,Z7846,Z3337,Z3337⟩⟩,⟨⟨Z895,Z5079,Z895,Z895⟩,⟨Z1723,(R (R Z5500 u56 56) u120 120),Z1723,Z1723⟩,⟨(R Z2475 u64 64),Z6893,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3585⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3811,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1056,Z5218,Z1056,Z1056⟩,⟨(R Z1923 u69 69),(R Z5710 u112 112),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2680,Z7481,Z2680,Z2680⟩⟩,⟨⟨(R u75 Z531 75),(R Z4909 u100 100),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R u96 Z1213 96),Z5318,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2117 121),(R (R Z5811 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2956 121),Z7716,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z740 71),Z5004,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1487,Z5425,Z1487,Z1487⟩,⟨Z2310,Z6807,Z2310,Z2310⟩,Z3413⟩,⟨⟨Z941,(R (R Z5112 u56 56) u120 120),Z941,Z941⟩,⟨Z1765,Z5537,Z1765,Z1765⟩,⟨(R u121 Z2548 121),Z6942,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3707,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z973,Z5151,Z973,Z973⟩,⟨Z1820,(R (R (R Z5584 u56 56) u120 120) u124 124),Z1820,Z1820⟩,⟨(R (R Z2607 u118 118) u122 122),Z7032,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z361 71),Z3873,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1099,Z5258,Z1099,Z1099⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5744 u56 56) u120 120),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2735,Z7550,Z2735,Z2735⟩⟩,⟨⟨Z621,Z4931,Z621,Z621⟩,⟨Z1288,(R (R Z5361 u100 100) u124 124),Z1288,Z1288⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z5845 u112 112) u124 124),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u57 Z3034 57),Z7803,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u96 (R u76 Z801 76) 96),(R Z5029 u112 112),(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,⟨(R Z1574 u32 32),(R Z5462 u124 124),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u62 Z2364 62),Z6856,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3500⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3742,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z989,(R (R Z5176 u112 112) u124 124),Z989,Z989⟩,⟨Z1836,(R (R Z5670 u100 100) u124 124),Z1836,Z1836⟩,⟨Z2642,Z7148,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4177 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1137 7),Z5279,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),(R Z5769 u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2789 62),Z7586,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z652,(R Z4954 u100 100),Z652,Z652⟩,⟨Z1378,(R Z5383 u112 112),Z1378,Z1378⟩,⟨(R u75 Z2222 75),Z6716,(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7830,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z875,Z5057,Z875,Z875⟩,⟨(R u1 Z1675 1),Z5482,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2448 u112 112) u127 127),Z6878,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3550⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3784,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1021 u92 92),Z5203,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1900,(R (R (R Z5691 u100 100) u112 112) u124 124),Z1900,Z1900⟩,⟨Z2661,Z7392,Z2661,Z2661⟩⟩,⟨⟨Z476,(R (R Z4665 u112 112) u124 124),Z476,Z476⟩,⟨(R u71 Z1174 71),(R (R Z5300 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z5794 u124 124),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7639,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4991 u100 100),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R Z5405 u56 56) u120 120),(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,⟨Z2247,Z6786,Z2247,Z2247⟩,⟨Z3355,Z7851,Z3355,Z3355⟩⟩,⟨⟨Z903,(R Z5086 u124 124),Z903,Z903⟩,⟨Z1728,(R (R (R Z5506 u56 56) u120 120) u124 124),Z1728,Z1728⟩,⟨Z2507,Z6897,Z2507,Z2507⟩,Z3593⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3824,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1067,Z5224,Z1067,Z1067⟩,⟨Z1928,(R Z5715 u124 124),Z1928,Z1928⟩,⟨(R Z2689 u56 56),Z7486,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u76 (R u75 Z574 75) 76),Z4913,(R u76 (R u75 Z574 75) 76),(R u76 (R u75 Z574 75) 76)⟩,⟨(R u96 Z1225 96),(R Z5325 u124 124),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u121 Z2125 121),(R Z5819 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2963 121),Z7729,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R (R Z5009 u56 56) u120 120),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5444 u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2319 u61 61),Z6813,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3446⟩,⟨⟨Z945,(R Z5129 u100 100),Z945,Z945⟩,⟨Z1773,Z5543,Z1773,Z1773⟩,⟨Z2561,Z6956,Z2561,Z2561⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3671,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z956,(R (R (R Z5135 u56 56) u100 100) u120 120),Z956,Z956⟩,⟨Z1791,(R Z5557 u124 124),Z1791,Z1791⟩,⟨Z2576,Z7011,Z2576,Z2576⟩⟩,⟨⟨Z334,Z3837,Z334,Z334⟩,⟨(R Z1075 u69 69),Z5231,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1948,Z5728,Z1948,Z1948⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),Z7499,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4918 u56 56) u120 120),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u57 Z1248 57),Z5335,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2145,(R (R Z5825 u56 56) u120 120),Z2145,Z2145⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7778,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z773,Z5015,Z773,Z773⟩,⟨(R u62 Z1510 62),(R Z5449 u100 100),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6827,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3715,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u28 Z978 28),Z5159,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1825,(R Z5657 u100 100),Z1825,Z1825⟩,⟨Z2613,Z7060,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z366 71),Z3878,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1105,(R Z5266 u124 124),Z1105,Z1105⟩,⟨(R u7 Z1987 7),Z5753,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2758,Z7558,Z2758,Z2758⟩⟩,⟨⟨Z632,Z4938,Z632,Z632⟩,⟨(R u28 Z1302 28),Z5369,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2189,(R (R Z5857 u56 56) u120 120),Z2189,Z2189⟩,⟨(R u28 Z3080 28),Z7814,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5037 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1585 96),Z5468,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2401,Z6861,Z2401,Z2401⟩,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3758,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1002,(R (R Z5187 u56 56) u120 120),Z1002,Z1002⟩,⟨Z1843,(R Z5676 u100 100),Z1843,Z1843⟩,⟨Z2647,Z7167,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4303 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1146 7),Z5286,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),(R (R Z5776 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 Z2836 63),Z7616,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z659,(R Z4959 u112 112),Z659,Z659⟩,⟨(R u75 Z1386 75),(R Z5390 u112 112),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R u75 Z2228 75),Z6729,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3321,Z7836,Z3321,Z3321⟩⟩,⟨⟨Z885,(R Z5066 u112 112),Z885,Z885⟩,⟨(R u65 Z1698 65),(R Z5490 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2453 u127 127),Z6885,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3568⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3799,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1044,(R Z5210 u100 100),Z1044,Z1044⟩,⟨Z1909,(R Z5698 u100 100),Z1909,Z1909⟩,⟨Z2666,Z7408,Z2666,Z2666⟩⟩,⟨⟨(R Z491 u66 66),(R Z4687 u124 124),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R (R Z1204 u32 32) u56 56),(R (R Z5307 u56 56) u120 120),(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨(R u57 Z2086 57),(R (R Z5800 u112 112) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2940 57),Z7680,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4996 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1464,(R Z5413 u124 124),Z1464,Z1464⟩,⟨Z2256,Z6799,Z2256,Z2256⟩,Z3376⟩,⟨⟨(R Z914 u66 66),(R (R Z5099 u56 56) u120 120),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1744,(R Z5528 u100 100),Z1744,Z1744⟩,⟨(R u57 Z2525 57),Z6924,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z966 u67 67),Z5142,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1808,(R (R (R Z5569 u56 56) u112 112) u120 120),Z1808,Z1808⟩,⟨Z2584,Z7017,Z2584,Z2584⟩⟩,⟨⟨(R u7 Z338 7),Z3859,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1079,(R Z5248 u100 100),Z1079,Z1079⟩,⟨Z1954,(R Z5734 u112 112),Z1954,Z1954⟩,⟨(R (R (R Z2717 u100 100) u120 120) u124 124),Z7520,(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R (R Z2717 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4923,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u121 Z1271 121),(R Z5353 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2159,(R Z5830 u124 124),Z2159,Z2159⟩,⟨(R u57 Z3021 57),Z7789,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R Z5019 u124 124),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1553,Z5454,Z1553,Z1553⟩,⟨(R Z2347 u125 125),Z6835,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3471⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3722,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,Z5166,Z982,Z982⟩,⟨Z1829,(R (R Z5661 u100 100) u124 124),Z1829,Z1829⟩,⟨Z2629,Z7074,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z370 71),Z3882,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5271,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1995 7),(R (R Z5758 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7562,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z641,Z4943,Z641,Z641⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5374,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R Z2212 u11 11),(R (R (R Z5866 u56 56) u120 120) u124 124),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R u62 Z3188 62),Z7823,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u65 Z849 65),Z5043,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5473,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2408,Z6867,Z2408,Z2408⟩,Z3524⟩⟩,⟨⟨⟨Z269,Z3763,Z269,Z269⟩,⟨Z1009,(R Z5196 u100 100),Z1009,Z1009⟩,⟨Z1885,(R Z5681 u100 100),Z1885,Z1885⟩,⟨Z2652,Z7172,Z2652,Z2652⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4485 u100 100) u112 112),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u71 Z1161 71),(R Z5290 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2041,(R Z5781 u124 124),Z2041,Z2041⟩,⟨(R Z2848 u56 56),Z7625,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z677,Z4969,Z677,Z677⟩,⟨(R u28 Z1398 28),(R Z5395 u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u75 Z2234 75),Z6741,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3326,Z7843,Z3326,Z3326⟩⟩,⟨⟨Z891,Z5074,Z891,Z891⟩,⟨(R u65 Z1704 65),Z5495,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2463,Z6889,Z2463,Z2463⟩,Z3581⟩⟩,⟨⟨⟨(R u7 Z312 7),Z3805,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1051,Z5214,Z1051,Z1051⟩,⟨(R Z1920 u69 69),(R (R Z5703 u100 100) u124 124),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2674,Z7470,Z2674,Z2674⟩⟩,⟨⟨(R u76 (R u75 Z525 75) 76),Z4904,(R u76 (R u75 Z525 75) 76),(R u76 (R u75 Z525 75) 76)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5315 u100 100),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u57 Z2099 57),Z5807,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2947 57),Z7687,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z728 u11 11),(R (R Z5000 u100 100) u124 124),(R Z728 u11 11),(R Z728 u11 11)⟩,⟨(R Z1472 u61 61),Z5421,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2295,Z6804,Z2295,Z2295⟩,Z3386⟩,⟨⟨Z926,(R Z5108 u112 112),Z926,Z926⟩,⟨(R (R Z1761 u66 66) u100 100),Z5534,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨(R u121 Z2542 121),Z6938,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3691,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z970,Z5148,Z970,Z970⟩,⟨(R (R Z1816 u67 67) u100 100),(R (R Z5578 u56 56) u120 120),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨Z2590,Z7029,Z2590,Z2590⟩⟩,⟨⟨(R u7 Z342 7),Z3863,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1090,(R Z5254 u100 100),Z1090,Z1090⟩,⟨(R Z1973 u118 118),(R (R Z5740 u56 56) u120 120),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2725,Z7543,Z2725,Z2725⟩⟩,⟨⟨Z609,Z4928,Z609,Z609⟩,⟨(R u121 Z1279 121),(R Z5357 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2164,(R (R (R Z5840 u56 56) u112 112) u120 120),Z2164,Z2164⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7798,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u76 Z795 76),Z5025,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u63 Z1569 63),Z5459,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u62 Z2358 62),Z6851,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3489⟩⟩,⟨⟨⟨Z164,Z3738,Z164,Z164⟩,⟨Z986,(R Z5173 u112 112),Z986,Z986⟩,⟨Z1833,(R Z5666 u100 100),Z1833,Z1833⟩,⟨Z2635,Z7093,Z2635,Z2635⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z3886,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1129,(R Z5275 u124 124),Z1129,Z1129⟩,⟨(R u71 Z2010 71),(R (R Z5765 u56 56) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2777 62),Z7574,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z649 u69 69),(R (R Z4949 u56 56) u120 120),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1341,(R (R Z5379 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u75 Z2219 75),Z6685,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7827,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5051 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1663 1),(R (R Z5478 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2423,Z6875,Z2423,Z2423⟩,Z3545⟩⟩,⟨⟨⟨Z289,Z3780,Z289,Z289⟩,⟨(R Z1018 u92 92),Z5200,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1897,(R (R Z5688 u100 100) u112 112),Z1897,Z1897⟩,⟨Z2658,Z7303,Z2658,Z2658⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4541 u56 56) u120 120),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u71 Z1169 71),(R (R (R Z5295 u56 56) u112 112) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2053 u56 56),(R Z5789 u112 112),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z2873 u120 120) u127 127),Z7629,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z689,Z4975,Z689,Z689⟩,⟨(R (R u28 Z1416 28) u32 32),(R (R Z5401 u112 112) u124 124),(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,⟨Z2243,Z6774,Z2243,Z2243⟩,⟨Z3351,Z7848,Z3351,Z3351⟩⟩,⟨⟨Z897,(R Z5081 u112 112),Z897,Z897⟩,⟨Z1724,(R Z5501 u124 124),Z1724,Z1724⟩,⟨(R Z2477 u64 64),Z6894,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3586⟩⟩,⟨⟨⟨(R u7 Z317 7),Z3818,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1058,(R (R Z5219 u56 56) u120 120),Z1058,Z1058⟩,⟨Z1924,Z5711,Z1924,Z1924⟩,⟨Z2681,Z7483,Z2681,Z2681⟩⟩,⟨⟨(R u75 Z535 75),Z4910,(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R u96 Z1219 96),(R Z5320 u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 Z2119 121),(R Z5812 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2957 121),Z7724,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z5005 u112 112),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1490,Z5427,Z1490,Z1490⟩,⟨Z2313,Z6810,Z2313,Z2313⟩,Z3441⟩,⟨⟨Z942,(R Z5113 u124 124),Z942,Z942⟩,⟨Z1768,Z5538,Z1768,Z1768⟩,⟨(R u121 Z2550 121),Z6951,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3708,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z974,(R (R Z5154 u56 56) u120 120),Z974,Z974⟩,⟨Z1821,(R Z5653 u100 100),Z1821,Z1821⟩,⟨(R (R Z2608 u118 118) u122 122),Z7033,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z362 71),Z3874,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1100,(R Z5261 u112 112),Z1100,Z1100⟩,⟨Z1977,(R Z5745 u124 124),Z1977,Z1977⟩,⟨(R Z2740 u61 61),Z7552,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z625,Z4933,Z625,Z625⟩,⟨(R u28 Z1289 28),Z5363,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R (R Z5847 u56 56) u112 112) u120 120),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u121 Z3058 121),Z7808,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z811,Z5032,Z811,Z811⟩,⟨(R u96 Z1580 96),Z5464,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u62 Z2365 62),Z6857,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3501⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z3753,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R u28 Z990 28),(R (R Z5180 u56 56) u120 120),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1837,(R Z5672 u100 100),Z1837,Z1837⟩,⟨Z2643,Z7158,Z2643,Z2643⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R Z4179 u56 56) u120 120),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u7 Z1139 7),Z5281,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),(R Z5770 u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2790 62),Z7605,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z653,Z4955,Z653,Z653⟩,⟨(R u75 Z1379 75),Z5384,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2223,Z6723,Z2223,Z2223⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7831,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z877,Z5059,Z877,Z877⟩,⟨(R u65 Z1689 65),Z5484,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2449 u112 112),Z6879,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3551⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3786,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R Z1022 u92 92),Z5204,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1902,(R Z5693 u100 100),Z1902,Z1902⟩,⟨Z2662,Z7393,Z2662,Z2662⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z4667 u112 112) u124 124),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u71 Z1175 71),(R Z5301 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5796 u112 112),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R Z2877 u127 127),Z7662,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4992 u100 100),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R u28 (R Z1420 u12 12) 28) u32 32),(R Z5406 u124 124),(R (R u28 (R Z1420 u12 12) 28) u32 32),(R (R u28 (R Z1420 u12 12) 28) u32 32)⟩,⟨Z2248,Z6788,Z2248,Z2248⟩,⟨Z3357,Z7852,Z3357,Z3357⟩⟩,⟨⟨Z905,Z5091,Z905,Z905⟩,⟨Z1729,(R Z5522 u100 100),Z1729,Z1729⟩,⟨(R u57 Z2509 57),Z6898,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3594⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3825,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1070 u69 69),Z5225,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1931,Z5717,Z1931,Z1931⟩,⟨Z2690,Z7488,Z2690,Z2690⟩⟩,⟨⟨(R u76 (R u75 Z576 75) 76),(R Z4914 u112 112),(R u76 (R u75 Z576 75) 76),(R u76 (R u75 Z576 75) 76)⟩,⟨(R Z1231 u120 120),(R Z5328 u100 100),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u121 Z2126 121),(R (R (R Z5820 u56 56) u112 112) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7730,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R Z5010 u124 124),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5445 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2320 u61 61),Z6814,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3447⟩,⟨⟨Z947,(R (R Z5131 u100 100) u112 112),Z947,Z947⟩,⟨Z1787,(R Z5544 u112 112),Z1787,Z1787⟩,⟨Z2563,Z6957,Z2563,Z2563⟩,Z3661⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44253 ok44253)
