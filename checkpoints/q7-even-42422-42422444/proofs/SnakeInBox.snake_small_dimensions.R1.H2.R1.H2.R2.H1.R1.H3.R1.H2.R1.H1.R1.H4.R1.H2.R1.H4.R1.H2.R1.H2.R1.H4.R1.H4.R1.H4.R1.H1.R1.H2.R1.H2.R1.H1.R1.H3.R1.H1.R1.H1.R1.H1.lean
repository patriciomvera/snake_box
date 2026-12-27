import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s34774 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211601) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 125356540198966) (lf 11476983971) (lf 11476983971)) (node (lf 11953940561512599404548) (lf 8191327223218675843084) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 15772442819)) (node (node (lf 647185) (lf 3391869) (lf 647185) (lf 647185)) (node (lf 127555161366694) (lf 119860995244116) (lf 127555161366694) (lf 127555161366694)) (node (lf 114362968260748) (lf 111058056986646) (lf 114362968260748) (lf 114362968260748)) (lf 15772434634)) (node (node (lf 117108257235077) (lf 6641602571436743295004) (lf 117108257235077) (lf 117108257235077)) (node (lf 62125695639569) (lf 909820591069544490) (lf 62125695639569) (lf 62125695639569)) (node (lf 12544308436063486509076) (lf 1044923081863004192) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 16577650871)) (node (node (lf 981886983818403986) (lf 131952670539816) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11585104751532957909034) (lf 7453376393276635529224) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825498701911) (lf 7674755358550294872112) (lf 69825498701911) (lf 69825498701911)) (lf 3391773))) (node (node (node (lf 1409359877) (lf 3162463) (lf 1409359877) (lf 1409359877)) (node (lf 88255274414891845003001860) (lf 123157785346106) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630687948871) (lf 972858889278357524) (lf 56630687948871) (lf 56630687948871)) (lf 61029942616163)) (node (node (lf 5435957261) (lf 85772107743256) (lf 5435957261) (lf 5435957261)) (node (lf 129204227498147) (lf 126458199326806) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966989007) (lf 7453250302382673575962) (lf 14966989007) (lf 14966989007)) (lf 62129856913489)) (node (node (lf 10256777044239291973655) (lf 7822257242551085383708) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 3691421747) (lf 114357061926992) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 972881979022753828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 140204243140798)) (node (node (lf 10805813389) (lf 119858310889516) (lf 10805813389) (lf 10805813389)) (node (lf 1417373) (lf 6493920523659648335884) (lf 1417373) (lf 1417373)) (node (lf 140202833862871) (lf 7969903271426765963326) (lf 140202833862871) (lf 140202833862871)) (lf 3309863))) (node (node (node (lf 1122313) (lf 3408231) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 1736788) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175328513094859710530) (lf 8560289130689348747284) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 1108013067185963174)) (node (node (lf 14027202705) (lf 9371765728147973521432) (lf 14027202705) (lf 14027202705)) (node (lf 1351106279510458380) (lf 126459138850916) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 132506252353741) (lf 8560226083593100328986) (lf 132506252353741) (lf 132506252353741)) (lf 958547)) (node (node (lf 2214797321) (lf 128653330300956) (lf 2214797321) (lf 2214797321)) (node (lf 3557187605) (lf 792708304429301768) (lf 3557187605) (lf 3557187605)) (node (lf 48934106603545) (lf 7453277330577507614758) (lf 48934106603545) (lf 48934106603545)) (lf 3211529)) (node (node (lf 14966595743) (lf 125356405981236) (lf 14966595743) (lf 14966595743)) (node (lf 140200551833775) (lf 7453178237092054122508) (lf 140200551833775) (lf 140200551833775)) (node (lf 9371950412022486253726) (lf 972888577569128522) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3277113))) (node (node (node (lf 9887652997286160605188) (lf 3375473) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 57727112241161) (lf 1884262) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053962173263995074) (lf 909820588183601174) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 132506789404841)) (node (node (lf 46732801155093) (lf 8265123213309972791320) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449600047) (lf 972854493581082636) (lf 7449600047) (lf 7449600047)) (node (lf 14430150867) (lf 7969786161343779700768) (lf 14430150867) (lf 14430150867)) (lf 135255098540210)) (node (node (lf 50031738724379) (lf 126455112319016) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107989974220161190) (lf 6494001586253917896712) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12765696389844703002650) (lf 7674728333653995716650) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3178773)) (node (node (lf 123705863954589) (lf 131953475846196) (lf 123705863954589) (lf 123705863954589)) (node (lf 5033746499) (lf 7969759128750899150860) (lf 5033746499) (lf 5033746499)) (lf 123709957996704) (lf 3547567)))) (node (node (node (node (lf 548883) (lf 3424597) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 139650191573046) (lf 15235113123) (lf 15235113123)) (node (lf 125908377247941) (lf 720657306387398676) (lf 125908377247941) (lf 125908377247941)) (lf 55531981545509)) (node (node (lf 1216014783430770704) (lf 3506557) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 127555161366664) (lf 8855473099850629562452) (lf 127555161366664) (lf 127555161366664)) (node (lf 5436465227) (lf 127550731649046) (lf 5436465227) (lf 5436465227)) (lf 129207784521898)) (node (node (lf 6641530511650192507012) (lf 94568469331996) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132503030849705) (lf 93466340999210) (lf 132503030849705) (lf 132503030849705)) (node (lf 119311307415701) (lf 882798990016725028) (lf 119311307415701) (lf 119311307415701)) (lf 1007707)) (node (node (lf 18143888236557) (lf 100067101294636) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325099) (lf 8560199052099731406856) (lf 12819325099) (lf 12819325099)) (node (lf 69825364451415) (lf 8560226095687728234544) (lf 69825364451415) (lf 69825364451415)) (lf 3522845))) (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (node (lf 56628540203047) (lf 9371999934020294885434) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736550504854511682) (lf 7969759133148945661972) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 57731273252903)) (node (node (lf 3288604689) (lf 92369177608216) (lf 3288604689) (lf 3288604689)) (node (lf 129205167022243) (lf 123159932829786) (lf 129205167022243) (lf 129205167022243)) (node (lf 1712209) (lf 7453340374375221149722) (lf 1712209) (lf 1712209)) (lf 1657386792662138960)) (node (node (lf 13745439023113) (lf 125354795368476) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959873587) (lf 118755511091288) (lf 3959873587) (lf 3959873587)) (node (lf 135804653084887) (lf 972888576092618788) (lf 135804653084887) (lf 135804653084887)) (lf 3187075)) (node (node (lf 2214846491) (lf 126455380754476) (lf 2214846491) (lf 2214846491)) (node (lf 4228341807) (lf 7453151215494289850380) (lf 4228341807) (lf 4228341807)) (node (lf 122610245099727) (lf 8191327250706466537534) (lf 122610245099727) (lf 122610245099727)) (lf 3244331))) (node (node (node (lf 1188972293469052932) (lf 3342697) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1035927981128999074) (lf 126458467762266) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 120410416455883) (lf 972862187813158934) (lf 120410416455883) (lf 120410416455883)) (lf 1108012517094375590)) (node (node (lf 1812111379) (lf 9371783742546483036184) (lf 1812111379) (lf 1812111379)) (node (lf 11879686285) (lf 128658296356966) (lf 11879686285) (lf 11879686285)) (node (lf 1080987069898670284) (lf 765699900402073632) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1007715)) (node (node (lf 88520954912905) (lf 94569274638376) (lf 88520954912905) (lf 88520954912905)) (node (lf 12148162708) (lf 7453178234893030866952) (lf 12148162708) (lf 12148162708)) (node (lf 119311441764505) (lf 7674728331454972461094) (lf 119311441764505) (lf 119311441764505)) (lf 3326217)) (node (node (lf 999903581619609754) (lf 112162266251316) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1144019321196298398) (lf 7010483400919983849484) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 53332689952801) (lf 999913473868283984) (lf 53332689952801) (lf 53332689952801)) (lf 3440955))) (node (node (node (lf 112709673787525) (lf 3482023) (lf 112709673787525) (lf 112709673787525)) (node (lf 2751766537) (lf 1966192) (lf 2751766537) (lf 2751766537)) (node (lf 44535388921869) (lf 972874282441244694) (lf 44535388921869) (lf 44535388921869)) (lf 1080992019110461608)) (node (node (lf 83417800140907063963435012) (lf 123155503644696) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11745452199) (lf 720660610626617370) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 7453340377673756033056) (lf 14698602707) (lf 14698602707)) (lf 2023543)) (node (node (lf 10404369013426501148690) (lf 8412634124301227360296) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1107989974220161190) (lf 7453250292487068925960) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122610245066907) (lf 8560199070791429079082) (lf 122610245066907) (lf 122610245066907)) (lf 3162391)) (node (node (lf 123705863938193) (lf 126456051843126) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235326147) (lf 7969786150348663422988) (lf 15235326147) (lf 15235326147)) (lf 6913040483) (lf 3211591)))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 1523770) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026937276964839618) (lf 7453178241490100633620) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 13134604253569890156580)) (node (node (lf 1433759) (lf 3408255) (lf 1433759) (lf 1433759)) (node (lf 10994520702001000833058) (lf 128657088397396) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 5302214727) (lf 7453205266386399789082) (lf 5302214727) (lf 5302214727)) (lf 69826438324327)) (node (node (lf 7822230220957683957892) (lf 8412526031313100505116) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030800529) (lf 972874284790382640) (lf 132503030800529) (lf 132503030800529)) (node (lf 117112082825364) (lf 882802288551657508) (lf 117112082825364) (lf 117112082825364)) (lf 69826438225983)) (node (node (lf 1279039888305635340) (lf 126455380754476) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105015911276699) (lf 8560262102494514708488) (lf 105015911276699) (lf 105015911276699)) (node (lf 105784551419033653416149022) (lf 972874283917967408) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277089))) (node (node (node (lf 4630814725) (lf 3490145) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912193109426215) (lf 123158993305676) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 126457663250626) (lf 7969849205141493235732) (lf 126457663250626) (lf 126457663250626)) (lf 108203214782563297027211302)) (node (node (lf 10805715085) (lf 94568200896536) (lf 10805715085) (lf 10805715085)) (node (lf 1053944578930204834) (lf 9371999951612480929882) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 62128917192721) (lf 8560172040397571784730) (lf 62128917192721) (lf 62128917192721)) (lf 132506789224625)) (node (node (lf 2214797335) (lf 8043735265026314502172) (lf 2214797335) (lf 2214797335)) (node (lf 12550856883) (lf 6493884492663606050824) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061571270) (lf 999913472794427428) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3252619)) (node (node (lf 2080595991) (lf 100067638165556) (lf 2080595991) (lf 2080595991)) (node (lf 8523341855) (lf 8559955859918876213260) (lf 8523341855) (lf 8523341855)) (node (lf 140202699612319) (lf 8560226106682844512324) (lf 140202699612319) (lf 140202699612319)) (lf 3457325))) (node (node (node (lf 92919001391241) (lf 3457387) (lf 92919001391241) (lf 92919001391241)) (node (lf 26940786663461) (lf 126458870415456) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314784459) (lf 972865486348091414) (lf 129207314784459) (lf 129207314784459)) (lf 62129454243881)) (node (node (lf 14161191059) (lf 112160387203096) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 139653681234026) (lf 3288719399) (lf 3288719399)) (node (lf 1080987069898653840) (lf 972865486348124192) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 679987)) (node (node (lf 87971199090824) (lf 98967321215016) (lf 87971199090824) (lf 87971199090824)) (node (lf 4228309015) (lf 7453205256490795139080) (lf 4228309015) (lf 4228309015)) (node (lf 1008925627905638552) (lf 8560199068592405823526) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3293453)) (node (node (lf 53328528777241) (lf 117659824472116) (lf 53328528777241) (lf 53328528777241)) (node (lf 516145) (lf 792710503452672012) (lf 516145) (lf 516145)) (node (lf 1585320401457250336) (lf 1044957166723465310) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3211583))) (node (node (node (lf 112711552835717) (lf 3473779) (lf 112711552835717) (lf 112711552835717)) (node (lf 7046832169) (lf 119860458373196) (lf 7046832169) (lf 7046832169)) (node (lf 1495239061920104460) (lf 909834881834975254) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1925227)) (node (node (lf 86321931657363) (lf 128653061865496) (lf 86321931657363) (lf 86321931657363)) (node (lf 1450033) (lf 792721503199559712) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 8560145022098342395936) (lf 14698569875) (lf 14698569875)) (lf 7986798679)) (node (node (lf 120409073885339) (lf 117659019165736) (lf 120409073885339) (lf 120409073885339)) (node (lf 450585) (lf 7969786148149640167432) (lf 450585) (lf 450585)) (node (lf 122060489179290) (lf 999892583147356202) (lf 122060489179290) (lf 122060489179290)) (lf 3293463)) (node (node (lf 1008894837821505688) (lf 8633995060882726027318) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 14161633475) (lf 7453367388276404027404) (lf 14161633475) (lf 14161633475)) (lf 6913024035) (lf 3342663)))) (node (node (node (node (lf 1597603) (lf 3440987) (lf 1597603) (lf 1597603)) (node (lf 55528357404677) (lf 117660227125306) (lf 55528357404677) (lf 55528357404677)) (node (lf 8412670172895966150788) (lf 7453205263087864905748) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 127558718603460)) (node (node (lf 1187857) (lf 3539327) (lf 1187857) (lf 1187857)) (node (lf 10994736881380318601250) (lf 139652204838996) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 7449731143) (lf 972862187813240858) (lf 7449731143) (lf 7449731143)) (lf 110621361578709332567638062)) (node (node (lf 47832447000599) (lf 7527091322972686172188) (lf 47832447000599) (lf 47832447000599)) (node (lf 1080961229026328720) (lf 936856482887630916) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232775721031) (lf 972874282441244708) (lf 52232775721031) (lf 52232775721031)) (lf 14093884496544365527102)) (node (node (lf 88521223397517) (lf 8486457131592242069548) (lf 88521223397517) (lf 88521223397517)) (node (lf 1532077) (lf 5903624713299868942348) (lf 1532077) (lf 1532077)) (node (lf 123710025195735) (lf 7453367415764194721854) (lf 123710025195735) (lf 123710025195735)) (lf 3162407))) (node (node (node (lf 10000375941) (lf 3424613) (lf 10000375941) (lf 10000375941)) (node (lf 100617059377319) (lf 119860995244116) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 7969903248337021779988) (lf 1663051) (lf 1663051)) (lf 128108608413863)) (node (node (lf 11879456905) (lf 98966247473176) (lf 11879456905) (lf 11879456905)) (node (lf 26941055131661) (lf 126458870415456) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716473473078771728) (lf 8191264180520473935898) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 16174940336)) (node (node (lf 5972893719) (lf 119857237147676) (lf 5972893719) (lf 5972893719)) (node (lf 12550824083) (lf 7453151213295266594824) (lf 12550824083) (lf 12550824083)) (node (lf 1108007568621101254) (lf 1044957166320730148) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3350935)) (node (node (lf 6375596055) (lf 102266661453876) (lf 6375596055) (lf 6375596055)) (node (lf 105015911309471) (lf 792710503452557324) (lf 105015911309471) (lf 105015911309471)) (node (lf 8265145767599913156766) (lf 1044943972583931974) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3309873))) (node (node (node (lf 92369178402948) (lf 3260783) (lf 92369178402948) (lf 92369178402948)) (node (lf 3288670247) (lf 128658162139236) (lf 3288670247) (lf 3288670247)) (node (lf 129207314768067) (lf 114354578292758) (lf 129207314768067) (lf 129207314768067)) (lf 1621357445551800360)) (node (node (lf 1220629) (lf 8043744270026546003992) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 666609718919331852) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 7969741125347505913888) (lf 6107619411) (lf 6107619411)) (lf 2023603)) (node (node (lf 972865490711117960) (lf 102265856147496) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 34638307581975) (lf 792708304429416456) (lf 34638307581975) (lf 34638307581975)) (node (lf 123159866671256) (lf 8560081977201117233194) (lf 123159866671256) (lf 123159866671256)) (lf 3244303)) (node (node (lf 6509830169) (lf 125356405981236) (lf 6509830169) (lf 6509830169)) (node (lf 175926021586976) (lf 1044912086343516172) (lf 175926021586976) (lf 175926021586976)) (lf 123710025113761) (lf 3350935))) (node (node (node (lf 918828892453732493) (lf 3449251) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 128104984289447) (lf 128656551526476) (lf 128104984289447) (lf 128104984289447)) (node (lf 112713566560397) (lf 936859778536783894) (lf 112713566560397) (lf 112713566560397)) (lf 13355992209000575549514)) (node (node (lf 117110136283283) (lf 6862945485923151052828) (lf 117110136283283) (lf 117110136283283)) (node (lf 62125695672361) (lf 127551604064292) (lf 62125695672361) (lf 62125695672361)) (node (lf 48933972254741) (lf 7969903254934091546656) (lf 48933972254741) (lf 48933972254741)) (lf 17114783959)) (node (node (lf 120409073868947) (lf 123156577386536) (lf 120409073868947) (lf 120409073868947)) (node (lf 1405152774043533336) (lf 7453340364479616499720) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 53332690034775) (lf 7969849220534656024624) (lf 53332690034775) (lf 53332690034775)) (lf 3244315)) (node (node (lf 1335331) (lf 117659958689846) (lf 1335331) (lf 1335331)) (node (lf 46734412128323) (lf 7969903243938975268876) (lf 46734412128323) (lf 46734412128323)) (lf 15369789603) (lf 3375437))))) (node (node (node (node (node (lf 286725) (lf 3244369) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 126456051843126) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289283) (lf 8560262104693537964044) (lf 117111747289283) (lf 117111747289283)) (lf 15772442787)) (node (node (lf 385055) (lf 3416479) (lf 385055) (lf 385055)) (node (lf 1044931881915957384) (lf 123159530176596) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 112713499443340) (lf 972891874627551254) (lf 112713499443340) (lf 112713499443340)) (lf 15772434602)) (node (node (lf 117110136316053) (lf 7527046286976412385308) (lf 117110136316053) (lf 117110136316053)) (node (lf 91882494582086001678942224) (lf 909820591472197674) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311307530437) (lf 792724797103849508) (lf 119311307530437) (lf 119311307530437)) (lf 1144050110474928310)) (node (node (lf 981886983952621714) (lf 139649252048936) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11585104751532957909018) (lf 7674755336560062316552) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690001951) (lf 7969903263730184568880) (lf 53332690001951) (lf 53332690001951)) (lf 3440925))) (node (node (node (lf 2483101701) (lf 3211615) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 125356808634426) (lf 1368103) (lf 1368103)) (node (lf 1468220762757849154) (lf 999880487445233684) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 65428391796839)) (node (node (lf 2214731785) (lf 9371648634557661675544) (lf 2214731785) (lf 2214731785)) (node (lf 102816082649251) (lf 128657222615126) (lf 102816082649251) (lf 102816082649251)) (node (lf 13893198023) (lf 7453277323980437848090) (lf 13893198023) (lf 13893198023)) (lf 62129856913457)) (node (node (lf 10256777044239291965458) (lf 102265050841116) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 3959857203) (lf 999917872787210328) (lf 3959857203) (lf 3959857203)) (node (lf 122610110882003) (lf 104460987121700) (lf 122610110882003) (lf 122610110882003)) (lf 17114579134)) (node (node (lf 10537312397) (lf 123156845821996) (lf 10537312397) (lf 10537312397)) (node (lf 102266662387868) (lf 7010429357724455305228) (lf 102266662387868) (lf 102266662387868)) (node (lf 123710025162911) (lf 7969930293024530235454) (lf 123710025162911) (lf 123710025162911)) (lf 3326247))) (node (node (node (lf 9740061028098951421956) (lf 3424615) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 127005875364007) (lf 126458199326806) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328519692063703115) (lf 1044916484793237524) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 1044962122311188646)) (node (node (lf 7674638256168252833928) (lf 7822257240352062128152) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1351106279510409228) (lf 128658162139236) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 123709085556881) (lf 8191327230915257237530) (lf 123709085556881) (lf 123709085556881)) (lf 958515)) (node (node (lf 48930482233353) (lf 9371999917527620468764) (lf 48930482233353) (lf 48930482233353)) (node (lf 3557072917) (lf 909801896485765128) (lf 3557072917) (lf 3557072917)) (node (lf 53332287348761) (lf 8560081975002093977638) (lf 53332287348761) (lf 53332287348761)) (lf 3227913)) (node (node (lf 12819095707) (lf 126455917625396) (lf 12819095707) (lf 12819095707)) (node (lf 140200551833759) (lf 7969687071156861091852) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843297) (lf 8560262142076933308496) (lf 1843297) (lf 1843297)) (lf 3309881))) (node (node (node (lf 9887797112474236461060) (lf 3408241) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 3288670245) (lf 139653412798566) (lf 3288670245) (lf 3288670245)) (node (lf 1053962173398212802) (lf 972870983906312214) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 132506789388457)) (node (node (lf 29139004465157) (lf 8634058094784834912280) (lf 29139004465157) (lf 29139004465157)) (node (lf 11879702699) (lf 972858891627593748) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 8191147090228696973344) (lf 14698586323) (lf 14698586323)) (lf 958565)) (node (node (lf 50031738740763) (lf 128654135607336) (lf 50031738740763) (lf 50031738740763)) (node (lf 135252682399922) (lf 7453232278088559411208) (lf 135252682399922) (lf 135252682399922)) (node (lf 12765696389844702937114) (lf 7453376411968333201450) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3195157)) (node (node (lf 123705863954585) (lf 139650057355316) (lf 123705863954585) (lf 123705863954585)) (node (lf 13356277955) (lf 8560054939110678544396) (lf 13356277955) (lf 13356277955)) (lf 1013431976446263456) (lf 3178821)))) (node (node (node (node (lf 548899) (lf 3490133) (lf 548899) (lf 548899)) (node (lf 1017911383730471075) (lf 112162668904506) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 117111747289221) (lf 909808493555531796) (lf 117111747289221) (lf 117111747289221)) (lf 57731139018789)) (node (node (lf 1302673) (lf 3539325) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 126458065109076) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 720660605190799386) (lf 5436465223) (lf 5436465223)) (lf 62129856929895)) (node (node (lf 7822122132367603810436) (lf 7527082315773431414812) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 97318390276241) (lf 855780694075883568) (lf 97318390276241) (lf 97318390276241)) (node (lf 118761551708356) (lf 909820588183601188) (lf 118761551708356) (lf 118761551708356)) (lf 1007675)) (node (node (lf 15944730714125) (lf 7822257251347178405932) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325083) (lf 909801898902110216) (lf 12819325083) (lf 12819325083)) (node (lf 69825364451407) (lf 936845486898937904) (lf 69825364451407) (lf 69825364451407)) (lf 3178785))) (node (node (node (lf 4630618117) (lf 3342687) (lf 4630618117) (lf 4630618117)) (node (lf 10846928735012546469922) (lf 131953878499386) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 127007486173379) (lf 7453277320681902964756) (lf 127007486173379) (lf 127007486173379)) (lf 65428391780423)) (node (node (lf 5436088337) (lf 7822194189957278826520) (lf 5436088337) (lf 5436088337)) (node (lf 837765199746654370) (lf 125358956118106) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 53331750412365) (lf 7969849208440028119066) (lf 53331750412365) (lf 53331750412365)) (lf 1657386792662138928)) (node (node (lf 1677910037) (lf 126454307012636) (lf 1677910037) (lf 1677910037)) (node (lf 12282405043) (lf 5460866824533992112136) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415303) (lf 999910174259494948) (lf 135804250415303) (lf 135804250415303)) (lf 3195139)) (node (node (lf 2214846487) (lf 128654404042796) (lf 2214846487) (lf 2214846487)) (node (lf 4228341791) (lf 7674512144379207122956) (lf 4228341791) (lf 4228341791)) (node (lf 140202699612375) (lf 8560262132181328658494) (lf 140202699612375) (lf 140202699612375)) (lf 3260715))) (node (node (node (lf 1188972293469110281) (lf 3359083) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 1035927981531660455) (lf 128657491050586) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 129206509478091) (lf 999883785980035094) (lf 129206509478091) (lf 129206509478091)) (lf 1908841)) (node (node (lf 1812127763) (lf 123155503644696) (lf 1812127763) (lf 1812127763)) (node (lf 96768634470540) (lf 131956831289446) (lf 96768634470540) (lf 96768634470540)) (node (lf 1008921229322190992) (lf 792721498568949792) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1007699)) (node (node (lf 119307817394325) (lf 8264916056523206393896) (lf 119307817394325) (lf 119307817394325)) (node (lf 1499191) (lf 7969687068957837836296) (lf 1499191) (lf 1499191)) (node (lf 123709622509721) (lf 7674755353052736733222) (lf 123709622509721) (lf 123709622509721)) (lf 3178765)) (node (node (lf 1318945) (lf 8043735278220454035508) (lf 1318945) (lf 1318945)) (node (lf 1144019321196232862) (lf 7453205258689818394636) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 53332287299617) (lf 1044949470142070864) (lf 53332287299617) (lf 53332287299617)) (lf 3473723))) (node (node (node (lf 112710479126669) (lf 3359091) (lf 112710479126669) (lf 112710479126669)) (node (lf 7046766629) (lf 2080894) (lf 7046766629) (lf 7046766629)) (node (lf 42336231399437) (lf 909831583300042774) (lf 42336231399437) (lf 42336231399437)) (lf 128108541542568)) (node (node (lf 83418980732527781374738436) (lf 9371954879332323426328) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226795) (lf 855768599447978010) (lf 12819226795) (lf 12819226795)) (node (lf 14430134467) (lf 7674701306558673305632) (lf 14430134467) (lf 14430134467)) (lf 8523800679)) (node (node (lf 87421711769747) (lf 112161460944936) (lf 87421711769747) (lf 87421711769747)) (node (lf 450613) (lf 7010555456314998652936) (lf 450613) (lf 450613)) (node (lf 122610245001371) (lf 909820590599782442) (lf 122610245001371) (lf 122610245001371)) (lf 3211543)) (node (node (lf 123705863905425) (lf 128655075131446) (lf 123705863905425) (lf 123705863905425)) (node (lf 13624729795) (lf 8560081960708442816524) (lf 13624729795) (lf 13624729795)) (lf 7181475939) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 139650460008506) (lf 55528357437477) (lf 55528357437477)) (node (lf 954875284410613892) (lf 7969687075554907602964) (lf 954875284410613892) (lf 954875284410613892)) (lf 13134604255219358924836)) (node (node (lf 1695903) (lf 3441023) (lf 1695903) (lf 1695903)) (node (lf 10994736874783114616866) (lf 9371999948313946046548) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 6375989323) (lf 7969714100451206758426) (lf 6375989323) (lf 6375989323)) (lf 69826438324303)) (node (node (lf 7822230220957885309060) (lf 8633886960198017777692) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 797232803100295312) (lf 972881981371777086) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 118761551593620) (lf 891809487940616228) (lf 118761551593620) (lf 118761551593620)) (lf 14093884496544902529118)) (node (node (lf 1279038238836817932) (lf 1409068) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911211163) (lf 972852293685411848) (lf 105015911211163) (lf 105015911211163)) (node (lf 105785658228184424664186910) (lf 8560289146082511536176) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 3195173))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912193109418018) (lf 125358016593996) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 126458200121538) (lf 855765300443332628) (lf 126458200121538) (lf 126458200121538)) (lf 128108608643271)) (node (node (lf 11879456909) (lf 9371720692151699734552) (lf 11879456909) (lf 11879456909)) (node (lf 1053944579064422562) (lf 131956025983066) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12396644407632502292496) (lf 7453376403172240179226) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 16175136976)) (node (node (lf 48930482233367) (lf 8634031075386093895708) (lf 48930482233367) (lf 48930482233367)) (node (lf 12282388643) (lf 7453115184498247565320) (lf 12282388643) (lf 12282388643)) (node (lf 999917878962176198) (lf 114356591919140) (lf 999917878962176198) (lf 999917878962176198)) (lf 3260675)) (node (node (lf 4228112411) (lf 100067638165556) (lf 4228112411) (lf 4228112411)) (node (lf 69823216705591) (lf 666609718046916620) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699579599) (lf 936856482015215684) (lf 140202699579599) (lf 140202699579599)) (lf 3522861))) (node (node (node (lf 756688309946753156) (lf 3162479) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 2751782949) (lf 128657893703776) (lf 2751782949) (lf 2751782949)) (node (lf 120410416439491) (lf 93461307228182) (lf 120410416439491) (lf 120410416439491)) (lf 62129454227497)) (node (node (lf 12013756563) (lf 8634031073187070640152) (lf 12013756563) (lf 12013756563)) (node (lf 4228259887) (lf 139654083887216) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 87968312492064) (lf 1728595) (lf 1728595)) (lf 111830139851395718072385586)) (node (node (lf 118757994471572) (lf 100066832859176) (lf 118757994471572) (lf 118757994471572)) (node (lf 7986470967) (lf 7969714090555602108424) (lf 7986470967) (lf 7986470967)) (node (lf 1008925627905638552) (lf 909818391576526886) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3326221)) (node (node (lf 2214830097) (lf 119858847760436) (lf 2214830097) (lf 2214830097)) (node (lf 516129) (lf 855760899175383052) (lf 516129) (lf 516129)) (lf 1585320401054597152) (lf 3244351))) (node (node (node (lf 774704907479523460) (lf 3506547) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 57727649128457) (lf 123158993305676) (lf 57727649128457) (lf 57727649128457)) (node (lf 1495237412451287052) (lf 936856480001851414) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 61030076801099)) (node (node (lf 99516071190675) (lf 9371999915328597213208) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719405) (lf 855771897982861344) (lf 3288719405) (lf 3288719405)) (node (lf 8043744303020015894674) (lf 7969876233336327274528) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 7986798647)) (node (node (lf 102815008776339) (lf 9371909852132142661672) (lf 102815008776339) (lf 102815008776339)) (node (lf 434217) (lf 8191147077034557440008) (lf 434217) (lf 434217)) (node (lf 120410617757850) (lf 1044928579421143082) (lf 120410617757850) (lf 120410617757850)) (lf 3326231)) (node (node (lf 1008894837821505680) (lf 112162400469046) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15235375299) (lf 882782500161093644) (lf 15235375299) (lf 15235375299)) (lf 15504023779) (lf 3195211)))) (node (node (node (node (lf 106663500726404) (lf 3473755) (lf 106663500726404) (lf 106663500726404)) (node (lf 55528894275589) (lf 8634058113476532584506) (lf 55528894275589) (lf 55528894275589)) (node (lf 1026937276964839556) (lf 7969714097152671875092) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 15369781444)) (node (node (lf 1140957193) (lf 6198808653873847435288) (lf 1140957193) (lf 1140957193)) (node (lf 96218878664867) (lf 119861129461846) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449862223) (lf 7453232287984164061210) (lf 7449862223) (lf 7449862223)) (lf 110621361578709332299202606)) (node (node (lf 10256632915856673923090) (lf 7822239228152575868956) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 1080961229026295952) (lf 972885279906660420) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 52232775720983) (lf 1044931877552914468) (lf 52232775720983) (lf 52232775720983)) (lf 140204310257855)) (node (node (lf 10805813403) (lf 116559775957036) (lf 10805813403) (lf 10805813403)) (node (lf 1532061) (lf 666609713080860684) (lf 1532061) (lf 1532061)) (node (lf 123710025195727) (lf 7969876249829001691198) (lf 123710025195727) (lf 123710025195727)) (lf 3211559))) (node (node (node (lf 13221601413) (lf 3457381) (lf 13221601413) (lf 13221601413)) (node (lf 127005338443943) (lf 125358553464916) (lf 127005338443943) (lf 127005338443943)) (node (lf 50033081294923) (lf 7969930269934786052116) (lf 50033081294923) (lf 50033081294923)) (lf 127008828350631)) (node (node (lf 14026940553) (lf 9371756720948718764056) (lf 14026940553) (lf 14026940553)) (node (lf 24741897609229) (lf 128657893703776) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573325) (lf 8560199061995336056858) (lf 123709085573325) (lf 123709085573325)) (lf 132506722107568)) (node (node (lf 2214797333) (lf 123155772080156) (lf 2214797333) (lf 2214797333)) (node (lf 6863008549520194945170) (lf 7969660047360073564168) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1108007568553951430) (lf 127550731649060) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3482023)) (node (node (lf 6375858207) (lf 9371783757939645825076) (lf 6375858207) (lf 6375858207)) (node (lf 140200551866551) (lf 909804095509020684) (lf 140200551866551) (lf 140200551866551)) (node (lf 9371954918371161194654) (lf 7969930299621600002122) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3424565))) (node (node (node (lf 92369178460297) (lf 3285391) (lf 92369178460297) (lf 92369178460297)) (node (lf 26940786663433) (lf 1867876) (lf 26940786663433) (lf 26940786663433)) (node (lf 981897982156300482) (lf 118753161674774) (lf 981897982156300482) (lf 981897982156300482)) (lf 1621357445551783976)) (node (node (lf 46732801122323) (lf 8265105198911463276568) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468971) (lf 720652914045222924) (lf 7449468971) (lf 7449468971)) (node (lf 5839151171) (lf 7453250305681208459296) (lf 5839151171) (lf 5839151171)) (lf 1859795)) (node (node (lf 1269787) (lf 112161460944936) (lf 1269787) (lf 1269787)) (node (lf 105015642841255) (lf 882780298319003656) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 7453340383171314171946) (lf 1794139) (lf 1794139)) (lf 3260687)) (node (node (lf 6509830161) (lf 126455917625396) (lf 6509830161) (lf 6509830161)) (node (lf 1597507) (lf 7453232280287582666764) (lf 1597507) (lf 1597507)) (lf 123709622460577) (lf 3375425))) (node (node (node (lf 918828892453707908) (lf 3187075) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 128104447402121) (lf 131955086458956) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912724033677) (lf 972888576092618774) (lf 114912724033677) (lf 114912724033677)) (lf 13355992209000575549482)) (node (node (lf 86321931657349) (lf 8264898035527627112476) (lf 86321931657349) (lf 86321931657349)) (node (lf 7583703085) (lf 909818392046288934) (lf 7583703085) (lf 7583703085)) (node (lf 12544308436063486623812) (lf 7969930276531855818784) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 17114783927)) (node (node (lf 837756402579759250) (lf 125355600674856) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1531963) (lf 855758703373565960) (lf 1531963) (lf 1531963)) (node (lf 53332690034767) (lf 8191210149419573297200) (lf 53332690034767) (lf 53332690034767)) (lf 3277083)) (node (node (lf 2617548835) (lf 119858981978166) (lf 2617548835) (lf 2617548835)) (node (lf 55531042021443) (lf 909804097925365772) (lf 55531042021443) (lf 55531042021443)) (lf 15772475619) (lf 3457357))))) (node (node (node (node (node (lf 548869) (lf 3342673) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 128655075131446) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311491) (lf 972854492708667404) (lf 125907840311491) (lf 125907840311491)) (lf 8634112179769926238370)) (node (node (lf 647199) (lf 3441021) (lf 647199) (lf 647199)) (node (lf 127554691580040) (lf 125358553464916) (lf 127554691580040) (lf 127554691580040)) (node (lf 114362968211596) (lf 999917870841004054) (lf 114362968211596) (lf 114362968211596)) (lf 15772237994)) (node (node (lf 117108525670533) (lf 7822194192156302082076) (lf 117108525670533) (lf 117108525670533)) (node (lf 97318524526761) (lf 972870985852846122) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311307530389) (lf 909818389160312868) (lf 119311307530389) (lf 119311307530389)) (lf 1040507)) (node (node (lf 1286173) (lf 98967589650476) (lf 1286173) (lf 1286173)) (node (lf 11585104751532957843482) (lf 7969903241739952013320) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825498701855) (lf 8191264192615101841456) (lf 69825498701855) (lf 69825498701855)) (lf 3473693))) (node (node (node (lf 4630585349) (lf 3277151) (lf 4630585349) (lf 4630585349)) (node (lf 56628003282983) (lf 126456320278586) (lf 56628003282983) (lf 56628003282983)) (node (lf 1468229558850871362) (lf 7453232284685629177876) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 61029942616135)) (node (node (lf 3288473609) (lf 6862945483724127797272) (lf 3288473609) (lf 3288473609)) (node (lf 129204361715875) (lf 131955757547606) (lf 129204361715875) (lf 129204361715875)) (node (lf 14966972619) (lf 7969786158045244817434) (lf 14966972619) (lf 14966972619)) (lf 62129856716849)) (node (node (lf 1253401) (lf 112160655638556) (lf 1253401) (lf 1253401)) (node (lf 3557187619) (lf 1044953869060997208) (lf 3557187619) (lf 3557187619)) (node (lf 119311441748167) (lf 108859033698340) (lf 119311441748167) (lf 119311441748167)) (lf 140204243140798)) (node (node (lf 720662262378037388) (lf 125355869110316) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564735) (lf 7231790286609372577804) (lf 1564735) (lf 1564735)) (node (lf 140202833862863) (lf 8191291221909447508030) (lf 140202833862863) (lf 140202833862863)) (lf 3162411))) (node (node (node (lf 1188963496839159812) (lf 3228009) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 819750800968704162) (lf 1753174) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 12175328519692063694914) (lf 855768595756695574) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 9076843046387410583718)) (node (node (lf 1204243) (lf 8633913979596758794264) (lf 1204243) (lf 1204243)) (node (lf 11879686315) (lf 131956697071716) (lf 11879686315) (lf 11879686315)) (node (lf 132505178579089) (lf 972862189290061850) (lf 132505178579089) (lf 132505178579089)) (lf 974931)) (node (node (lf 5972959257) (lf 131951865233436) (lf 5972959257) (lf 5972959257)) (node (lf 11363716796102272647188) (lf 972852292208476168) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332287332377) (lf 7453340380972290916390) (lf 53332287332377) (lf 53332287332377)) (lf 3260681)) (node (node (lf 14966579355) (lf 128654940913716) (lf 14966579355) (lf 14966579355)) (node (lf 860289795624386718) (lf 8559982881516640485388) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690018385) (lf 972891876104011856) (lf 53332690018385) (lf 53332690018385)) (lf 3359035))) (node (node (node (lf 9887797121270329483268) (lf 3441009) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 26940786647049) (lf 1917034) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 855780690384781334) (lf 1679437) (lf 1679437)) (lf 131957033582820)) (node (node (lf 46732801187861) (lf 119856968712216) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702695) (lf 111058526748694) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 8560081971703559094304) (lf 14295916739) (lf 14295916739)) (lf 958549)) (node (node (lf 10404224882845128286226) (lf 131952670539816) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 135252212596902) (lf 8560036922513145774088) (lf 135252212596902) (lf 135252212596902)) (node (lf 12765696388194831515674) (lf 7674755355251759988778) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3227925)) (node (node (lf 88521223381137) (lf 7822257256844736544822) (lf 88521223381137) (lf 88521223381137)) (node (lf 13624713411) (lf 7010555458514021908492) (lf 13624713411) (lf 13624713411)) (lf 123709555343520) (lf 3227973)))) (node (node (node (node (lf 1161964990027153412) (lf 3539285) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 55528088969251) (lf 116560715481146) (lf 55528088969251) (lf 55528088969251)) (node (lf 125907840311429) (lf 972858889278242836) (lf 125907840311429) (lf 125907840311429)) (lf 13134604255219359170628)) (node (node (lf 1433745) (lf 3359103) (lf 1433745) (lf 1433745)) (node (lf 32438747504683) (lf 9371981933915436531796) (lf 32438747504683) (lf 32438747504683)) (node (lf 6376005711) (lf 6493974574551758274586) (lf 6376005711) (lf 6376005711)) (lf 69826572574827)) (node (node (lf 7822230220957885309074) (lf 8043591149838238384156) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 132503030833321) (lf 936845487368699952) (lf 132503030833321) (lf 132503030833321)) (node (lf 118761551708308) (lf 972870983906312228) (lf 118761551708308) (lf 118761551708308)) (lf 25502367860)) (node (node (lf 18143888187405) (lf 102266124582956) (lf 18143888187405) (lf 18143888187405)) (node (lf 12550758555) (lf 7969930263337716285448) (lf 12550758555) (lf 12550758555)) (node (lf 69825364451359) (lf 8191327243009885143088) (lf 69825364451359) (lf 69825364451359)) (lf 3211553))) (node (node (node (lf 2483200005) (lf 3408225) (lf 2483200005) (lf 2483200005)) (node (lf 10847144907794660253730) (lf 139650460008506) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 127008023044291) (lf 7969786154746709934100) (lf 127008023044291) (lf 127008023044291)) (lf 61029808136231)) (node (node (lf 5436219409) (lf 7895981166252251250712) (lf 5436219409) (lf 5436219409)) (node (lf 1053937981860438178) (lf 126458467762266) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 62128917192783) (lf 8191210137324945391642) (lf 62128917192783) (lf 62128917192783)) (lf 1657386792661942320)) (node (node (lf 48929945346069) (lf 1277980) (lf 48929945346069) (lf 48929945346069)) (node (lf 12148170915) (lf 630578717038575624) (lf 12148170915) (lf 12148170915)) (node (lf 122609976631495) (lf 1044946171204288548) (lf 122609976631495) (lf 122609976631495)) (lf 3219847)) (node (node (lf 4228128799) (lf 131952938975276) (lf 4228128799) (lf 4228128799)) (node (lf 8523341883) (lf 7969660049559096819724) (lf 8523341883) (lf 8523341883)) (node (lf 122610245099679) (lf 1044939574537420862) (lf 122610245099679) (lf 122610245099679)) (lf 3309867))) (node (node (node (lf 92918464454789) (lf 3391851) (lf 92918464454789) (lf 92918464454789)) (node (lf 1035927981531652258) (lf 131956025983066) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120410282221763) (lf 855771894291628054) (lf 120410282221763) (lf 120410282221763)) (lf 62129454243941)) (node (node (lf 10403094675) (lf 125354526933016) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 139653412798566) (lf 1433647) (lf 1433647)) (node (lf 1080978823360118928) (lf 855771894291660832) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 1007667)) (node (node (lf 119307280490633) (lf 8412490009113151242280) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228309043) (lf 720650709586149384) (lf 4228309043) (lf 4228309043)) (node (lf 123709622493337) (lf 7969903258232626429990) (lf 123709622493337) (lf 123709622493337)) (lf 3195149)) (node (node (lf 6509830175) (lf 116560312827956) (lf 6509830175) (lf 6509830175)) (node (lf 1144019320927797406) (lf 7969714092754625363980) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1585320401457315920) (lf 999917871914795096) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3506491))) (node (node (node (lf 112711552868493) (lf 3391859) (lf 112711552868493) (lf 112711552868493)) (node (lf 57727112224777) (lf 116561923440716) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388872717) (lf 972881979022753814) (lf 44535388872717) (lf 44535388872717)) (lf 131957033582760)) (node (node (lf 83418980840614172431630340) (lf 125354526933016) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819226791) (lf 972862189759823898) (lf 12819226791) (lf 12819226791)) (node (lf 14430134419) (lf 7969849211738563002400) (lf 14430134419) (lf 14430134419)) (lf 8523800663)) (node (node (lf 120407194837147) (lf 116559507521576) (lf 120407194837147) (lf 120407194837147)) (node (lf 3691421737) (lf 7453277314084833198088) (lf 3691421737) (lf 3691421737)) (node (lf 122060489244874) (lf 8191327239711350259754) (lf 122060489244874) (lf 122060489244874)) (lf 3227927)) (node (node (lf 725166411895472272) (lf 1490998) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 14161600707) (lf 7453340366678639755276) (lf 14161600707) (lf 14161600707)) (lf 7181492323) (lf 3260743)))) (node (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 55528894308389) (lf 112162668904506) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026932878448541828) (lf 6493974571253223391252) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 127558718603460)) (node (node (lf 1695919) (lf 3473791) (lf 1695919) (lf 1695919)) (node (lf 10994736881380318609451) (lf 131955623329876) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 7449731147) (lf 792718200034066458) (lf 7449731147) (lf 7449731147)) (lf 110621361578709332567834702)) (node (node (lf 30238650343447) (lf 98966515908636) (lf 30238650343447) (lf 30238650343447)) (node (lf 1080961229026328744) (lf 999903578733396030) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1761367) (lf 909823886718533668) (lf 1761367) (lf 1761367)) (lf 14093884496544902529086)) (node (node (lf 1279039888305586188) (lf 139649520484396) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 855786745484361882) (lf 666609712141336588) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 105785658228184424395685918) (lf 999895881682239536) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3227941))) (node (node (node (lf 10000343173) (lf 3375461) (lf 10000343173) (lf 10000343173)) (node (lf 100616656707747) (lf 131955086458956) (lf 100616656707747) (lf 100616656707747)) (node (lf 126458200178887) (lf 7969876226739257507860) (lf 126458200178887) (lf 126458200178887)) (lf 128108608643239)) (node (node (lf 14026940557) (lf 6862999526919656341528) (lf 14026940557) (lf 14026940557)) (node (lf 1417261) (lf 139652607492186) (lf 1417261) (lf 1417261)) (node (lf 12396716465226540220432) (lf 7674755346455666966554) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 16175136944)) (node (node (lf 1677910025) (lf 116558702215196) (lf 1677910025) (lf 1677910025)) (node (lf 12282388627) (lf 7969624018563054534664) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568621101266) (lf 999917870841004068) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3293443)) (node (node (lf 6375596059) (lf 9371765743541136310324) (lf 6375596059) (lf 6375596059)) (node (lf 96114251522628260181950494) (lf 76968230043660) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202699579551) (lf 999906876798517316) (lf 140202699579551) (lf 140202699579551)) (lf 3178801))) (node (node (node (lf 83572548509828) (lf 3211631) (lf 83572548509828) (lf 83572548509828)) (node (lf 22542605918217) (lf 131956428636256) (lf 22542605918217) (lf 22542605918217)) (node (lf 129206509461699) (lf 96760244764694) (lf 129206509461699) (lf 129206509461699)) (lf 13282160193960349040680)) (node (node (lf 14161240211) (lf 116558433779736) (lf 14161240211) (lf 14161240211)) (node (lf 7449485359) (lf 972852294557827080) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 7010510433512864399392) (lf 5839167571) (lf 5839167571)) (lf 2023651)) (node (node (lf 118757524668552) (lf 100066832859176) (lf 118757524668552) (lf 118757524668552)) (node (lf 3691307031) (lf 747672307484622856) (lf 3691307031) (lf 3691307031)) (node (lf 119311374647448) (lf 7453277332776530870314) (lf 119311374647448) (lf 119311374647448)) (lf 3162383)) (node (node (lf 6509830173) (lf 9371927873127721943092) (lf 6509830173) (lf 6509830173)) (node (lf 4228259873) (lf 909804095509135372) (lf 4228259873) (lf 4228259873)) (lf 123710025179345) (lf 3277119))) (node (node (node (lf 918820095555379332) (lf 3539315) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7046766601) (lf 125358016593996) (lf 7046766601) (lf 7046766601)) (node (lf 114912724082885) (lf 1044942872669356054) (lf 114912724082885) (lf 114912724082885)) (lf 61030076604459)) (node (node (lf 117108257235091) (lf 131951596797976) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288703017) (lf 972865488294707232) (lf 3288703017) (lf 3288703017)) (node (lf 1744981) (lf 882793495277371424) (lf 1744981) (lf 1744981)) (lf 7986667575)) (node (node (lf 120407194820755) (lf 119858042454056) (lf 120407194820755) (lf 120407194820755)) (node (lf 434201) (lf 8560081958509419560968) (lf 434201) (lf 434201)) (node (lf 999919527894007962) (lf 7453340386469849055280) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162395)) (node (node (lf 1008894837821472912) (lf 8043735279319965663286) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8338874188302428700867) (lf 7453376395475658784780) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15772459235) (lf 3244363)))) (node (node (node (node (lf 1089541) (lf 3490139) (lf 1089541) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 119859250413626) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 891794094777729044) (lf 1630279) (lf 1630279)) (lf 15571132612)) (node (node (lf 2214731789) (lf 6862891440528599253016) (lf 2214731789) (lf 2214731789)) (node (lf 129204361732267) (lf 123159664394326) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448523) (lf 7969741122048971030554) (lf 14027448523) (lf 14027448523)) (lf 110621361574202983892762670)) (node (node (lf 10256777031044749778962) (lf 8633895967397272535068) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 1080961228892078224) (lf 972886379418288198) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 48934106488855) (lf 909831583300042788) (lf 48934106488855) (lf 48934106488855)) (lf 17114775774)) (node (node (lf 88521223348365) (lf 9371900847131911159852) (lf 88521223348365) (lf 88521223348365)) (node (lf 1482925) (lf 6124985642184786214924) (lf 1482925) (lf 1482925)) (node (lf 140202833862875) (lf 7453376422963449479230) (lf 140202833862875) (lf 140202833862875)) (lf 3227943))) (node (node (node (lf 13221666949) (lf 3506533) (lf 13221666949) (lf 13221666949)) (node (lf 127005875314855) (lf 126458065109076) (lf 127005875314855) (lf 127005875314855)) (node (lf 58829979623499) (lf 8191327227616722354196) (lf 58829979623499) (lf 58829979623499)) (lf 135805189808295)) (node (node (lf 11879587985) (lf 6863008534118911098904) (lf 11879587985) (lf 11879587985)) (node (lf 26941055082509) (lf 131956428636256) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178595533) (lf 909811794506760218) (lf 132505178595533) (lf 132505178595533)) (lf 974965)) (node (node (lf 1677893641) (lf 125354795368476) (lf 1677893641) (lf 1677893641)) (node (lf 1482805) (lf 693629111150755848) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 7453250308979743342630) (lf 1777753) (lf 1777753)) (lf 3383707)) (node (node (lf 10805829787) (lf 112162266251316) (lf 10805829787) (lf 10805829787)) (node (lf 140200551866543) (lf 972854491231731724) (lf 140200551866543) (lf 140200551866543)) (node (lf 9371954918371161129118) (lf 8191327257303536304202) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3506485))) (node (node (node (lf 1155085) (lf 3309935) (lf 1155085) (lf 1155085)) (node (lf 2751782921) (lf 128658296356966) (lf 2751782921) (lf 2751782921)) (node (lf 1053955576194228418) (lf 909818389160312854) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 132506789404901)) (node (node (lf 29139004497941) (lf 117657945423896) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243495) (lf 720652914447876108) (lf 4228243495) (lf 4228243495)) (node (lf 5839151123) (lf 7969759139746015428640) (lf 5839151123) (lf 5839151123)) (lf 1859763)) (node (node (lf 32437673631771) (lf 116559507521576) (lf 32437673631771) (lf 32437673631771)) (node (lf 135802505322663) (lf 909801896485879816) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909840411) (lf 7969849217236121141290) (lf 52232909840411) (lf 52232909840411)) (lf 3293455)) (node (node (lf 87046200935750735069642768) (lf 128654940913716) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4765294659) (lf 7969741114352389636108) (lf 4765294659) (lf 4765294659)) (lf 123709958062288) (lf 3408193))) (node (node (node (lf 253969) (lf 3219847) (lf 253969) (lf 253969)) (node (lf 128104984289417) (lf 139651667968076) (lf 128104984289417) (lf 128104984289417)) (node (lf 114362968260804) (lf 999910174259494934) (lf 114362968260804) (lf 114362968260804)) (lf 13355992207350703931434)) (node (node (lf 117108525703317) (lf 8412471988117571960860) (lf 117108525703317) (lf 117108525703317)) (node (lf 62125695672337) (lf 909818392448942118) (lf 62125695672337) (lf 62125695672337)) (node (lf 12544308436063486623764) (lf 8191327234213792120864) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 16577781975)) (node (node (lf 981871590655615122) (lf 126455112319016) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638576050203) (lf 7453367386077380771848) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701915) (lf 8560145030894435418160) (lf 69825498701915) (lf 69825498701915)) (lf 3293467)) (node (node (lf 2885984291) (lf 123157516910646) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 7969930265536739541004) (lf 55531042086981) (lf 55531042086981)) (lf 15504007363) (lf 3490125))))) (node (node (node (node (node (lf 286739) (lf 3375445) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 131953610063926) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182403) (lf 1044912086746726412) (lf 125908377182403) (lf 125908377182403)) (lf 1876069)) (node (node (lf 647215) (lf 3473789) (lf 647215) (lf 647215)) (node (lf 1044931881915957384) (lf 8634112170965712289876) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1695823) (lf 118754638495766) (lf 1695823) (lf 1695823)) (lf 129207784521898)) (node (node (lf 117110136283269) (lf 8412490002516081475612) (lf 117110136283269) (lf 117110136283269)) (node (lf 132503030849709) (lf 972870986255499306) (lf 132503030849709) (lf 132503030849709)) (node (lf 117112149942421) (lf 1044926379994693668) (lf 117112149942421) (lf 117112149942421)) (lf 1007723)) (node (node (lf 18143888236565) (lf 8633895976193365557292) (lf 18143888236565) (lf 18143888236565)) (node (lf 11585104749883086422042) (lf 8191264170624869285896) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52232909938767) (lf 7969930285327948841008) (lf 52232909938767) (lf 52232909938767)) (lf 3490077))) (node (node (node (lf 1409392645) (lf 3293535) (lf 1409392645) (lf 1409392645)) (node (lf 56628540153895) (lf 128655343566906) (lf 56628540153895) (lf 56628540153895)) (node (lf 1468229559387799623) (lf 7453250299084138692628) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 61029942616103)) (node (node (lf 5435957257) (lf 8264898033328603856920) (lf 5435957257) (lf 5435957257)) (node (lf 129205167055019) (lf 139652339056726) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966972615) (lf 8560081968405024210970) (lf 14966972615) (lf 14966972615)) (lf 62129454063665)) (node (node (lf 18143619768341) (lf 116558702215196) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557187603) (lf 118755108438104) (lf 3557187603) (lf 3557187603)) (node (lf 122610110881991) (lf 936859778536783908) (lf 122610110881991) (lf 122610110881991)) (lf 3162371)) (node (node (lf 1302559) (lf 8855473077860397006892) (lf 1302559) (lf 1302559)) (node (lf 4228341815) (lf 7305577262904345001996) (lf 4228341815) (lf 4228341815)) (node (lf 140202833862815) (lf 936853183480332350) (lf 140202833862815) (lf 140202833862815)) (lf 3195179))) (node (node (node (lf 1188972292932182020) (lf 3309929) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 1035923583082487970) (lf 125358956118106) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 113813212455107) (lf 909811792090447894) (lf 113813212455107) (lf 113813212455107)) (lf 1108013067185733798)) (node (node (lf 1543675923) (lf 102264782405656) (lf 1543675923) (lf 1543675923)) (node (lf 11611234445) (lf 139653278580836) (lf 11611234445) (lf 11611234445)) (node (lf 132506252353681) (lf 1044919783328120858) (lf 132506252353681) (lf 132506252353681)) (lf 974899)) (node (node (lf 5972893705) (lf 139648446742556) (lf 5972893705) (lf 5972893705)) (node (lf 12148170901) (lf 5903651732698609958920) (lf 12148170901) (lf 12148170901)) (node (lf 123709622509781) (lf 7453367402570055188518) (lf 123709622509781) (lf 123709622509781)) (lf 3293449)) (node (node (lf 14966841503) (lf 1474612) (lf 14966841503) (lf 14966841503)) (node (lf 1144019321196298414) (lf 6493974566855176880140) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332690018337) (lf 8560289163674697580624) (lf 53332690018337) (lf 53332690018337)) (lf 3391803))) (node (node (node (lf 9887797121271134789636) (lf 3457393) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 57727649128485) (lf 139653681234026) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388921925) (lf 909823886718533654) (lf 44535388921925) (lf 44535388921925)) (lf 1080992019110461608)) (node (node (lf 46732801122309) (lf 9371927857734559154200) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819243183) (lf 118755510910998) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 7231979448788838760480) (lf 14295916691) (lf 14295916691)) (lf 958517)) (node (node (lf 10404368998033204142098) (lf 1376296) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 135252682399910) (lf 6494019600652427411464) (lf 135252682399910) (lf 135252682399910)) (node (lf 122610245066955) (lf 7969903260431649685546) (lf 122610245066955) (lf 122610245066955)) (lf 3293461)) (node (node (lf 123705863938201) (lf 102266795671606) (lf 123705863938201) (lf 123705863938201)) (node (lf 14161584323) (lf 7453277316283856453644) (lf 14161584323) (lf 14161584323)) (lf 1859683) (lf 3162439)))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 126456320278586) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377182341) (lf 7010456383720266088468) (lf 125908377182341) (lf 125908377182341)) (lf 13134604255219359170596)) (node (node (lf 1695889) (lf 3383707) (lf 1695889) (lf 1695889)) (node (lf 58827831877675) (lf 8855491114249139077204) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 7010483408616565243930) (lf 7449747535) (lf 7449747535)) (lf 69826572574823)) (node (node (lf 7822230218758660702340) (lf 8264952078723155656732) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132503030833297) (lf 972874284387729456) (lf 132503030833297) (lf 132503030833297)) (node (lf 972894631594852500) (lf 1044928579017981988) (lf 972894631594852500) (lf 972894631594852500)) (lf 2089087)) (node (node (lf 1279039888305635348) (lf 116559775957036) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105015911276715) (lf 8191327221019652587528) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825364418639) (lf 8560262124484747264048) (lf 69825364418639) (lf 69825364418639)) (lf 3244321))) (node (node (node (lf 4630683653) (lf 3440993) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912192706764834) (lf 119860458373196) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 117661570228418) (lf 7453340371076686266388) (lf 117661570228418) (lf 117661570228418)) (lf 108203214782563847118798886)) (node (node (lf 9731940489) (lf 8264916047727113371672) (lf 9731940489) (lf 9731940489)) (node (lf 1053944579064430763) (lf 128657491050586) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 62128917192781) (lf 7674728324857902694426) (lf 62128917192781) (lf 62128917192781)) (lf 1657386792259289136)) (node (node (lf 18143619768329) (lf 112160655638556) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170899) (lf 6272523563778688778248) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068487) (lf 111058056986660) (lf 135804653068487) (lf 135804653068487)) (lf 3227907)) (node (node (lf 6375612447) (lf 139649520484396) (lf 6375612447) (lf 6375612447)) (node (lf 8523341879) (lf 8191020978444014092300) (lf 8523341879) (lf 8523341879)) (node (lf 140202699612367) (lf 7969930296323065118788) (lf 140202699612367) (lf 140202699612367)) (lf 3326251))) (node (node (node (lf 92919001325701) (lf 3441003) (lf 92919001325701) (lf 92919001325701)) (node (lf 1384489) (lf 1785946) (lf 1384489) (lf 1384489)) (node (lf 129206375243971) (lf 909815090625380374) (lf 129206375243971) (lf 129206375243971)) (lf 57731273498665)) (node (node (lf 12013707411) (lf 1245208) (lf 12013707411) (lf 12013707411)) (node (lf 3288719403) (lf 131957099724906) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069898670224) (lf 909815090625413152) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 811091)) (node (node (lf 119307817394313) (lf 94569274638376) (lf 119307817394313) (lf 119307817394313)) (node (lf 4228309031) (lf 6493974564656153624584) (lf 4228309031) (lf 4228309031)) (node (lf 123159866687700) (lf 8191264187117543702566) (lf 123159866687700) (lf 123159866687700)) (lf 3244301)) (node (node (lf 2214830105) (lf 9371900851529957670964) (lf 2214830105) (lf 2214830105)) (node (lf 9371806279240076607646) (lf 720652913575460876) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1585320401457315872) (lf 1044953868188581976) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3522875))) (node (node (node (lf 112710479093893) (lf 3424627) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288670217) (lf 117661435084876) (lf 3288670217) (lf 3288670217)) (node (lf 1495239061920104516) (lf 999903577189629974) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 131957033566376)) (node (node (lf 83418980840616371656237060) (lf 126454038577176) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 855780697969082534) (lf 972862190162477082) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 14698569923) (lf 8191210140623480274976) (lf 14698569923) (lf 14698569923)) (lf 8523800631)) (node (node (lf 120407060603027) (lf 8486466136592473571368) (lf 120407060603027) (lf 120407060603027)) (node (lf 450601) (lf 7674638242969750470664) (lf 450601) (lf 450601)) (node (lf 122060489244826) (lf 972870985383084074) (lf 122060489244826) (lf 122060489244826)) (lf 3277079)) (node (node (lf 8264866511433774596240) (lf 139650191573046) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 15235342531) (lf 7969849200743446724620) (lf 15235342531) (lf 15235342531)) (lf 6913024067) (lf 3293511)))) (node (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 116560715481146) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026937276495052932) (lf 7010483405318030360596) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 15571132642)) (node (node (lf 113261375897744) (lf 3506559) (lf 113261375897744) (lf 113261375897744)) (node (lf 10994736881380184383522) (lf 9372026969911710318676) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 6375989319) (lf 909811792090529818) (lf 6375989319) (lf 6375989319)) (lf 110620845065368920025317422)) (node (node (lf 47830836387863) (lf 9371756723147742019612) (lf 47830836387863) (lf 47830836387863)) (node (lf 8855234388183685070992) (lf 104461457276990) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48934106587207) (lf 936845484885409828) (lf 48934106587207) (lf 48934106587207)) (lf 14093884496544902398014)) (node (node (lf 88521223397525) (lf 112161729380396) (lf 88521223397525) (lf 88521223397525)) (node (lf 1532085) (lf 5682263784414951669772) (lf 1532085) (lf 1532085)) (node (lf 105785658223678075989245982) (lf 1044931877956026416) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3309861))) (node (node (node (lf 13221568645) (lf 3391845) (lf 13221568645) (lf 13221568645)) (node (lf 127004935774371) (lf 1671244) (lf 127004935774371) (lf 127004935774371)) (node (lf 1035945575865442498) (lf 7674755343157132083220) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 135805324288199)) (node (node (lf 10805715081) (lf 8633886957998994522136) (lf 10805715081) (lf 10805715081)) (node (lf 26941055131685) (lf 125359358771296) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901350691461298487312) (lf 7969903251635556663322) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 132506722107568)) (node (node (lf 48929945346057) (lf 117658213859356) (lf 48929945346057) (lf 48929945346057)) (node (lf 12550824099) (lf 666607513118081032) (lf 12550824099) (lf 12550824099)) (node (lf 1108004270019068102) (lf 118754638495780) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3318163)) (node (node (lf 4228112407) (lf 7822257255745224917044) (lf 4228112407) (lf 4228112407)) (node (lf 105015911309487) (lf 765688905285681164) (lf 105015911309487) (lf 105015911309487)) (node (lf 9371954918371161194702) (lf 1044942873072304196) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3211569))) (node (node (node (lf 92368641532036) (lf 3244399) (lf 92368641532036) (lf 92368641532036)) (node (lf 57727112241189) (lf 1835104) (lf 57727112241189) (lf 57727112241189)) (node (lf 129207314800843) (lf 111055640756246) (lf 129207314800843) (lf 129207314800843)) (lf 1621353597059760168)) (node (node (lf 945853788618653843) (lf 9371900836136794882072) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 3154468903) (lf 666609718516678668) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 7453232291282698944544) (lf 6107603027) (lf 6107603027)) (lf 2023635)) (node (node (lf 118757994471560) (lf 8633913988392851816488) (lf 118757994471560) (lf 118757994471560)) (node (lf 7986405415) (lf 765686706262540296) (lf 7986405415) (lf 7986405415)) (node (lf 123159866687640) (lf 7969786166841337839658) (lf 123159866687640) (lf 123159866687640)) (lf 3211535)) (node (node (lf 2214797329) (lf 123157382692916) (lf 2214797329) (lf 2214797329)) (node (lf 401441) (lf 972854491231846412) (lf 401441) (lf 401441)) (lf 123710025179297) (lf 3309887))) (node (node (node (lf 918828891648401540) (lf 3252619) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318121824393) (lf 126457528238156) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912724082829) (lf 909835981346619414) (lf 114912724082829) (lf 114912724082829)) (lf 58830516477995)) (node (node (lf 117108525670547) (lf 139648178307096) (lf 117108525670547) (lf 117108525670547)) (node (lf 26941055115281) (lf 118755510911012) (lf 26941055115281) (lf 26941055115281)) (node (lf 46734814781461) (lf 7969885240535582031904) (lf 46734814781461) (lf 46734814781461)) (lf 17114783975)) (node (node (lf 120409073901723) (lf 8486511172588747358248) (lf 120409073901723) (lf 120409073901723)) (node (lf 335897) (lf 792708308590264328) (lf 335897) (lf 335897)) (node (lf 1826911) (lf 7674701315354766327856) (lf 1826911) (lf 1826911)) (lf 3195163)) (node (node (lf 1008894837687255184) (lf 116560447045686) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1613893) (lf 7674755338759085572108) (lf 1613893) (lf 1613893)) (lf 15369789635) (lf 3342667)))) (node (node (node (node (lf 872488965) (lf 3539291) (lf 872488965) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 9371927876426256826426) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630151012419) (lf 909808493555646484) (lf 56630151012419) (lf 56630151012419)) (lf 1892455)) (node (node (lf 3288473613) (lf 8633778871607937433624) (lf 3288473613) (lf 3288473613)) (node (lf 102815948431523) (lf 125358687682646) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448519) (lf 6494019610548032061466) (lf 14027448519) (lf 14027448519)) (lf 1974385)) (node (node (lf 10256777044238889312274) (lf 100066027552796) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 1466419) (lf 972891876976427088) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 936853181466918948) (lf 52232641372183) (lf 52232641372183)) (lf 17114775742)) (node (node (lf 10805813397) (lf 117659287601196) (lf 10805813397) (lf 10805813397)) (node (lf 1482909) (lf 6272559594774731063308) (lf 1482909) (lf 1482909)) (node (lf 123710025162959) (lf 7674755366246876266558) (lf 123710025162959) (lf 123710025162959)) (lf 3260711))) (node (node (node (lf 882786900221427845) (lf 3539301) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 100617059360931) (lf 131955623329876) (lf 100617059360931) (lf 100617059360931)) (node (lf 58829979639883) (lf 972858890755178516) (lf 58829979639883) (lf 58829979639883)) (lf 1108013067185963206)) (node (node (lf 14027071633) (lf 100065759117336) (lf 14027071633) (lf 14027071633)) (node (lf 1351106279510458404) (lf 139653010145376) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 132506252353743) (lf 7969930273233320935450) (lf 132506252353743) (lf 132506252353743)) (lf 958563)) (node (node (lf 5972893717) (lf 126454307012636) (lf 5972893717) (lf 5972893717)) (node (lf 3557187621) (lf 720650709317632008) (lf 3557187621) (lf 3557187621)) (node (lf 53332287348821) (lf 7010555472807673069606) (lf 53332287348821) (lf 53332287348821)) (lf 3178761)) (node (node (lf 12819112095) (lf 116560312827956) (lf 12819112095) (lf 12819112095)) (node (lf 140200551866527) (lf 7010456379322219577356) (lf 140200551866527) (lf 140200551866527)) (node (lf 9371954918370892693662) (lf 8560262138778398425162) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3522869))) (node (node (node (lf 42334217805837) (lf 3342703) (lf 42334217805837) (lf 42334217805837)) (node (lf 7046766631) (lf 131956831289446) (lf 7046766631) (lf 7046766631)) (node (lf 1053962173398221003) (lf 792726996127137814) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 128108608659625)) (node (node (lf 46731190542357) (lf 9371909843336049639448) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468967) (lf 76974068629516) (lf 7449468967) (lf 7449468967)) (node (lf 6107586627) (lf 7453277327278972731424) (lf 6107586627) (lf 6107586627)) (lf 1728691)) (node (node (lf 32437539397651) (lf 125355600674856) (lf 32437539397651) (lf 32437539397651)) (node (lf 104465887019174) (lf 1044909887320260616) (lf 104465887019174) (lf 104465887019174)) (node (lf 12765696389844703002698) (lf 855777395071238186) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3326223)) (node (node (lf 88521357631641) (lf 9371999930721760002100) (lf 88521357631641) (lf 88521357631641)) (node (lf 5033730115) (lf 7453250294686092181516) (lf 5033730115) (lf 5033730115)) (lf 123709958062240) (lf 3522881))) (node (node (node (lf 385041) (lf 3375485) (lf 385041) (lf 385041)) (node (lf 96768366002312) (lf 117661971955796) (lf 96768366002312) (lf 96768366002312)) (node (lf 936861435992506508) (lf 1044946171204288534) (lf 936861435992506508) (lf 936861435992506508)) (lf 129207851638955)) (node (node (lf 99516071190661) (lf 92369446043676) (lf 99516071190661) (lf 99516071190661)) (node (lf 7583703081) (lf 972868787232243750) (lf 7583703081) (lf 7583703081)) (node (lf 12544308434414017740820) (lf 972865487824945184) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16577781943)) (node (node (lf 981886983952629915) (lf 128654135607336) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 32439015923739) (lf 882780301137838088) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690001999) (lf 7453367408067613327408) (lf 53332690001999) (lf 53332690001999)) (lf 3375389)) (node (node (lf 2886000675) (lf 8634103147273783115830) (lf 2886000675) (lf 2886000675)) (node (lf 55531042021381) (lf 936825695689637900) (lf 55531042021381) (lf 55531042021381)) (lf 15504007331) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p34774 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6cc16e8f3307a22db46338be7026a026c76f4eed814a3bb2799c2591e653cf66a28d7516f231ac16880a504b604d479dc1b11e730d5476f4f3785ba06cc1be8e57076a1e7443b87d29e6b0f44799c25d16d93cc61a7835118b93b1664d8ca91692328c62382dd04b60d640528135036e3b7a3fbc7d90fed1dd643d87748f43003476287a09e5f031c093811a9e5b07147914f2b819a006a758ceb1053137ee01b8dfa8eb702dc02a40898eb60222794c0c11e4f127c04b4f2589b237ca791c0c11e3f128404b4e819d0201923acc27d00ad1d5604487550eb221ec43b873f0eda010c78f811a9e431a9425a4f1f849e0d2c1224f1d8fce1cfa78dc7391dfd3c661f08ef29e2f000c0214e859d0a022278ac2d71cad3c4e3f487f390fa1fca788c2e3012d3c3e044875510f61cfc02380031ddd0c3e18780968b2f1c442cb4e8781123a1c08e4f0d808a00142114f0b85ca025a784c1b301960d647554f078532001c0b24f058d16299a781c01f00c93c063a187a89dff12241f084249df73bec0444efd8ffe12d277dc7591df31d0c023475f8ebe022277bc71107693bd6097811c9de719d42224ef18eaa0222777ce5b04593bb609a8ede9dbb3b74044486d910621b43694eeb8d620c6a774c2550046010a773c12f0146096c1688ede9dcb00940224ee381160244388869b1dc31a7c18d4edf9d1e20a43d0822b000e000c7364e8f8e8e1dc47474e859d0a08c276ec75b0fab216c3ea4edb856a0c4a76cc0cb03620df41ac81651da63b5e74487789ce300340448e710e553b5641487ac8fcb21dc3f247f18fb21fc2740ce8101111d5e3ab80889c17022425c8e0b0ea93b4e065811a9da30df41484ecf89b215e42b04ecd83863b2e17383ca9d93070c1b447c79122220c3e34ec79d121e3a499c85b0f55234e3d688290ea11cde39b8804913f227c06e80e11265227e46980e5113d3b1641487349d870b941224ec19122205e44188169d7f3a243d4475d8eba022275ec23906c11f1611e83608e7b1cf43e247178dda160438b4e97806602bc74b4ebb86520ecc1c14e7f816239fa75cc9a10b12267a75bc03500b1269e05789a69d6b022c7294eb385263ac60448e710f4d1e9643d87a49d5f07fc31682329d5b21dc3ce474390ee1d0a755c0891d0e048a754c88f0f891ede3d387b706051d3643e874c8f6b1ed41814ded8da61c346f6886a9d4f1c5c446c70d1bda2232752cddf1069399e3698e6710693a8e0ff8e9b05261e6c750c87d0f4d3a16742879c9d031d5443d874a934f00cc03947998d1a269a39cc7f10e6f022439c875e8e531e643d087290e6e1cfc3f78e808fd71d64044473181121d543ac87290e621cfc3f58e819d02011a74fc8770fd53a763d088290fdd3a6e0ff822c9d3306740f64e97824a015274ac3e10a3e10a2749c1351ca9389601a8e249d230294137813501121d543ac87290e621cfc3b68e8f8086000408d47b790fa1eda746c49d012d3a2e74380889d073a0c0444e8990ee1db2743c76d1d0b21dc3ac4e838eb6388408d47b98e6e1ee2740c005084939fe0ce8e529cfb21ec3b44e7b8046028c0978e558086022472a873e9cf3216c3bd4e699cd21e6273bc1b1023539d643d87989ce721f43bb47e790f61f9a738c87d0ead1e2e3c581dc8e5b032c04487550eae1d64394872d0e621e2c3bb876d03ba059c2bc811c9cdf1dbc42d879e9cdb046c0218e6b8ed239a643d873e8ec721f43b14e67911e21aa732c1fd1cc70d0c016821c9cc31cdc3d04e5f85da0d9272ec891109b220c4264e5b8f42022439b875c9cb30bac1574e5783fe08aa3dac0890f6a395643d87549ca700e403948678d561cee39d88669c0300dc70043c9895211f21e3c3c901220f1a728c203040a1b82727c06b090939360b0818e9c93071c1e580950b7d1f6e38685d11c92220239ec73d0fb520be2e786e509aa20bc40484fc9c971bbc38b4e49910620b2723c4e10a92391607e850c9c871c1438b486f90de1b4a720c4c50d7138fe3c1880990f2202240ac815111e1dfa71ec81d10661f3271dc88f102938e605e83129c6f38d437047bb90f21eea71ac015002e1812719c2eb05550ab617482ac9c63102423e44d188a211f2264c4c9011e1342717c00f002e104a716c52d01ad38261f58e089c57128c1f584629c531e6443d87b49c4f10c437e842e9c4b02dc0a480549c471fb4710c85b0edd387e2518637886218cc31b86e09c3b070470886f90b79184e37186131c371c3441c8879110914ce37e8533094610c270cc4a3085d385e2528462904302fc4104e1581a213ca709c6d50db614d2708c1c10b71383e05b8821829e01520fbc48d096e16543ff887b104107c60fb808b03e1383605e83189c1721ec3ff4e098946116a29cc5390dae14ca703c5350a661bf47024df987ca37e2702c49f0b770f8c21845b78b76024c2db4e03893e133a700c0bb00ad37fe0e085d9094216f26fec49f086137ee05d80549bf311d46fbc49d08b537d624f842e9be71c2421e8df18abe37be38688151bdb223c43f4deb84020aaa41bc883106d37a615f8de78e1a1ec443488869bcb1b7c36b8de3847a0d926f0c709087a15926efc88f1119377627284e70035376e17d86ae9bb31c2c19483a70701375e10082e904993756384857909b2157a6e9c2fb057d) (ReplayFast.packedGroup 6 0x1df605282cf056e3d22006cf07001a3d9c0ff82cf0efa3d527b3c00d024a3d9c6ba8b509ef707fc16782b71ea93de674e87a89eef2df41e34f67825206fc00681251eee39ec7b34f7781623dd60928f569eab0a4c3d48ead06e208aa006cf07001a3d5404f8f709edf1a645c54b819eb631e25bec6f90e3900367838f551ed207fc1678f6f16660ae443782930c3e1ea476a8e89168606c4065811d0eba14542108487170210dc1ed83e3001a00ac5be4f738fbe1c327b7ce251ee20ae47b74f719eb62eea7b7c1ff059e0a4c76a87511eb6302c5dd8f6d804e062c0304f559e0e04a47aa8f69037e02c40ce81ed02923dae7ad8b429eab3c1c7aa8f688f6f0b3c3db82929ed33d6c6274f559eaa3d9e59c8ef116b93d960d080729eab3d547b1c2b51ec306844d34c779bfa31da7afce1b0c213d766058f5b86aa3d6678a8e6f1ced3d567aa8f069eaf00cc02a4f5583fe0b3c14987a91d5a08ac1aa8c0b1de2315a7a9ce3b0abd3d461a5837b07893d3e1f184149e9307f40118f0185263c040214f079e0e3d227a6c02903fa018446982929e930f5c66b4f35856a06144d34f07859e3c1c5ed82b9013e3d2479a824f1dba30940c5802700c21d2c3d2829505253d2e73b836d01d13d265ed8d0505720b3c01481fd05261ea47448795043a0dd479fc36b1e7b39dc62e4f3584de2d8a797c3e907ce1b8278dc125069606fc62e81b11cee38840448487012e0f046a9849b091e353c6a585d91e7d3c5e0218e6b1ced3c1e7838b6304de3c1c5b18129037e341405282cf00460adc0fe8ef1052630943d48e7b0e8604940214f098df2168438e4f079e0e098c6824f07825206fc72b8c251de2341277ac70f0d32354a778c2cf056e3b9e0168ee383fa0d0c149821d0f2a1ea276fc88d0e253b7605b8149006a014a769c18b06cd3aee44288310b993a9e2378ea38ffa221274ecead1e293a560978e769cf706743d3436781921dda1afc35f0db20d9a725ce9d0849161e0dd85869c3f126c771472d836a1cb2447c7051d4d222e01a80549113124478d4887835639ea299c5330a69220e1f58e1e8eef0b643bb45978936165a440c2dd1e1121f62498e9490f706ac797487983563bd243bc48b084921be16b8ea290d31c2c75d485f8e0a392a33ec7070cf919ee383867a8cf31c1c33c45638e12158a2afc7090abd1846371861090bb12bc23743458dce0d12280c6e50a0113fe37284fe89fb1b9427e47138e0a1c4a1c0c70b0701159638485648ac31c242b043878e160e1a1c2c70b07090e0e385838289f71b9427d47158e0a1c5238cc7050e311836371860c8c1f1b8c307485b90f221ba421c8791085204643c8810907321e441c4853910622023c0c8830f011cbe43b872e908b21dc422479590ee1e523b2c8770ec920ce43d8ef08e4f21ec39347e190f6214a3efc7e10fbd1f3e3f087ce8f7f1f843df47b38fc21eca3c4c7e10f1120c64198830903b20cc40e48139066204a405c83310151ff641987fc8f0f20cc3c3485190d221423fdc8690ff520ee434883a8e6b223c39a484b911e212a3ecc7d910bd21263ec884890571f6441548058fb22012414c82910b9211e41488468f8720a43e1479790521e5a412c85b10491f0642d87c08f23216c3c8472b90fa1caa3c9c87d0f251c36445870c910b2224386488191021c3243fc87f0e1921d6443870c90e7221438646d390ea1b4a438c8730da521ae43886d28e6b21ac369400d8e6a0032399c73300191cbe397800c8e571cac00647278e4e003273bc0cb1ced1ec60d487b09d9f02bc01980529d1f1c2476747178e0a1c5a701c0bb1c0538661f58e189c1f00dc7074e57833a05243d34d75806602bc02a49338de637b23e8cb3903162cca3d8c0c9030e05923d6c60100351eae43487b08f4f02c40f6479d8f3a06240c38ba88f3b2f2c0c58c188efb0ae415b8bd48eef06cc1be876f926605923b6c7910f1a216c43e87ab0eee3c1a094c1290eda35146ba8ca91ab631ac3b783d719d11dbe0ff80cb03620b443b78bed05720a4c3d488770f3a0d54747476f83fe0b441aa82591cae1e7c42d879d0ede21dc08d87a902560a4c61782b51cfd1db61e88ca31a82355463381b306fa032c16e81ff06b20a647a087a90f4e1eb443b887d10521db43e8877d0ef6048c1da8165024a073c2c4818519be361405b81c103d93b167128c249d1f096472b477b83660d64769412982523cf46544769802e10c2094cec51dbe350469e8b631936317479881288b170a6414ac1fd1a0904a606581b3014a0df4169812902d205940c285871a9e0a540978cd70162162a14ac1b3014a0df41698ed30ed21dbc43d885b0e7e1dec3d582f505291dee74788290f5a3c5c14c458b824a04dc0f78d4c8b0f161c75581230b161dc43eb83b48b0f16242c38edd076904a63bc877b10ee216c3b687ab1da60a540978129056a335c73f8c249dbf3b1479882dd1e6a2d246518ca1188e029412d81ff036e3b9c72b8edf19221e74094887718221ea47a3ce7f1e870ad41494f3585ba3d0c1be81ff05321ea443b879d1e6a395a7a1cf431aa907be0e085d703dd3d162eb81f09e870b740d98c6116d23bb612d8eec9e8305a4499c93305313cfe2de85bf1e6713a42b9493392661dea762cec51e7a3cc479983d11a811f5e41487d69e67)) (q (ReplayFast.packedGroup 6 0x1d34030828d02ca032c62e4ca3801a34f401580ed17b6087c64d8b6315f6026c6a04afb8136007c0c281890316335c61280bd037e07cc0f6814b1a9a31740d880cb008a1cfc3a18e7d023a146c6a785d91aa6352c24782db0fd5087e0158b6301da2f6c04d801f1a7a326c6a2821f052e1cfc022421f993634f40158b6301da2f6c04d801f008a062466b8d4503660df416c809b0e7e1dd43d288330532001c0b4855b043d162e2ec81f2843f121c6a9848f0936352c6a785d91bfe387438f40ed80562d8c07682691a0903b6006802b16c6326c69e80ed19ae028c10f858b1a8a0b9c57d80231a092bee05181a900861cfc3a28e7d0eea1e440ee8c5d019621e474a816502ce15e41a5837b1a9e1de60e383c48b170a5c39f80430002000c3bb429786fa0b643ba87a50442001c14c421f816606140c38c2500720b2403940ed801a02cc0158b631a7a326c14b8d4505ce3414011821f00fe029c6a580ed033a309477182b506260c64358828481db008c0fe80490e7e03b43d28f47184908861be81b302c9087e0df802303fa162c62e40ed8e821e4c3b1873f01920d0c393821d044203b415a83fb043d162e0218f170e7e0d2c3d283c506f6328c14c429796c6341401182d906fa162c14ac7a90e86012210fc0730076351a015c00d1a7a00ac10f8bdb19360a5466b81891a0a02746518f4c852b2f6c12780b91a7a3b7461280c9004e062c14a8d4505ce06fc189831b056a1a7c62e81b1052e1d3c3bc885700c2059403f808106f63bd41e5429781921d947448f4a852b0a54769421f8056093c00680b90066015a015cc9b1a7a087c66b802b17b6341404e818903fa00a415d80610e9e3a243ca8f3f043900ae0068c9b1a7a087c66b83d31a8a06a46158d0503fa00ac03f80810156352c3c68d4f052e2bec0a68c5d1a9a032c28d811d0ed63a8414982b515fb068c4d34afb9a0a07f401982e70172326c61280c9005a0d0c73d8ee30ece0ad43cb8077044211ec6a3860b06321ac46a84297830a061c4d38c25056a053462e82971a991e3617381c71e4500ae6828ca31d2e0b9c0d480b903fa1e34612814d18ba35340658d551d8e121c015478d83522bf457d80c91cf61d843b18e7d0eea1e340b381dd10fe38ec6ea811d18b93a5e17381a9017206140c389a7184a0ad4682814d03fa31746a680cb19463a5a14bc0cb0352146c2e3811d0ed61dcc750882b052e05842c84e9785261ea47508e890eae0474243851b005700ac04b4d558352032c39680890ede353c710837b038e3c0473b4c67817201525b6c3dd0845087e0068d3d19362db46338bdb043e052462e8c251aaa01fc6828d7f804e3ea26aac18b0196341401382bb1f2d35067a68d04843f06fc17380b903da34140c281fd00520aec6a0807f01423b8c1498d4b184a1ea46fd8edd0f2a351c13e821f0c1635426a0c2bb005207f4030874f0e963a243d2829706f60f141a58f3c98cf0b9c05c8c2b02923094633807f1a0a34560168cdf9ec63b8a633cc6719470b6c6a94c67993631740d881bf012e121c78d875d078a3b541bd858a985702e47ab4b6d9a7a326c6a28b6d17b634140fe8ed31d892db669e8c9b1a8a00346828b6d184a2f9e1648e7e96db07f416c80c9005a1ddc79a8ee28057071c6a7400d801a328c6bf802b16da04d4633402b9a8234540928d4117ce02640158cdf0276222c615402b824a355416b8e9700552f9e6aa8e9717ce3e9c66f813118cd3e9e6a082d71f4e04943ad4fad90663eae39f804a9b0300840244d7f801a35046bf8d1584a634526bfc00d1aaa35046518f5b18cd00ae5f380a11b0237ec6bf802b1c4a30ac68a8fa985763b8a7d3c035185634547d0c18b1e9939ee016834301d100360068e7b1f423e965b4813518c13e8e79784169f433c1c66d813118c13c1e630812b1c4a309a74ccf8d070139ee783800d04b232841688e7b18c239dc3b88e611d313e7e00584249f3b0f8c2174f9b86d603a27ccc5f50d0d3e5e1a1806101d21d943a74ef186aa39dc74ece6f04613a6611581fb1a1539ee1aa8c60801b3c1c0ff82d1001a0ae414987a91d5a3a6412c877d9e2a04a61aa8c46801b3c1c0948e99178209643be81251cf600340a08d75169139ee09281bf016239ec608813d1eae2d223bec3d70ef9395e3d483551d391df674c8bc119223c1c12c81291cae2d243be8c969caf06fc72b8c1104b23bc464b4f959b82126c6de4f939d123e461aa8e769e9b0aec7a64bf586460e02334c69f0cd1108609781ff00861cfc73e8e7510661c9c43c8e9b090e0f6c28a842117e93c1e64d8f071a793e3e24f84ca9f1b3aa443f4f8b87c6149c2174f89803210527c1cf83009500360068c909d8f171c28d81dd1d8e04727c3c51f02453bf64198efc9daf1f3c3694e9987ae3a622bdc57f0af6047476b81669e030d2c1e24e999e0e0964006ce99001a3c047834f859efa1cfc021801f1ee13c0605281ff059e3c047bf82b9003e0a4c77c87a89e0302940ff82cf1e013e0e39f8f7d83fe3df2780cf710572007c7804f7f826a2eea5fac61f086e2fd274cc00d1d323dfc7c0c135189d3dfe74c8f691e0d3df673a87a51ef708ac7a882989ecf1ea43a1804a9eab145430f84369d3300347838129037e02c47aa81251d3204f47bd8c1e9eab1df47a4cf5b18ad) (ReplayFast.packedGroup 6 0x7fc6a34bd59d7e0a6243dc87b03fe34ac5fd487b830a3d2c5ea887a9a5b07fc5bc8d2b86fa0d3c7bc829897ab3d245ea8f71005a269c15a8ee2997b313c0c38c0a97f730bc0c38ce897ab2de45a18b8b86b23d6243dcf3f16711e2e0fd8ee91cd208aa0d1c1a300561df43c58ca08f230b244d3478b9a1607ec63083551f221dc4730822b05be35aa3bec2531a150a5e6ad802b069e328468582dd03f608ac3cf8e210ef63182146c0c91cf5068e015800d051a068c14b44ab81823baa210cf8d0705068e12e81a31f5639d43be41a384ba068c0d382e705ae3e0a0d1c25d03450c5e2478bfa8347068c21081ff05ae3d9c14983171e9110860d182e705ae06fc7c2431785ae008c15d8bbb1796032c21041a3862e097416b878b0e7e07fc3d28293056a0a641bd8e751cfa3c541a58791034612ac7ae41a385ce068c1e247919e76313a0d1c1a31d691e2e12e804a862f0b9c16b81bf0f161cfc7be8255062d1e2e1738ee91e920c5e05982d703fe093c1308313063634b415a86b10526349c18b8d2e852f0a3414b802b0f1632a412e8bc1003e010c39f8e751aa11e2e654821119520b5c0ff825d069e3c543cd8e611d421d1c1498043056a008473f8c108edb1be42d08720852f0a34015825d052d1d8e5ea8ed3183d1d065dd8ed318150a5e1468297005512ae0648021030e010c39f87411cea1d8c7cd8f14852f0b5c0ff829718d60df414c87a90e863ba462b429785ae3cea146c02b001a0a3414b8b49188e15ec255472d893632f22bfc355023515ee1298c96895702e416b81ff0956069c042857b05ce1e6c3d18ea10fb20a64149837b056a0f2c18c870f0d3e1a6465e44ab81720b9c16b872d0eda32441aa8f150f3e398471087910eba04840ee857f1972071c255476d81720b9c0df84aa8e5b02e40c2872d17821e2c0df8c91031a304401a876c8f1702e417384aa8edb0d5443d8c968e5b0b5c0ff89a7056a395c149457b86aa3c5214bc297011602e405980bd01822ccc5a88b8303122d0c0d482e705ae07fc065876f06f60f141a58e771c4202242478b8a862f3a842478756852f0a5c18b8b42833f067c0f6431785ce0b5c0ff81b11f223d6c12f876b1c42093c5c48ea101120a4c15a83170d622e2c2478b82852f0a5c7a182d70eda3b1c7a68edb038e315c06582d7199e34ac7c8872d0af639f43c54edb9e860b5c7638f4d1e92093c3b682e705ae07fc04b84871db53db62fa86149d8f01740c4879d189e00d47634f4385ce0b5c0ff8f43049e3b7418982b505261ea476a8e890ea23db47aecf9118153d0e0df82d718fa3d3420f8c5698fb06140c581ed02923d7214bc29718f93b6e3ae8ed51d673b6c1494c7d98fa3dc46a0c25317a931f63b68c7d1a82320477382e705ae3acc0e38f430e5a032c2bd81dd1f261e3a7a1c2531a553b9e1298cce9d670b5c04b84871f261faa6a0c2d703fe03b415a82930f523a247c88c8184a6315a63ec76d05ce0b5c0ff8f5b095631f43f5875d1d5a3b544148f1505320a4c1a5837b056a0f1c18c870f0d3e1a646404c7d838e31f424d8c8099670b2418c44ab812e121c255476d835206c4627474b87360f2a255c2d703fe1fac3ae8ead1daa3dea14bc1bf05ce0b5c14b8185083e2eec0ce8c0b18ae03241298e7b1efa1d8220fc1bf05ce0b5c0ff81b101961dbc1bd83c506963d6420f8e76852f06fc17382d703da052414b8bbb1816269c62b82b504a63b9a14bc2d703fe06c414b8f711f22107e127876b06263a847a14297934e025c15a84871d650a3601582d703fe003420f80b9016602f40608b4916f22d44599828d17060df40c4876d0ede0a6414b81dd00023a843a587570956018a20fc02b1a8232a420f8b4890f70b5c0ff82bb05261ea47568ec51e29107e20f821187a63242074c2d703fe21ec01680c70ed61dc43b18ea11cc203a414982111e29107e659841f1f2f311c1a7819d182206140db80c702361dac3b18e7b192d32ce77a841f9782311c16b81ff06b206dc20f8c111dba093c78a8c970f360aec7508292883f0b5c0ff8027018e046c3b587711c421cac730808907b608cc243841f0c3e10c46594ef585ae07fc4d38c97056a094c149834f1ef135060158d411dea3cf416b8f4d1e02347279ec2d703fe0624674837d05321ea4744877b189d3bd67a58ef505ae3d3468e82d703fe0df47698ed905321ea47568f3c9e970b5c0ff818b1a8e3cfe79f8c2f1dba093c7a3cf5b18d53cfe16b81ff06fa0a643d48e891d5a1dec79ecc0b1dba093c6a7cf311e2935060158d4f1a823bd479e8bed07a62f2a79ec02b1e0200cc79acec718d53c0676c8f009e370f4c60c4f0187a6313a6a0cd4f0056350477acb791db22d0a6a0cd4f005635045f68ed9177535060d08d409d8f3d6c762c24f00ad3a5e7448ca29c3b07fc3bb8ed90192302a6aacb7907a62d426a9c1ff05ae0a4c3d48ead049e35461a78f149a9f061401582d703fe35046a3cb7906fa0a643d48e890ef62d0a6a0c02b05ae07fc57d82d703fe269c15a82930f523a247568ca30ef63cc462b82531e29328e7c88c6a95f72fb41be82990f523a243bd8bba851b06cc0d48ce8843f3a243bd40ed830a269c0398b510072061c59c402b801a326c69e802b16c603b45ed821f15f6026c00f8ca30106011439f87410eea))) (q (q (ReplayFast.packedGroup 6 0x302a015c021005608742c3cb5102622d0a2bdcb5102762ce210ec00d0172009c0108125111608721b3c2d71a8d087610e8c910276304210ec0b905ae3dd43ce82111e9a307c09d8cce84232ea409d8bca8057009c0108125001a02f401582111c4a2d2410e819e851b0b9c18c421d85ae07fc0d381bf03822de45a18b8706fa032c1ac85871e81084605e81ff024a08445a48b39043a06141b381bf03ea176c09f8b84843b02f4092828d06ad08461088c110256311a108c125017a08440c2821d05ce06fc3a581f50bb20e6c26fc3c5083f1bec38e421d85ae07fc092821d00663b3c410824f01d203243bb813f1b41084605e81ed037e3d5c10e402b801a02f401381ff004204941088e2516922e0c015819e86af0b5c1bb8d2c852f16842ee42118042084459c812b16850a5605e81ec8423009c16b8211005b304464b802d04a63b8c6bf82b51ec22f02108c00d0042009c05e82950422087417383a11c1a0c4c13e86b2842300341088020852b049405e8211043a0a360df81ec843b0b5c6a88d2f043a2fb47d08d1c843b07fc1298762842302f47ba41a3849e3aca015c1a7037e07045bc802b170d03b605e82d7170630dc693802d04a604fc7718d7f1b760ad45fb8e0f006603b2030c3ef07da1b82013c021004e2d8c09a8c5c8057123403340278042049400680b90056009c66b809d1eae2f6a013c00d0042049401380611849009e015800d0042049468281fd0172326c0138bdb01423b4c6a58d45037e07d42ed813f1a9900ae0068021024a02e4445802a83430e7c085406785b20df475840618172222a015c00d00423414612802d193607f40138bdb0576062c030874f0f2a0d0c1bb821c804f04946154021801a00ac0d1809900fe009c0338b690146029c04d8cdb1aca2f7c5f38d0b184e00840fd825503420b9c0df8f291ac608446b486b11965084631480491cd208b20d0c25503f6309c0108d5b069e08441154067804e068c03e807f005600340338cdb034202743a08bde8343336c6508b011606309c06481871a1607ec016828d0ec21dd473a87270f62059c26f825303f608ac11685ef06520d3c1ab8ed70701019e712802b0346009c0338bdf0efa328403e807f001a309c0c581a105ce06fc68580c903f60a343b087751cea05947a8822a8343009c14b40679c4a00ac013877d1942309c685802d068606840fd89a718c20ad40338f9081db11f403b4067843a1e5c3b84027834601fc015800d004e028c04d806719222f040768be7182103b612e8021052a0b9c0df80ec852b32a4010834f1e2a084673087470091019e0d18027013600ac033825d1ee104a612e8f1481db3df439f804880cf068c01380a300560034033825d17ce3da2033c1a3004e00ac006806704ba028c7b482e700fe06fc7be873f1b02307c011804881d73cbc2094067804e00ac12e81a3004e01fc033802a81d307fc6958c2e80cf019c0108f4703fe0df414a829880cf30bc5c58c0a804f068c03e802b001a009c5a4806719520b9c0748bc10142027465a8c9101da03ac7128c1081db093c12f84ab197503ae09480ea81d31d04019807f182203b43a88c91192e3044016807f1dc60ad44d38185188e0d5407440ed992e00b41298cde80cf03b40338bc1013a324476e8c970576354a076c07d18220d3c2bd80eb9e2a1e7c7108c47018e046a033c2111f2e3bd2013c1a30056003407682e7004e1d940338b3301422e0c20f80270eca3dac033c067049e3b74075406780ce02640df8149033d1e46270850a8ecb009c3a087908ea30264762474185922bf2013c2e703fe01f403f8741004e2ce43e88b330192028404e876f17062d441bd81bf078a0f2c1a5870f10f63ab478a841f849e097c2558b88804f009c075806687f32f2c6bf8cce81d73b9c04e8d4080cf3dc404e8f68804f0b9c0ff807f01322d741278313056a0a4c3d48ed50eca3a243a88f5d01922e04050818b004e107c075872f00ce31e41fc8e0118e12e067c88bba96bb06fc03f80991ee231f420f8c0b1afe315a3a0c7410f2121ee040807f01321ea442b8293056a0c6434f8f6e8f232d741298f6a8e8302640198ec50e8200cc0ff807f01323da40558b811e921e4402b827d1eb6302c63f828d019200b43b08e750e4e3a6c1ed861f0c5231da3c8cf5b19791d060d0879081db068c01580ed10f61d047808d6a8e8321ec07687410056068c6aa803901323c0479a487b8e8200ac0d1807f10f52bee1b988b490f7036443d40ed8e82036401581a300fe21ec79e80ed03a62f2a076c02b03461d040ff807f0132036443d80ed056a0a4c3d48e89194607fc14987a91d5a036443d8f3d030a2bec6a7487b9e7e2fea3a0c02b03fe068c03f809910f60d9c3a08e1d1cae30bc67480c90156367c68e8253006607fc0168ee31cf60ad43b080771cea1c9c23d8e9b07b6366430f8dfd07ba367272bc1ff0eee032478d4e1d990203243bb8d6b97da02746744c81983202745d44741805607fc0d1807f10f60d9c64087409aa3351c6178bed1afe34726a3c1ff1a551d063a08c6b1eb6094c68e4c8183fe387474b87a91ec60a4a1b3cb7906ce2ce23a0c1ff1db21d0243dc87b190234bc0c38ee69a5f094c60f4c8190f606147a58afb83fe2fec57d81ff134e0ad414987a91d12328c3bd8c8097f7) (ReplayFast.packedGroup 6 0x143407b80f503d93a8e2be855e90bb3a8c42e4f318d1617b433c4f1b8a9a302a789c03b00f53c1e04d801f1d013c062f68dec9deb1bdc38f4eeb8dca0ca41d98bc89dcf17a43718dec9dc712bc75d4edd997a173a76dc4e10b423b6637c85349da7377c38a487190e23b3e40584fa9d8f151c5e04ec590521d720c9c1930e193afe2f5860e9d6710f42af4d5b89ae13f2630c28f087a31846ad4d3d8e162dda630cc6106b234f2758c5eb051e10f433e4e9989c2152428646a990ea1cec35447cb90a21f2a74bc86710e93a2e43a883b0c1939ee428867a8e9f12443a74e698be61b8272bc7b70cf5366644687149acb21d439d86ac906f152c41b4bc98e1635925dfcbc9177d323e618818b17dd2f266cc8c1703162f225dfcbbf191d38760b084209b3f15f42b0489390b6224a6cec4d716f1303e5bb84fa906f16842ef46c9906e214c364860e977f303c0c68bbe9b33061c0c48ba29b03062c5e64d7f85d208041234d6b89c2142c29a8537094e16ea6b4c7050d22214c4488d2c9acb0a3c74c4d63840e08243704d55902e20b42e74d53859e1d7260fcc1f074201d2222c49107c210a478984449aa3175c2df4d4f892a0f8431684289a9718b42134d4781963a1a6a2c137024135062e285949a5f070c1c9817a9a5b1bac38a4d2b817a06fc04b4d27817a34760e080969a2b1ac424f84cc9a1706fc6674d05802e326c6ee810a99d317ac3084cdf88d2119c5d2435786ae108a66dcbad026e2e525ffcec10ac12fde05f80b117551cb6245872d084d0c5e18b8bff092a2fda010c67500410c5e244831699af1f643d74ccf85ce0f1265ec831110932e633a8698996b0bac04b4cb38d0638aa656c0c701962e5a654c0d30305328e0fe82bb052132862d083c6993717f464bc6ff0dc1324616781fd056e0a4a640c4990c4a109263fc095011e31f61238c798022015a63bc52718e3129c21a441b8946106a637c1ab1d160482635c1c307260bac1e2431d872638ca18ac31d011a0c5262ec5e90c1d315e26a853f09f9311626a8c44989f1c5c625c5cf188f20c444b4c458a7e1c5c27e8809112530be274856e822703340bd410d8226003c0864c2b8d1a1c523c0c7811059309e271850a88370fac21844118822004c20d4c2590ea1cec3574c1f816a01da60cc6d50c2d304636e861a9817138c2864bfb89c614425f6c3ad07092f9e380853a97bf0cac5c1450f89c2143a5edc87510a219f25e5c6db0c2d2f06270850c97770cac1a44b8b88a215ca5c4c4090c352e1e26085e497071c041b14b818aee15ba5bdc53d0bb92de627e8b77901622125b5c5f50d012da6228856c96c71e1c4424b5d905a17325a8c7010a9214d25a4c5f90035064e3c481929687206440484fc96730bac1e54105820a1442599c5f90bee006a581c4a90b990c3e271856c83d30c1c18741e183d2078404b4b018a9a0a5257ec1cb0bc10b0617d82c090f703940c947d18dae070c39047b790a221d23d8cea90efd1eb6331879d8bea185a3cbc87f06463aa41c3479586460e1a3bec1d5032108461088f3106aa35123bbc5eb0cf91dd626b85648edf1be439247658162025a3b1c03b00e91d8622f846307ca12123a8c76103621d423b0c761188a06e46564761836e06cc0dd8c4a8b1702fc2c54751836a06cc637474f87c21d2e212872d9e3a011a1b3c36716d60b845bb4587838202fc78f457b8a3e21f4711812287f317ec340436785aa0b4c5bd43579e3a011210ec03300e908467988c6a833f16a40cec4e90ad9065e2dc813b8df21c7a076c351023503a605c80370eb100b627485990ad900ae06681bd032e05ea013c17b02fe03542b64021856e07f43db400d801a00840138fa5024a02e47838cdb0276222c61340278042003401580270146026c7c0821d17ce3dfa013c02d0056009c01080e90b0e00ac04c8021024a222a074c2d70af60264092805b00aa093c0198c81042202741fc402d805a03a47128b4881d303b4016c02705ae03a40168b4881d300ac04c8027004203a439681250bb606740df81f4833b0b5c0928357104200cc02d824f1aa103a6015802101d202ac0988c7881d300ac04c8021024a03a40ce888b16a1067607480ed805602640138021024a067c3a740e9833a00840748c4f02563062074c02b00fa026401382d703fe0084092800d01da028407482e70ea206fc0f683670e951d465a18c0b17763b3c62b824f1a290d9e09281f50bae07b40c280cb0ede0dec26f40e986ae03a46358c5704a60d9a074c0e902562ea2074c2d7024a3b3c127812b01d10676015802700421cb40ce8c4f027233e20cec099024a1d3c0df81ed033a1d4409c8dbb01422fe23a8cc7901422eea3a7ce2506ad1cb63968c39025631ea396c13f0272302a0d1c5150b2900ae0d1802b0e5a0082031c01f0312018a3a0c6030f591cb60a08f80834700ac0138021024a003405e87410e9e32d40d181f50bb6051c65b41a3817a02440df81c11952311c65c872d03451d3e09e8c11017a04943a7819f19511d3e05e82d7024a1d3c0fa825d028e0d3c78a8cb71cc2175c65c848d03761d723a7c0bd0122070465c848d188e068e16b81ff036e0d643ae8e611daa068c78a4741801a0084013802b043a02f40928741033f06fc0cf47418e8204d4635474184ba0d9a10ec135027a)) (q (ReplayFast.packedGroup 6 0x432e25485dca1930dac4f950c782b630ba862c5f30cba185a861c49d0d711ef627881790add1b2e3de87bf10161c3436584fe905f160441750c196ee140285fc0e516f142f61fe8fa4a1770cc464d50b98b023b7285bc3eb0946117285ac9d920922772859c36b13ed42c61b98978a15f0dac48f50ad86d627ea4a8c95106de26ca855c91513a607542be8edca1531c1c2f590a79c36183a7aec7070bd63d72852ca271282058455750a38df21b82850c6b9061a19aa84fc49d0bb942763328280a13715e476e50998dda1624447509788c61274242503380360424819509586ea23b2849c0f501ad42463628e429e57142c28683e51e5504162058104a11f213c41c8f48a11b1b8c4ec508b8056177a71ece3d070d42260e183ca96bb205c5ae508786e62602842c37511ed420e275801a89f7140427d834309ed077e0ef8096a10308f4321507f87e6118a817c3bb0df61c92360c80b10791afe81786bf0d8219f440d8564a05f21fc5ed8e3b205d41f637b8648a0f71b4427e507995a22abc3828dee9ed33da4231507796c6065283ac5e90c9a3a2a839cb7709fd37be6f7906a951f1bac3478712950f2a1c547507187720d8a837c57d1ba123ce1ba88f2950f1a3c543506d85ba3ce2544c68d0d222a22451c0e501c2228a835c4d71d4541a670a86e0a0cf006c19c906589da1b82831c0ad1df941861b9897ea0bf3dcc1ec4a8d8d162a3282ec3ad1445313e2c0853f075a0754627505b885e192282cc36b140122561b58a048e2b214444a8714a0af103430d505590b6213a829c6e5139941463478d2ca09f06f40f6504d837a025a465c40d090904fe09f88ca97b71c1c5ed504b83aa174a824c6e32081411e0ea818e982f080417482b2982b30541e88c16a08b14fc5225043837a07ca820c7070bd62f6a3cbc70b0f2d064e37280e5032540fe382870713bd019e0d980669e1b029c7864f3984ba3ce26a0c48d1a811cb6053872c9ad715246b5457b837215ea776c2d11dd9222e05d888a9113029c4444f71836a3dc26a5c4991a9534560608d149a570b9c6954d5183823542076c1b701d93b4616c8ed0a07b12547794f1989223c622cbc1bb0b2d3abe16d8eaea077053c7f84fed838a3fb281cc64d18b940de1d7885e983f02d460f458b8382162a3acc0b90eb13c0e04d8f028ad307142b44fe98c6a3fa26f5c2e91bd540d622f845d09c640ce1f28510a06318b4394502f8d9e15920b8c1710ae13e2e2538f8aa05b12bc2e6502b8dce1c2c43a502982e23fea813c33106c140961d28f78a047193c1098c5c9ecb02c47b2502186aa407280fc6df06c91d2e05a80788e531d2c394501d83f6094c11547af83fe1eba80dc6f909d216ac29850198b5630ba6c0c3fd19d1323e6478caa831b06346c08c92827b04f45a2812b16752cde37886ed159904fe09e8139027e2cda80bc0c1017a178a80ac7010dfe10ca809cac7158627645558a75153e1b9c2c48f24a023403c7828a62a01f1a3c3468a5ca01b259c3288a60a017270451d80e5125140263808364a00f0ff44ad500595160ff453b50038c9a29822b4c0d50ad14006043808504563ffe73781208c5318a4117879f0f4638843f88121010a109a7fec1fb05ba08aa10ec0af04392416481890707fa24127fdc4e30add3fe60e281129fef02842478e809feb1b847978ff38bfe006a156c20105593fc605b805a9fdf0504051804289bf137c1e54fed894a15ac2de4feb8c02113c3404fe98daa1b6c13c8e511fcf0b941234fe585a602b43538e0a9fc700ec0394fe18a82150c5414fdf806e01527d0c0b91f413f76009842e9fb70c846f64f818c5a3e027c9c4d709f532f60fd8f928ba732f42e94fd98baa156c2dc4fd7835602a47434e239c4610a27eac4f30dc106360c6818717853f4e2a681ec9fa306e428f811c9f9f11d46fc8c0b08253f3636d86829f9707fc3954fc98c2a3f1e36d85109f8b13842884fc38b223f064158772896f1cdc25b4fbf851e37627dec1ff1ddd3a6e16b8e9a8f1709543c54d6b8e0235aa7ddc00908513e4e1288f929f7317cc30b4fb78db61b5429b4fb58cde19b47d9c5f30c353ec63f9879a8c8f17a430646438c8e1b543214faf97323eae0d58b949f5311443404fa786b20b746374d478362351a3a5c00b00061d2a7d2c4d509f5302609c8b3e827b050409e813518113e8613e805a9f3700441224f0d8e8a1fb47864f979cd604827c9c2d11ddd3ce609a8f388e531ca41164f858db61b7c1054f8383f63e0616f822c9df33be44014f7f806e01623f2c7e50fe93df61f2845a9ef703240c581669ef31bec38f45698ad2060a7bace5104893dc62ae81689def06ec1708ef69edf06c406581229ed706e43ae4f6989d63b161f986e08f5f0b5c1194301807a105217ec1b70245067e224819e85ef19d40ff82f71dde08b443787a305fa1f6434b42f785ee0a4c3d78ea10fb21d5c180869685ef0be417b8ec50d2d3d9e1bb837512a13d8e207861a9db7151c76d4f618b3a1c727aec87510a219e27adc7cd103a158240dc85110353d5e3b08480902b158440a81909ea31bdc38e4f4d89c23d2e38086e09e9317ac3064f478e023d0e274856d083614ea7a0c4e30bb2176c2b7802b18153cfe0df8cb489ef1b3c27b86109e7b11442414f3b8e0214c279ac01b1bba) (q (ReplayFast.packedGroup 6 0x2cc2424901a05e1b9404a808f012612f486186b30626192c1cd827d03e6153c0ab905921fe0dd4458413f83260c8422f89c708c2005c009849d21861acc52d864b01261c7437c808f012a1b9487f8399062609f42a7890102aa07d44879045027d243e0aa813d116124061cd811091e718fc324866104890c861908901121e064c36588f30d962abc26b87050dca27744a085e103ce22142ee88f1101614f407084fc91e7277c4a185e103ce23ca487c901032610e45338aaf15761c146f74901832643a40c9890f0d960c841cc8c1d12011b2e24e86ca983b17842ee853d0d66192c37290fd03ce264c87f8c1d01c223b287ec90921fe24f2480c399121e064c21c8901098217848208095011e430c35986e513b20c4c33089031eb9410623190fd0ec124061cc832108720e6c38390411201243e0c9890f21d30e6487950798d221bac389506b89ae303a489c23d21d1243e1cc8321032610e483c890f20d6244a87dc3411bd941ae38386e510fe38ec835839b127527be4398839068213dc6f649139c5610e437289a113de085c7ae90a912261a443258aad06d6190c11e89fa921f274c3838def0736243a83cc39b128d37be3728dee92270dcc4ba432183260e6487983208d97130422f43218642064c1cc89c501ca299c38286e5087226ac5618aaf0d96135c439907914f2202455d891309f9298e1fe90728c1f017c0ca43218732064c87990fb0732271c07287070dca064c1908a630982177429e8c1d10e620e43078992983b1c1c3728d9d1555298e38386e5087221fc71d8a5720d6293a4f7c7070dca2adc6f78aaa864343ec1cc89c703262b1c0728707030a1b9471584391eba21cc3dd910508c6005c00983f10222441c4c98217068a307418f83210c4a27bc64d8a62a20f1b948548995842e2652882c4bd0d6626bc32590ff842e42a287dc19308be11841cc90e30e0e1b9443f884b093a023c04a84390d66430c189866121fe43ec56390f11581440e06f88baa1fb004c7b250f3a1c643cc23146cb81ca1b2a87cc8470fdd4346868883ca1df004476146cd8e0e1b3286ac5810e2542ce36b8720832740fc0c9460f842e183a81fc7230e3a1b5c1c5856e9cd30c4435d4b498c3a185c2068b488327064c52049198cc61aea224c1d90ba5064e1cd892d0326246426085e10bba061422490d521de15540f181cb0a7a40fc072836b216639a450250ef985e152c0bb81eca1ab02f435c50c7866241ee37f83649cd3025c1db835f1e161ae248cd03f123229ac52b80e506d641ec29e904513da0cc4734507b83aa42cc4178a0515460cc483d50b38dca1c1c38688850f12202c0c790fd09f940fe48c89e313ba40fc372843910ea214487890c513b541ee83d8e6989d23cec3808e69083541ee2a784e91e8e1c047345027812207b2607c6e5181d246648c8fd7873624b25bdc0c71fad183e2f590d30c1d246648c8a6493ff41ec1a249f189d2261e380853492331c1c1cc8193138e03943728919130e21cc3dd8993042e0d1419089ec930f246482c491d8982178248cc9190e0e1b94386878910e620243dd80e51326085c85483450c961b4435984fd0982295c82390c72089246607287070dca112421c88730e1a21d4404878910a20dcc56390f112f62b0448c8661047a1bfc26086bb204e34ac2f04919956e315c82390c7153d244e2608b7a922313042ee490b89821aca483c3110612025a481c9e30d22276a238c1d50efa0ae41ec41938732064c87a84711206241681790b292070e6487a89cd08e3064c1cd902f08e2240c482836b1239241621c902f073624f487d836b1231240e372839b0872242c48990f9122111c60c9902f073211c448180e508722414483836b130e1b2e02f86ca920f0dac4f8490586d627fa481c19308e240bc21c905921f64322238d0ef1389064e1cd8193126a064c548839921ea064c1cc89cd0dce10e4383899b110a1ff438687b3150a085c854864b14da017c23882c309520bc435b41938736064c4a0839b03261b9421c8707120643144a390f7127d240e1cc839b0326240c3838439125e1b3449e49038dca10e44818907120a4352820c90b12221b361fe86e5110a21cc82087fd107211cc15d8d8083270e6487a8399032627140728439135629e402f8a590d971b9410b83fd0d9611cc1a287fb0d9a21d2762c3f11d89064e1cc90f5032544064d790f1135143fe3838a7d14ee43de43a885121e1064e87b8399032543f6269815b0add064e87e86e50e0e221440587fd0e1a1e24072843921fe017c87d819308e206540ad84a9039615bc2f084d309fa172c55b50ff8dca1c1c43a88510e1a1efc85b843914fa43c453a821721520d1432583210d66127422e83f314ee27cc37f863ea1fb10e44cb89a521f71b9487cc3fd21a943de1cc90ef21eb438c22e90f3812a023c24e90c30d66198c18950f18bda1a4433c50d58bd61c1c44288730ffa20e486a50ef887227042f587070dca221443987fd107227241fe90d588de435430650ed81820c4a875c8391b0143a637f9026a1cf1c3402f87890329439644287fd08e5438e1f990e187ca186a86fc4130c35437685989cca1b343641a250afa15e245286dc36b13f9436636884fea1af02d403a50d58952434e32586b2a1a3202c28050cf8dfe14ea866c3f30c09) (ReplayFast.packedGroup 6 0x117e24e845ea2370f4c4474e9785f63a5a88cce3b0ac1445e2c08a8ea22b10f47984a438dd6290a889c2fb0d554446382870715a1443e42988910e311f8e252845c8e4f1c9c3f18400a21b17cc30c510b8aee3d42884c4d70ac1441e26b8de0a20b004400c8412850700dc1414c978be6325a558c7071561367e26b8d9ea1fb43f446751018bf2186a465c06f119543f62a28a56a1eb2aa426b8a82a1e7271c874c375119d40a61b59028a1a70dcc45450cf894a16fa822ca57208a29027f0ca57208a23547f08a7ea16b17b4345867aa15722e41b889b29bdf142c6f78510a12f155c28550959162150c4cf508189c2428a6d2c08f0b7133ae6758da50b9633ba675c5c70b8a33aa835cced1b4617246d45059866e0ce400d504186d60dd445f503f8e121c1c557502986e62552809d09709053fd643f8e3b1bc13f6e1f2845c9f931bfc11e85f30cbe1902190c43d06411f1637f87c495631c143848ab09e771c24835482f8a7e20ba792c6f71fe93a8e02f8ade93b3085c30948f3842e184240cc3e508c12046290881110311ede0ea85ce80cb019453246cb861209fa1f9c23f076e0d7a1dfc217077d0ef670d8f48827f0b9435a4065827e019436589c700ca0ef41f9902f08c2117c24e839921c64164359864b0dce43fc4ec43f380ca0ef423083e507e60fc400c845f012a38ac21c87b713a627244eb89e30afa0c844ed80e3217623cc84686fd1e4a27423dbc399073601941de813f08c2438c00c845f012a1b9c1f283f10026005c24e808f0e0e10e435988750d7240cc285864b10a20c4c2a48661202643fc88043bd80ca1c1c21c83bd13a6275c3db839921e6423443f8e3b1baa1c7437c89d08f6f0e641de89d700ca1c1c1cd89d313c615f4715843921e64234855885310fe14f44488e3b206e37542af89b313a2134c79d43bd80ca1edc1cd839921e640bc82c86e70e0e214c3ee83bd0e4612f486183a50d660bc432590fd21fe268c0ea83d88f6f0e6c3db4def81fa155a580c6ff109f17fc37047b7827e019458083990dce1c1c21c887510a21edc2728463012a023c25e86b30d72192c18990ff0cc244023dbc6e70e0e21fc71d88731072214c41685eb109e37bc1fb84750f6d37be21c850b0a2242b486d8dd51bde14f4254849d08c6005c00981090a9217342be8aa6909f10e4373870710ea214443988390bd638ac42783f70c1a33a43258217042a4404840894e909f0cc428585110a7a213c6f7c48519471ae460ec039016601ca427c70710fe38ec43a8851087212a424e846307e6326c7a6884f209624e46ea893696030e645804a9d8b1215f454e4b018dce01947158707087243cc5558ac7156e24f42be81d510a621fc76e88911c7614f481b8ea31baa28042698f3b153d1ede869860c8d970e6c365478581fa3f22365c3990d96178482080931bdd0efe43983018f7620e41a28c1d0c210646271830080cb01941df8065027e138c2b7815b205210e4204851101c603643db891513b60e640c889d7208e1e1442890f1207e278a3dbc13f00ca0e64373840901c640a438384390f6e24fc43f884b21e240fc4a347b78812138c28881910dce03642b7815b0e0e10e43db890596c6411a3dbc6e701c61c1c3db890493bf198c30e4905a07e213a469c5f90c2d064626085e11cfe1212071c5f30cba1852032c13f20520e6427187bd0ade05dc0c8890513be24b421c902909c615bc0bb8b0108ca056c1bd8a570dce1c1c43988851eba412441c878705b61df482380d901c61434288853d07ee412c67480a1042e328c469806493bf04fc81489df125939760ec88a093bf04fc27190290f7a15bc0bb8e5d120a0e640c8843914ae1b9c271856f02b61c1c4ef888510a6412481787870fba1c8c1d2847113b30dac4c44905827e40a41cc84e30f7a15bc0bb81910dce1c1c4d289d9120a13042ee854d21292416814893d0dce138c2b7815b0e0e2adc44281d50f0e411c06c80dd0a1a241429e8edd0b0240fc56349d9927a056c72e8a751fb62ada0c8c15b0e0e10e48468985219e2c0448a89d9211a1c1c4eb8873110a42d40ea88390f0e063c0c880d9057614441fb8ce8a19f24540ad8e5d1392275c7edc05f110a1e1c3be4fd38dfa1b82180c50b18160f941804b0189821ae42f08b010bb939766f7845d0032004c819854d1e5537be047849d0bc23f4c2ee4c1d87ee036428849df8e0e1b9c44288310f0e21cc41c81d5208e036406e850d0a2214f41fb85cf14d61604482834319d124164768549153d213e55f90f11571064e42788430c5d04fe09f81931521240634890f11cba34b20c9c901032604fc4824193832643a460e81931bde1b2c09f890115321b9c21c8f5d0d222a2c4ef86b29bdf04fc48081930dce1c1c715843915022a64541857d0642221443f8a8b103a377c6ea8ea3206e29fc26990cf13ed307609f8a8493bf1b9c3258661215208544ae4901827e2732190d0f11cba41e209fc19321d2064c1908f51205e04fc4ee86e515862b245028aaf0bd21bcc38484d71fb504fe0c9813f0d960c841cc85e120821c1c37289009287135c487c4d51535240639183a521860bc438687df0bc2072c1ec413f827e064c87443bf873243d209fc9c703260c8409f8399077a1c7437c8900877b118c1f28723077a0efc04b84c50d72))))) (q (q (q (ReplayFast.packedGroup 6 0x48363738375118e23bc8c688f0a3fb153407b519f842246c433188d303c2484458a854701ed08468d8866303c22c5490888d303ca467c8628210a3e71bfc11e8640815f02bc03b4211a362198c1cd82110d6a0c4490691f2962b17dc2038614842307848d886632082391c2db81e521c60e6c1e388d30d6a0c24126821122922a7458a51fb82de035a0f0d0c503c147c654e8a6aa0ab0c8c82a4d7991c235e41eb8ceca05345ac44741e1a362198c0f08bcba3fa18720f2c7ad236107868d886631796277c01d8037007a185c14282890daa0b9418881e523f607842aa86b3097e3814814809683cb46c433188d313be00dc144828505ca093418886170dba00f401d800f17960e6c8f8815503c947c62ac91f10a9d484620789dea41f42241af520da3620c2433180930796482e30b92098dba1b541b152078bf2481611a820aa40701541424b15a2d62c5444752019c1e0a128ffc239079547de2bb85de83c30c2433191f723f207828fec4130bee185a8fdc1e7006e00f40a851f9897e1aca8fbc5e50bbe3cb40d248bd875a22f28fac1c7079547c65c1916702a107968f991f103c947ce26586b2a3e347ac359856d093a132a8f7c4e309ce060a8f6c6dd22cb1b541b241e5812607948b2517d866a060a54eca9d22fa2aa28cfd19f003547ae38c86b2a3d32a2c3488a90a37b17e48de51e78662402288ec7012239479607e81e70a9a177c0d285690a19478e5e48aa2a3c30cac64d4bed851e2fb28efc28f057d47762cc8c2ea3b710f448051d9a386430a514c70b0e0e28a250fc7090e16287a8ebc40709ca14428eac6c71c85419637e9064a39b37ac8e6518186de2622870c99b1342135c8c04d0d8c3600f487090de97c31b6c36a853a97af2f5c6ab8be9057634625ebcbd7056e0af45f04bd797ae0ae468651d3875a0e0a8e8d17f1e9516fe25085be936b0e9c4da51cf8dae19028e6c64322ae38628b0c16f22c1472e17182ae9e9713a47a551c3812a470a8e4c2e30d05471e17182aaa243022c89051c5a31e0b9c18951c3811e0c4a8e0c1c3030546fe1f2801aa1c7438c23051bd8022006486f51bb818e04728dcc2eb056546de33a8292a36b0fc422d51b38db6186a8a3c08b228d414e3739052a3630e7c8ce51afa0122e0c8d6c2ed048d433e8678572a357129c2185187a30e26ba8d4ca2d074e28228d3c32b1e95469667e8da907aa36328d1cdfd0d6d467e278816f233e46863f18572a33f15bc0b7801a921f42a44878a8096f712545bd519d92ce0dcc4e3519b875a28528ccca411e76293a8cbc6ff22fe1b82108ca0915a229f455a843d04214656372918ca3270f8c00d5191875a285a8c7c08d01160f2a8c6c3ad1ad1462e52080d921831b94860518993720a3c4ee518795a20a3c51651858e0241928c1c32d065e006a8bfc33322fd46064d589a9131a26144cd85ed0dd60c8c3738870a2ff0cd400d47198942132a17bc2df05ed1c4e38987190dd60eb4512517d8b022a6a87ed0fd148145ee1d68e430f8e0e128bcca270d222892858d0b113ad45de4f18373130545d638084ed066a1b8207bcddd003603dc286517386d6279a8b8c6df06c11e5e3738796a2a70dac4f650d39bb2285a6bdca1d1bb227ea677c9d30b122742470c3d107a6338246dc3a71191236646c88e10b12236a46fc8e70af2237a671cce307a20f5c6774ce39af60f4c671410f807a104c087832b1e5d3d9e8a98f6721a545be8b7836f06e222a28b7c8bf06ee25526c0cd8113ed45b64b68373139945ae1d783ad13cd05b60b68572a2d3033c06886e083cb023c04981f483bf07940ef5167837e0f2a8b2c183034940368068a68a2c70eb4828516189e215ba814c5a30a7525468148950a2bf13bc22e515d9482233c2a08a44a2b72a5447a85411549111e2408761088e385a8acc4d72295455e37e864086db0db44ba51558dae142a8a9cf671171418683089dca10b42144f1515187c610ca8a7c5eb0cf145361fe8a36a25717ac895514ba23221fa8a4c6ed0dde27e28a3c08f0b81451644690509ccf399c81c514387fa28ba854c4d709b229fa6f0c64d0d1642a225dc4c30976025a40dc81b1bc10efe37183be9feb1c1c7fa514186ea23a289fc6fd0dc23fce2fe8ff2a27b2c0400d50ab88061442820d04121553b062bb871c9d7f13ac64d485f8afa367c760885e9ba73afc6e94353a1b6275a1a6c8530fba0f641a683531bd944ee7a886b50f1a1aca44ac89513b9432686489c8a15b42b44e945b38b661c72854c6e310a621fc854886310961aac15b912ea11f423c89747b5815a1a9416a87b4a273085c4cf50eb8dc61c1c8754b5d89b215e4257843d16b936061b888d48d831b046c04f53907633a2769cf53106921867698860a26f0224412859097ff1bb426c858917fe390a625cc4b1c8535562a18d551ba944d625785d2a2671a343768ede91b315f42c088d8a2630dd447347158e2a44be2f5867a8f331a443cc4ebfa25e3afa1dec707077944be3d9883e9cf721d42f58e7a844f17b4379868b044e18ba896c81b0cf113ce00c84f2a1d743ac439512b8dea37b287fc6e321fd44a637190a8a24f14d429b84a70b79449604785bea2471c1c44251218126132a224c6e50a8a112288fc4eb21450f2621c83c89acb0bec6b24b5d96ba157a88ec4eb0dc1) (ReplayFast.packedGroup 6 0x4b1601e8110a473119c91c5103806e015a683c49b110d32e61f2841696cb0b6c65c4b438012108a48bc9171a0e09d45aa491784d209ac5b248a783c6177a451c8a32206245a44dc8a7113523ee26b8b430abd229e0ec81cf11f5226e45381d511354b0e069817aa583472435a4a138e0a1c2c5094a438dda290a7e9c4e11fa54afe38385d2a57b017c0728194a4cf0a3c5ed418d831a499a896c43d225a157a7aec6e31eb94aee04d801f00861d143e08378991b1b6436e863e978f3aa46ec4b31978e062c646415f82ba057c7384b2f9cf205a2596cb2f25762cb415b8b30a5770ae415d8b58a57309dc35a52b79736182c5d24b6789c2151c29b41dd831207725abc509082d2cbe5978b57057a2d9a95ac6f70bf618fa959c5f30c7e192432f924aa56308f4186866105013f1e2048fc71711213e37b884ea55f005c277924f8ae6493c2b652ad8b562df2955cd7f1fd21a0a954c6491c321a02953c27702a14a961fe8f48a54715ac70852a1818e047a94fc3ad118d4a7678e80488ec711ec3b1529b849a09fa94cc5e91d154a5e0f185a30bbd4a56072892c91bf131c46f5293926a038448a48eb861208e414348df83d6179246cc8d911be23aa8abc66f22ad3dd63248f7506b61b826e9c28f1ba54a462938e189eeb0bb47ba528fa2d2006a946c4e30a1a4a2e2b992899ff215b27c4c0111f114a1e01c807a9bc7102428541998332006a32ec65d1bc61aca0b8c45102e14a1637c85b50e414a0e37b8640967f06c40d48b3ea50302941678088a127138c1988179212549fe27087e58e0214da200c3df08821f9420040af806602ba93ec37d092a19d403381d71189364e333900d1b252d462708b509da7135c2f583fd0c1a10f4769527b9d8e151c93cc03d0a1549de1d9832907013ace26c8eb2a4eb17ec3415273819a03442b75271898211f2937c34f24d53a9675288f6a4db2a844778541151549ae16e8230a2e31b5c8b85031893240c26a1cd4304e209ac12f8d029a8749ac12982631a8549ae68d82591a0d1afe38386be817f177405f85dea4d31b944295267975a304c0c48c1a9c9712640fd83dd1c95495e0119256a4cb09cc0255263804601125a0c131028205145a241439682050c0978c6896832d040998b709e1b096c78652618196047292fcd6305550e4e0e18393004d49762528f7ca4b70fa420a52599ac638ca92bc26500854956045809309993f6e24e8fdaa26729a48998a6aa4a705ec926c00f249949461948382a49f07140bd524d802e1052835c1fb045933ae675906aa49708041748244a49302e4923c2e50635491625183eb086d3bbe0058eeea4870f943f152418936123c2e652258be6489291fc49b0d3948f62ce856ea13f166c84f856ca47715e42e75233a46645fc8045239891212d291bc0d9069148d611d8096a46717f42168644a463234c30e861706920fa401e80f30035224e4498e42a45f1be438e85ab245b129422d522b8dbe1b6429a52298bf61902861d0c30d01489e21c847ca44b197c30b522388b215b2752d0511d4a40e2910cea9070506762d5819c9cf71b8c73d521f837a02fc7464f21837a05ea399c0ad1e4100c61ef80310e6548767288248a43718e42dd412986aa04a28ddc1b90a3646ea90cc49716d93c7e05d81c71e3d485e1f58e2b196617ec21b521585d2025a909c49107c2108a0b3c0c90352059a104c2af055608243404f8783723e1a38cc0bb0baa1c6223bc0b5093a11dc03a801308b548362fa8682a407029402351fd8136007c78b51fb893207ec7254e8f82c23a3a8f4c32307051e860fd87a11ff93bb61aa8eec943f1c1450f4a298e0a28a2846c6e72119341600c8d049c3f0b8470f46298a3a18a28d8c34f1ff9392e3168e4b1f013c363cf87450086000c1164357825e3c347108879001200041ab519f8dc6214a893c70b21811b2637186c8a1c300f4717810a9c7f073c5584de39ea23bd432e878d0d69357e01e841299f7119c67d4d2380a2025a677c54d0a1930ce385885297c30bec1ec4ab189ae037c27e8e3f1c992abe2ce85e090bf00ec01e81a481ef1a0c6f5864881c70e7c1d091b10cc603dc48580e28f0b42241b143218642023418480550511185629b91ab0a690c86126920306220a020f2c6ff1bc506668bf918481c7038c879416b8e024102071c0f72362198c07184090f09038e8d880f703c2198c46983210c2a1b6c36e85f710be46c433183210c2a17dc36e86db11a6079407b81e1003603c406b80f12362198c30a85f7202605ac0cc80e30a9e054a071c5f70daa1b6c07191fd08fa12f46fe85bd17c10c868d880f703c2198c469840519de1b6c36e832110bf006c07891fa864333bc36e86db01ee10141fb839b2362198c46981e505622d24078912701ae1b5436e919f02b62ac42f983c714d643848b58c3323d20c8455d8a0510be2aba619cd5f1866348c8c4c343231147f67158e170a75449e07886d50dba1b6c29e9045224e05ac06b519f86ca0d8c11c908899df46c44eec6630c2d240e4c386df17050c86348890306d6280a108c6d70db2035a0f0c40d13bd03de8d8866311a607849088b1504220c8400d80f722c217543594321a362084433188d303c2484458a91fd208242148cf83210be647ca190c39b0cc61e749068cef13a6276c4ee83211391)) (q (ReplayFast.packedGroup 6 0x1fac7558ead000e08ca714c6a5015a0b3417682eb173a2e7c9848b9b1d3638a47f65305859a0b941738b9d174607fc1ac92d1846639bc7b750638d4a418a922cbb30932126c24a8ba7175e2ea493a8e2b0b5629ac3498a6485ef125417b486f972a06e45d781b1172e187c28a81ff175a4b445d182e717422ecc37e8537248a4c0c5d4867510de2e6a968c2cd011a06dc1ac82330f3e38840908d45024a01545955245851649d2835c61f059a00dc5958b9b19b6029c931873f1cea49145cf82e9173a095483552459736187c1459245173a0b9411d8ba105960adc1328948a48b07f416b8255045939ae05c8b2b004602f45cc80c11756026404681ab025e4c145ce931b0912122c9888ba9174e091c1269245049e0d2c28a80431cd64b4298dc0bd173202e4595812f03560264931873f10664c6616d8bb2a6231224245848d17522e9c5d788db24894c160d582d71e714b4e0978b94a59f04d4090523986963dbc5ca5021891e2eaa4adc47f19be256a800c51505be40048108b9aa0031e7c710835502413fc631c8c7f08613f9e05c80969fbf0d2c9888b949f9f0f4c5d14f1d84ea109478e804a85b30b643f54fbb87a62e627d0c3eb1be93b869758fab01d22e9405c827d01560f842448fa1084a3a7c40187eb24720b347704fa1895210e4074847f19be02e413e861f00ae256c5cd801104a63f9c5ce4b6d8e1e16525a1cba104ca02b416a92f10d4a35fc18182b7173d160e2c184b8929b2e6c3f78c7892972e7c5cd8ba105960adc4a647ef8022006410282030fde080404780b7017602e45d082cb12952536133894c929708045cf82b7175a2eac5cc85cb003210bc21888db0c72178c5d8826712951fbe604842f011e015a2a8c0b70172125e9758b988013098c0044423892e4c145d740098aa22e7409c8423001218ae16a8bb288471fb43f88e210e924b3c08f81211732000403e81b70372010c5d18baf16560bb41288f1f17624c4c5d54009827218ac59580a524ae1cfc73e811f0242002404284228c5704e4315848b015a31bc5cc825121ca2ec2315cbab0c561cce24c8bb28c5714f45b68ba5006e484c2118ba907b63f3a2a8c13905a20d540fd901d20021e7c3d18e210fe22d0c08f4251976615445ca862b1742094409287ef173a09ec2a88b950c562e8412881250fde2e7424c80b722062e945b687ed1d3e3884401873306960d445d182ed1f351cce09081a7036e06e45d18baf05da3c7c04b8bab094a4b4c39947ef85aa1264984862d06aa08c43cf87a31c421fc47dd811e8c57154424c80e9174a2db43f687ef1d3e388473088030c5604947d08b9d05be18b41aa8233000e047a7d0c0e9174a09f405b8fa1069643ba7d0c0b70242069c03e81b91e162ebc25284a124922ea45d5869f247118ae13e8ff084a302dc7ef8ba50aa22e6c1288b9d04f6016a128c25125c218b43f78e611f0515465ca851d0a3e15445d68baf029e3e842508ba10c562eaa2a8c5150a3a147c5d68baf029e383c2eb8e1117f6154298bcbaf0a3e2e5298ac0a7008d4c4e8728bad1c1e2e941ee8bb30d422e6c13590f8a1cb122c5d986252626439421353138d4218943f788470cb24bbe1358b9aa1cb14745ca462b9c1e2e941ee83b1176240ec977862b16553fb615b82510605160e24c88771dfe109c8728ba90b063fb45d74f9b9f36015a87cc625256e320487c8654a1df09dc877805699af09d4024429385b60a4c66b8696a62304c473b530f87be440c5d2530d9d0a4c2e1aa8b94a61309445cd400b8c5a126474f8ead084a002c7c05307815a0b7c12d90309fb711d47ed52ff815206bc97f486f84a20adc437530589163c7c5d55301a6022e7c74d87a30fb21a5c338867517524c0e2b58e2aa603129c0e38cb5016e3eba97fc627197b32f45cd52fd975e4bee0dc8b94a5f312247874eed9dda2e5297bcba3036e2e527f6c48b1fda215c3f08e9f0ffe109439983dd08ca4bec5d24fed85aa1a94056848b0d2e1a6c338870f25f2109474f88030972170c7f692f6a5f30f6c97c8e16a5f7497497cc56b25ef2e5c0d88b94a1cb0b5435280ad0916439477e52f584ca2e6a872c3e107ba2b5c56c90e4876309c4352862509160ec421392f38fde211c32c43b18d4a0b54056862509162b5c979880310ae1fac25c869b0b061bb41d8888ea5e71a9431288450cb14bc65d0862b85aa02b41279031173a1a942458ad71736008c023873f0e8e1d243f087b9100a0c0c25c82b5056e0f445cf82ad0ce21a5c34c8efb0c56161444752ef849e09ec5ce92eda3f62e6a975c3d717414ba61298b9aa5cf0f5c5cc52e58d3635044128858a5c71a843518bab17420b9c79452e18c5a0f7424c8428a5bf0e241d08e32a5bb38047da52db8a1a391408952d9812e1c7425086b8a5af0c4435d80bb0511286e3838a1aa35323441ba89c883ef17240fb4c098a56149437048db8a5a14bc72848c191b622f645e88c097732ee45a9813518a12ee60a38c08976b45ac8d448d791ae0aec15b8bb891af2ed415c8c549147228c46b52d5a2fe2e0a50dc7090e16286a61bd2d3186e11ac5d552d388da119c5d44ef9814e3be491c52d1825e0482802d00515814b3e0d5851d02414b360098430a597169438e52c98ed63a8476852c780720442400c467247219d440087f30881) (q (ReplayFast.packedGroup 6 0x3f1478f8e1e9f8b093c04882450022022c02b8e1e9e3f3c7c30f824f01163f1431c8bb3174e1964770c12500b5196624c808b22062e941a5800917323b845d58659207709445d14ee189320f740558ee1084a2e8c3f681c3038e38846568f87175d3f161208bb10e5a3e761388ba09e3f093c045809118f9387e34a8b2a94ab2ebc0e381c11f9e2e624b9c72d25d5196e24c849b092a2e9c5d792911751195e70f8ba08c33093c32b81bf0c322e6232bcba30cae2cac09a8b2b17463f3c5cc865b12a7008c5cd465b837a32b412780ed1c421d1402446198cb62cac30c8a551735186616a861912a5092e1a5808b01220914925824b173e2e6c16d8eff14aa25cc5954eff86a22e8a770c1a705c21264637851f175e07146568e829d2b3a545cb4e9d87aa2e8a711d185085d383e1ea8ba0919b032c0d383511d051866049808b0122192c595807f05b60b845cf8ba304023cfc0e181c717322e545cb8cad175e04bc5cd802304da010c78b873f069639f412688791fa214545d381510c763e7430c92b71199380e7ce8ba48b0b0b7c1308487094e127c251869b175e2eac5d480a725f2161425c4d078c4a4a742134b65814e3bea52ac1bf038e2e646838bae92e708dc63c47f9826a2e523f0cb95026a3c723bbcbb1024a2e541a587771656029c0a88275017a012c39f8e7d1cee2e5c5cd8b2b04da0b940a8847320991dde13b80b918f21cb605c827705ca091c02b8bb1006e443401b92b7173609dc135895e8d2b09a45cd44738916008c98a8749100a1d1c423873f0fc21f9c0538bb30d42189464084b9096a19543968eff07ba2ea423984a50ff22ebc42585810d2a1a6c16d877692a72ec413c8ba0929309ec7f84859974a0f7487c484984ee09ec5d083b1176115461288ba3091620845ce82ed0c3e15445d98625176209ec63e484580124b9a410c821104f18b45d9482180122e6405581ab261a200e16f8bb28eb709f4255465b84ee4baa32cc2ed017600245cc81ab1c02015c78f8ba500222ebc1ee82470a3e187c32c442384a22e8c0048b99026206ac127826b04a6098c5d88b9d174203a417680b921de015c5d28423069600441ee82470c3e18a45d58f1f175e147c32cce23024118a60748ba507ba0d2c1768423017200245cc813103563b845d484250fda3884090811b0a3e32b49248313175e071425281e885af0d440fd825305ba396c115425180123eea09cc3511729002611886590c5208c432d8ba300122e541a88952801309445d8903b175a0b5c5d390e5175638045d282310cb62e8c1a58b9b172a06dc28e813900121dcc5d087f105ca48642c38bae85af0b5c314c25125de2ec216bc2310cb62e8c05b82d7175e07042538f0b12910b5e3ad8b950c52187c118865b17462ecc3888577036e02dc81d8bad0a360b5c41088271a822eac4018dfc904308c46bf8b9f1766126c32d8ba30e2209445d888291042127c2518bab17521a845b2482190521f5c1188d7f173e2ecc24d865b17461c4417081b704a22ec405b894d1e1609245d0834b0d463bdc34c8b65051e2ea43da83eb1bfa2eaa3adc2310cb3196c32b8ba28c5308c432d8ba30c52195e13b89488c532ecc24d82310cb62e8c38882e10aee2e540db8251176240ec5d6851b05ae18a424f8bab0d424b92314c49b0462196c5d1871105c209445d880b71e1648545d086a30d3621644128d411756380495b861d12950b5e81d82310cb602444a68247048a18f4392890312e508c61288bb105ae383c5d6875b173a2e541aa8231024a00dc5d98627049e2e6c0fd8f830f46212431486590cae2e9c34f86a10c0e0f8c5d584171bea3b1c701475b806e1d6a16bcbb304a22ec45ce86270462093c5cd92b71f061e8c424865684632e745d982511762189c16f8b9504be0d5411887a310920b5c700931f17550b5e31392b70cad094612880b705ae2e7413d8ff11007004c02b42d785ae2e8c7e282d71746088c9748b9506be0d644a9465b816e200c02b880305da06fc05b824f04ee09ec5d08bb10cb6025c5d38bb3262618943518bab0b0e208424e8baf175a2ea428c92f32425200e01b8ba51006093c13b827b17422ec432d8ba707ba2ecc35190f890070044176824710062ec431c825090070bb40088247006e2e6c32592b704d644344af465b816e06fc1768097093e2eac5d986a109462ea42538baf090e192c74e8ba10d6e09c4056865b175a383c23f8cdf1469196e2e284b91006211432d86590c0e187c95b83e3006e105c2198ec714a93a7605b81bf05da025c24f864b04ee1acc924495b9d3a048216bc95b05ad4c7e3508658a63b106c5d4531b88620f8c5d241398a3a04e40905311a03a2e6a7e2c27d12930f445d042d785ae09461288ba685af02dc79f8b9f1736252413e8ba105ae07ec1278223262208ac3cd8ea1192219c43cf8825176619d45d4841b1c320fac715865f248a3f1470780371816105a7e2ce191c5613a42ad85150836187c1f58fc5172a4b445cb9303175e14cc0dc814f0ab2170c2c84949816e3cfc5cf8b9b1a56094c5d082cb056e25224adc95b173a09ec31c8c7e92b7128c5d4849f1756129c2438bb326362e84074827d25d2256a98dc2df175e2eac12c80ad173607ec1119311172a08ac7308f6aa6234c2c5ce4fed87aa2e62003c1b706b2) (ReplayFast.packedGroup 6 0xb34062801506960cd41ae86e1172a03545cb8c790c3e08f431f811b16561dec3148baa823704d408d8e210e8a498c5cd4c79848e093c13b8b9b1656008c09a8f1694a72ecc1708ba3059a02ac5298ba90946025c46d801505b60b542ba8b9f174234ac63c824506160aac1cb8151208131e65298ba909461ffc16d8b9f0cfe005c19a8e2294a71ffc46d808300fe0b3406280150872294c1a58b9517660b545d08b9b0d020fe47f482470e5a093c5958135004639b256cc2e11765299e05d8f2694a710e43ff88db059a00541fc824c94972ebc7b88ba88fff236c5d982db173e305c17087fe91b7200c5ce47ff87122e8a39bc71d0daa1a022c6c7ff11b62ebc101820518122eb4100801908622ecc5cf82db014e128c5d486890cea17142478a531e1200b48088a67149612e42c687368fff006421945858c4e0b7c130822d0f4620143ec858483f32e5424780a70c3e006456c81f9173a080431c8b9f17620b6c350875d106620a43ff86970ce219d45d484a308ba119425a41f995b20b7c24780a703f21fac756835504652b660dc81ab036e2ebc5cc8ba3094e34aa52ac2df0a3e18b49684a35891e12645d58f29174d28c65cc80ab035603b408d815117460d2c1e28397208125ce1e980bd1731253605380449297123c17087ea91f3096c9014881973a07ec5d38f810f461fc46a59317173a2e9c0fd8f811d5a126416f812500122e642e58bab014e20867d587ea8ef709f435892dc8eb709f413b86428e334bec38c4759976211cc5cd4719814e126416d88330e7e2e6c0118695008d196616d91b68b97128412585cb0cb22e845d88ba717661a8c38c8e011736099c42c471997622e9c5d98625174202ec05580970502485411d8b9f05962e6c15b89908cb300245cc878d1f9d172e05d84a104962e9c0558b9b108a2e840748ba51e160f745ce8bb325d247ea125c24b0b962ec400987590cad172e12583eb17520f8c5d28013094e00245cc80ab0cb22eac23f8c37014e12242e58c771f56187c38c80b91e163f9c7888057173a0b345cf824f1f791c665d5864b17421a9c35b8a348b972eac0048b99175a172c2f28a308cb3092c1f183eb0cb202ec00980550012054a32cc4830e31092e2538009173202ac8d5842f0a4e2eb45ca824b173a18e45d98bb10aea19645d580bb246a1d6a32cc48f0cb115d605582cd05aa15d23adcbb1015602ec70092151e16443495b894a8cb306ac05385cb0d42382a2bacfe7174110d62478bb285af0d647ff926a84af095c5cd424b894e10bc1128bb2846339843d7422580122e645ca81ab200102ae16b8bab0156123452a40ab85ae2eac053822501562e641188ba3172a04c40e18b9704962e741aa8f910ee239845cd81fb04a608ba118c0ab1f7508a628a842e81570b5c5d580a704962e740d38231037e2cac5ca906d1745029e05380ab0c31089630f8225165600245cc875b174e0b5c5d5824b173a024c0458431086a106c00983e307da14545d4847f00aa337c0928b951f4e2e8c0e181c7172e15d45d7855d145d089630f875b174e092c5ce81a70126089421883e3174a009412e8efa844b092c5ce82dd045208945d18ad911f219623adcb9505ae2eac245824b173a069c3ad8b9901561dec28f8baf038e07145d18cad05ba0d643f58e831d5a04940978b2b04962e74045805b1736093c7fe477b85ae2eac3ad8b99091602ac1ab8b2b04962e745cd825310411d6e16b8bab0916092c5ce8231037a07040df8b2b172e2ebc5d180a70a3e220216bc24b173a0b5c5d8825f0eb6092c5ce8b9b03f62e541aa880304551d6e4a68b2b00122e641258b9d0f3e38845ca81311f222e5c0e18fce8aff211459542d7929a2cac0048b9904962e742bf8ba105a202a416b457f81221d6a16bc94d165600245cc82d702622e5216bc57f175e31e416b457f972a07145cb81c71746092c5ce83590ef639bc125931117390b5e0d380891c422e545cd824b173a069c2bf8cad03860b5c5d1457f84962e740d3857e929b092c5ce894d1746070c56c8b95172e25cc7108f9092e725345d18ad9037e2e64051824b12e62e7263cc49b176525ce3a28972929b2e543fc824b173a0d6416e81a718f225345cc80a31e7131e61258b9d0ee2398412e824b173a0d647fe8b9a95b306fc9698b9892e73ba45cd40a58152029430ccb9900122caa125c24b172a18645d9494d837a2e5473b8b968cb306fc0e18b991d2a2e5232bc009092d092e78f8b951766196412586568cb3022c4a68ee10cb125364a68ba7114a2b624a6c009173225344b94ad98cb23e6c1a5800917322ecc5ca849915b21cb45d080a905aa3f146374ad9811631e232ccf9b17662e54045809115b22e9c32c861f18f92b66048894d15af18e41234657972a3c7c0d38b2b0ff2195c0518e55175a3f746a288f99c421d1402548cd826a2caa452cb95001204c45cc4657973206fc5d181c1175e06f45cb8091114a091c122861f06962ecc73b849b05c21dc44668829014a195a452cb99037e2e8c0de8b971e3e024c0488ad715b2080c1008b9f072a0df445281df20ee23e272acbb31656196c4a987f91e3e069c051824b1e2e39545cb82e103862e8a7eecbad0a3629527e2c5151f8a2e9c28f8baf038e40ea7e2c09301163f7402b4f9b811602447cd4f1f972a)))) (q (q (ReplayFast.packedGroup 6 0x1fc0628e831d2204c430c411b808a2e840ad808105da05945ca81b100062e9c03f8bb302361264595883317361cfc09a9256808b056c04082ed02ca2e540d88003174e01fc00a804517560844761867f176508465ca81b100fe056c04082ed02ca000c5d380451756122c0448e21018a02ac1a592391fbe3a0c7c3851d173204945d78bad017a175c0fa404582b602041768003008a09e425541658c3e000c5d38b95018a00540558099014e029404b8bab17420114250849d04f23b0c5d78ba9069615ea040c15b042200540408bb102ca0294110416581022ec40ad8211002a0594110cba104f23b0c19a836282cb2e5430f8ba3176604e40018ba7093206c403f875d105204745cf816506f6305c33883ad0d3905960018ba7172a06c4062807f1d5614745d6851f175e3a0c09287571ce60f540b28b99030a3d1208ec003174e2e540d880c500fe3aac28e8bad0a3e2ebc74181250eae39cc110818507aa3d145cc408182b6000c32580458422323431f86db01ad000e001804502722e8a022cb9501020a4408e8b9d00ce2e5c0d8807f086e1d7441487571ce618e45d88bb3008a08ec31e863b0c3e000c1a580c5002e003c00a80ab25c608a41bd905920ce0f3427881690d361a5c70586711c561c3c2e08a4a886f0114148811d173a08ec0558099014e025c1e7c49f175508a61e7870f0e3a1a6c25387d9012e02643af406781a603541e6404580062e54022800306960054761924b048a2e845cf82ed014a2e8c1d38066823b2e541aa80028103000c5ca811d1dfe020459584870522005c0558229196a49145d98df5204108a605d824b175612345d7411d810222945954081972a047409a8080823b121c148800306960054055811d011a08a45d8827304c22e847858b9c845318e412e8b9c823b093c0558245173a096c21b8ba081030474040804a823b005c24380c5010a2e5439f8e7d045204722c7cb950156163a148c017052210c22c7c78d01822e8c7858359173910fe3528bb28523000c1a58b95002a0254126804586aa2e72001c003094e2ebc5ca84870372127c5d580a7018a01fc7418125011e003c02a88cc80072e5403f8017001e02ac21784310a2a187c0018bab008a2cac0048a6701762e6402b80550356093c11d812512b62e72022c0451742005c21784ed0a2a10c45ca80c50522149c5d781b90246388409a80a50c3e2e5403f8f0d173a0f340698bb3172e126c6a34291808a2e8405280170862187c21784ed1c4e01fc29a8cdb087e38843a28f0d173a18e49328bb0808b000c5d58017086210bc055829101823c449224003802e10c430f842f172a01fc05387d3175e149c5d687a91656163c21f8cdb17421dc471087691cc21d145ce8045000608ca3d4c009049604cc5cc458f802e10bc3e98baf0a4e01fc21f87711c42336c73087450f52163c5ce47d3814e005c2178515172a01fc06281b9091a3aaa3d4c0a51dca49945d2921b17611da6055829105ca10da2c7c25b11f2000c115443f972a031428a852719b6047a17ec2611d090a465ca80c5002e0a4417282e705c62e745d18b9f085e10c428a861f05fa0bde73787ae85232e5403f80c50156025c7f38099017a2cac5cc812f03563a0a033cb9500fe031405581b700ce2e841488b9d05ca0bdc7858fe7017a2cac5cc812f02723a0c21bca3517650bde0338ba105222e741728b95036e01fc00a8487094e128c044875d175e2ea45d987d5105219d477b871106961a7430f824c85232e540db807f06b20a4424384a701122ebc5d987d51ded0a465ca835903fe06dc03f80c5002e0bdc3d487d30fd60a641da86931765019e5ca81b700fe031400b8067172e0a445d48437173a0d6421f82f70fa61fac1da83d50912124c3878b9917562ebc2c5816f1bfd10fe24384a71aa62ebc21f8bb2886f019c5cb80d501a62e540db8015079a10dc04a8487094e09346a98baf17660d2c21fc7d71ded10de0338b9701a603541e687688523019c5cb80d501a6005c2518291173a0f3421842918946019c5cb8b95036e01fc062801703fe0d6417b87a90fa61fac14c8291076a19c417a93031e2a2ebc3cf858f1c420bf217bce891d5a048c7aa87ae80cf2e540db828b018a056c65e81690ab6382c6a58b9d03fe0bdc5d48e2b0ce2351403342f7818a2e540db8cbd02d201fc2ad8e0b1a962e741ac81ff002e0bdc21b85151d563dbc21f8bd485ef187c17b8bb29c17129c2518baf0aba2ea26a5c07f172a06dc145815b1a8a354c4148bb31a96187c31d863919662ec45d486a30cea1a5a6a5cb95036e01fc0628017086e14541a88eaa9a8b121c5d9849b092a2ebc5d4921719661b747164cbd972a06dc145807f002e39e404484870862121c00b9245085d31f6052862d197931e67878efb0c3e294e012931a91b700248188b2a8fff0974595475b894a2ea2398c56f08c5125e5fb80c1092d19fe24c824f10922cac97882790e6218945d843cd8c7618f4370411b883a00243ad849680ff01fc5d940839f72105203fca53174e1ffc46d808700fe0b3400a82d51742020c5d483e1172a0fe4123827704f22cac5d881350c4a3c72041c2d517420b845d18a530ffe236c16680150156020c126824504f24ad41e640838ffe0b6c5cf867f05aa2e841708ba314a62e9c46d808300fe) (ReplayFast.packedGroup 6 0x294023873f0f4a02ac16a8c9120622e7c90a8b9c80fb3bb45954001814a2e840538bab0156010403f80011e462eba000c7f9172a02945d080a7175602ac020807f1e522e9c03e87ed0fe238843a48fd10002335a03fcb2b172a02945d082e5173a09845d9862705c62e7c74d8e750e7e1e7c71082e7174604d40768001009101f60558099014e2eac0528ba117663ca404b8ba7093a32041f08ba8808b4b7c697400583062e5a001c003174e1ccc5d98081175e01f409c8117008a2e5c0018ba7172a01fc062800f02362e847968bab023a093c0028b9903560d5c59580b900a604947434005823a00145ce80090ffd047603e8081175e000c5d38005173a18b409c8117172a01fc08e81ab11b62e6208dc003174e00145ce862d01022ebc03e8139022e2e5403f9309023a06ac5cc80090b0e2cac9838baa80fb045c0028b9d00062e9c5ca807f023601f45d9862d000e2e8c17382eb17422e7c9848e291d362eac3d187f11a9e4b845d48df9174901f604a8117000a2e740408baf00062e9c5ca80c500fa029c0528bab1742163c171812317662e7c3b8862d0461046e5d9811b008a2e5c0408baf0ad62ea42ad8117000a2e740018ba7172a01fc3168007088a2e8c33a82eb173d046e04a811701022ebc5ca80c500fa029c0528bab1742163c171812317662e7c3b587f302c9045e0028b9d01022ebc0018ba7172a02ac28a851d175a045c05380a502722eac5d080950baa163c17185b917662e7c31687af1f62059208bc003174e2e540028b9d00fe045c0d58b9900122cac5d9825d2061045e5ca8005173a0d545d98005173a000c5d3807f0c5a1fac74f8ead023500160408baf00062e9c5ca807f0156001404a82e905da0b945cf8ba317422ecc0db80a50ebe1fdc0b281691732045c28a851d0b72175c5d64117822e187c5ca800505ca2e84052807f05da2e8c0db87eb1d3e000c2138ba682d300141728ba105da3a7208bc00505ca2e841768ba3022e3fb20b2c045172e000c5d3855b0ad63c645d44117800a0ba45cf807f05ca2e840528b9505da2e8c0db875f0fee2ecc04a8081175e01145cb8003174e045c28a851d175a175c0b48e111752156c78c411780122cac00282e5174202945ca82ed174606dc5d98095011a02045d78045172e000c5d3807f018a00540558eab1d0e0d2c0928cdb049207bc2eb92f102de2eac0cb8dfe800b2ecc002816501022ebc09c8003174e2e54062801503ea2cac1ab8b99022e187c21387ed0fe238843a48211048a0d2c09a811e84232e5412781350095045e0fa8b2b00062e9c00a8247049e4bc413c87591a4d00160b28081175e04e40228b9700062e9c5ca807f002a145428e8bad000a045c5d981f5165604bc5cc85d702d22ea4444867f0c3e091a002c165000a2cac5d981f5808a2e5c06a8003174e005c00780151092091412391970c6a2ec439683b1174100160018ba7172a14745d6851502ca02045d78139008a2e5c03f80c5002a02ac00281ab036e2e645d185d702d22ea4108808f03ea16dc0bc83ca83eb2ecc0408baf0bae05940228b9701aa034c0018ba7002a02ac38d86e10442093412392f103ea09e43bb422180062e9c1f08081175e04e430f86350fc22ec2108c51500062e9c5ca851d175a2ecc0228b9701aa034c00a8d271aa22e84978871b0762091c3708635176105a625292a2800b3a0c3af875506961fc4002824d0c3e21da0b2c081175e04e45ca807f018a00540558bab0b0e12845cc8097035602ec595812f12a61d5209cc0ab0132029c04b84a1175502060018ba7172a005428f8165173a04e41768081069609141278bb302d202945d0827904ee2e6c5d88b2b004604d46834169808a2e5c09c8081069600540b28b9d05da09345d9861f048a2e540dc8003174e147c03f80c51d0e1d7c33f87f1175621f45d48131243e2e62040c165173a04e41768b950372000c5d3851f00fe03147558003174e00540528081174208445d9413982ca2e740018ba7002a2e8c09c8169014a2e841728bb301020846312861f176209e412341699746000c5d380c5172a04e40dc851f00fe3aaa0b2d30b02ca2e840018ba7176618b40b48b950372147c03f80c501023aaa0b4c003174e2e5406282e305ce2e7c5d1835905ee3e1a0b2cbb3014a2e540dc8003174e147c03f862d2612047639c8eef085101165d98045173a2e540d88003174e126408e8c7d174104760b2809500062e9c0228b9d0c5a2e540d880c501560b8c1738b9f174607fc982837d06b2295428a851d1d5e04745d78bad0f36029c7398bab1fb205a20b2c003174e01145ce862d172a05941aa808082cb2e540228b9d06aa04760018ba709322e540d8807f0ebe1fc43ae8e61008a2e74316811b9f3e08ca040c003174e2e5406280ab0132029c04b8bab094212745d7857b175101160018ba7172a031400a80ab008a020404c80a7014a2eac5d082e51e163c8c1268247093a2ecc5d7834b04f22ea45d886250af502060408b9502360ba417682e5173e2e8c5d083510239046e5d98b95036201fc0ad8045010202247108003174e031400a80ab049a091c1a583350cfe3aac7c380d71756145428e8baf09e22eb425085d50b7102060018733174d01160ad8003174e005404082ed02ca01145d0811b048a0d2c3998b950362)) (q (ReplayFast.packedGroup 6 0x2459580a7206101fe000805b174e01fc8e182b50002016c03f8487012a2ec40048b2b09560c6c5d98bab0d3e0b145cf8b9b03fa1c641498baf0cea1d6a03fc0951762002459580ab049e09e45cd8b9d00462ecc7c187a31cea1fc439f931517563c8c24e811680b7016c5ce807f104e2e9a03fc0011762187c03f8bab1a2a381420d848280ff0024595807f1736008c127805b173a03a424384a7175e2ecc16f80a700122cac97d8efa81d30024595807f1736008c02d8b9d049e02ac98a873f1cea46c45d182e7012d01fe02d8b9d0c3e00045d88bb30c5a2e9c20d807f17563454702848280ff01fc17182c5062501fe053800117622ecc02d8b9d0c5a2e9c30f841b1752125416f800916562e7c0ff807f174a0f8c2dd91ab23862ebc15a86591daa3dac5ca407f8cea12a424a8025186e0f7c20088010c0e19a202dc001176209e4172805b09562eaa02dc61f00022ec413c8d7f173e02ac5d982e5012e01fc5d3800916563fa438c8baf094a1a1c5d4867500122cac5cd827904d2258a000c0091656000430f805b173a047403f8ba70c4a2eca03fc2e500122cac09c83ce80b700043138bb28003002459582751766002459580ab00022e7416f80e91e22025c5cf807f05ce3a6c5d18e750e7e012c5ca8cdb036e0d6432d82fc8003016c5d98009165602ac7858145174e2e6c0008168828b121c172800301563ca425384a308562eac5d78ba9028a00740fc801a828b002459582e501563ca45d586a1014e4c5477c87470e921d0c5d28847100a195425c84b50c0e17142328411175a140c1e68b9503723bec4a582db17462e7c1ad838f0789016e0048b2b015605145ce811d05ca2e6c02d8169174e3ca409c8baa83073944123416980122cac011874f175212742398baa828b2ecc0048b2b01560b7c0748f11012e2e7c03f8e9b1cea1cfc0a28ba709321ca20a2c0091656294c02340e985be002459580ab012a121c02d8729174e3ca45d586a10b0a07ec5cd405b80120004595400997662e6c02d8bb1001218945d38627173a187c0748145011a1fbc123414580b62ec407480090c3e18945d3862702462e72098c2b70605048e02b8c7f259900260048bab01d2380402d8bb117364adc135895f221a2582004c009174e016c5d883b1174202e435080e922062e6c1358858801303a402d8bb10246023c24f84a317562ea4004910308fe337c88692b714650026091805b17620024074825718fe2e72004c0091732129c5d7849f1756172407481310bc225da098c4a31752127c5d5808f01d2016c5d89103256e11fc66f910d12d1048e02d8bb102463e74091805b176202ac05c8f0b04ae2e72091c0ab02462e744228ba101723c2a091c0091732048c5d781311746383c0918baf02622e8c3888009173206bc24d8575015602e47888b9f1d363ef43cf87a3014e20943ec8bab0d3648fc34f8675099e2ea42e181a31f4104c624d805b176200245cc80ab25fe2e841738fe68247016c5d8857500122e640558123010a06b40d48ba3172e4b8c98041238cae15d405580b91e223f9c5cf82e717460d3c74d879f0faa1e6c3f980b901d2000c05581311e6e048c1da41319d361e6c75081ff00122e641d682990d263ef40eb824a82472e5c1bd81830ab615ac5d48495261e3bca074c009173202ac4228ba101d2029c5d5812302623ca2091c845174202ac0048b9902463f9c098c2e71f9d048e5d3824f108a2e845cd8277173a016c5d880e9014e2eac5d986271f061e8c3f8849d0942045e5d48baf10fa2e52074c845174209dc5ce88031766016c5d880ab108a2e840748fe7090e09dc5ce8b9b049e00245cc86271f063ab441040e9908a2e8413b8b9d049e016c5d8800917320b3417382e317662e8c5cf8627035a3ef4247849b0cb62eac0a28bae80b700245cc805b04fa4baa02dc65700122e6408b8bab014e2e540d580b91766123c02b805b1736004c0748ba71fe22e741aa82df032d03a608b8bab172a107407484231101045e0918bb3172a00245cc81310b962ebc24d8b9b035602943158169022e09ec5ce8355032f396c80e411797662e540048b99017604c402b80131bea3fc408b41698c5602945d98b9500122e6409885cb175e126c0d58ba702d2147c00880370e722e9497083dd173a10a413d861f18de0d2c124416997662e6c05d805500ae093c13d8880828b172c0a28bac82471dec5d040e9972a048c74f8657091603a45d28b9b07ba108c2a8842482472e5442480ab024621145d08fe7017243bc63f861f04a218a45d1402197421a9c05284a317662ea40b4820117362e7c133802082d3128c5d484a7175e2ecc0528003048e093c97d857f02cb0b5424390631df6337c00e9192827301045d7848d014e2e6c011811d09462ecc5d48139176209b435080471df21cfc3a48ba51cfa20141f184b90b8a2eb421985150a4a14ac5ca8e51037209341a592ce827309e42c68ad6808331dc0208bac8247029c1768ba3176606dc4a5411d81563c2c05e8b9902822e6c08e8dd7024504765cd811d176209e46bf8123973e39ac5ca411d972a02645cd826d00961cfc73e80bd17320d2c7358e77173e2e5c1e98d7f04022e8c185831c8083010429e814702aa233a08dcba5004a096c21f8ef92639045e1128b9c81db17d430d40818046) (q (ReplayFast.packedGroup 6 0x2822115c3a71bb21cf41ec4229953a2afa112c25f122d08864f6836b138d084648b825d04a62d7a0ffc0191fd60ac20fcc6f70cd507d6228868483df053444541d7866241c20d7c3fd0c1906b6205851083470cac07f8348833713845e0927f0a16040407a842d22fe3c920cbc0d91775064e1958b830a960e5c94b83ca82d30cac8044165872e463a0b1c0df16f1051600b8013021104e609c893101ba272a09cc0df01c22432098c9ad134612bc4cb41298c72106a08ec89f116d046e2528d1c822f15e46aa4007800e2fac5ec82b717c50456198917c81d31b5c36f8362815743c42f68192814f17ec2fa8664814b2b6c56e9076810b2dac92d868081034b2c46f809680ff2d045dc407d8cc648c202dc4e11bc5012e2ab850c8093006c30182a9008f1144343404580363774855404188fa120c012c0b500e5008e38486e522b1008636e86d506c1002645e83af1181001e0038d590576346a003c2bd0572343a001ca5b200629a2000cb95008e3bfc0208b9d004a2e540048b2b00422e6409780070002026404680031736008c98c8043173e1cfc1008e7d008a32b45184047800e011c98c8b9e808f011c5d18041173a00945ca8009165600845cc812f000202640018201008a2e5c4a98f16808f2b6400340419006001a012c0091c3d00860038001017a18ac5d04007800e000421a84971755001e0048b2b0d2a2e540048b2b026a2e5401280a7004a011c3a387b9172a06c45cb800700422e740208ba10002000c5fb8b9b0092012c5cf40498002026421f8048804b0094000404b84020112010cb9525d22e6c0fd80210e7e39d41aa822a80432e6c0048b2b00464ba4010404780020264004804b165501065ca8001017a2e640d58025813200247d68b2a800f2e54000809900122cac5d18025174202f45cc812f000e2e741ac878b1735001e5ca8009165600040128ba1017a2e640038ba31736221c0048b2b1736008c0008b95017a2e6409780c1175606dc04c824f24962e7c16c8743129900960048b2b25ea00245958953172a2e8c0db80091656000404c8e92800f001c5d14021800202640234007972a06dc0048b2b0696001c7488ba0800f25cc0004005817a0562000c081174e01f400084a725f900060048b2b00422e7403e8b95036e2e8c0558cb5173e000439f8e75025100060128005175602045d38009165600040108b9d04b6001c701402580122cac0008021173a096c0028bab015602045d3805b174632d45cf80250c3e3a6c73a873f000e2e9403e8b9503722ebc2968527012e41ac4374025800a2eac0408ba700122cac0008021173a16ec08d4007804a4c52002c081174e127c0048b2b000200845ce825b014a02ac02092f7196a2e7c002861f1c0a2e9401280070fea1d0c756804300fe3c52003c081174e127c002861f08620f6c0038ba9176602ac02092f7196a2e7c33a8085000640f4220855b08ca3e3c0748baf035e06d45cc8b97033605f2074c5d91f5d029e0d58b98800b001c5d48bb301022e9c24f80ab00824bdc65a8b9f0cea00845ce81ff010a000416880091656096c0018e9b0f361e8c75087f30fb20a6434b837b0d3e133423284430ab6058c0024041800200845ce82d1014a0024595808501022e9c24f825b18f1001e0408ba70836187c0108081174e00040208ba3010a2e7416880a51c3214540038b94808302045d3849f00122cac0008021173a096c0558cb5173e106c30f80411d362e9473a80250e7e23e2040c081010b021403e408180422e74413800105a20024595825b014a1ca203fc115172901f60008021173a002403e402180420bb45d1805b87a20002020d2751fb500860008009165602ac0108bab1d1a2ea402d8ba704de010202dc021175602ac793404180422eac0558041175e128490a8b9f176619d45d984a1000200245958081173501062488001014a00245958bb305aa4bec4a98efa8043000417880ab00822ec404b807f0042016c5d3407f80122cac5d880010d4e09cc25480a505e2000c03f8ba7094e128c5d986b7175e2ea44b2823725f6059203fc00100b70ec45d94041800200245958041174e016c30f8bb300fe09bc0048b2b12a64c5203fc6a50916029439f87490fce20142c1405b80822e9c00082f117360024595826500464c543a387b916862eca024c2cf026101060008009165618e40208baf091a2ecc2c682d5049a0d2c97d8e91172900060048b2b174200045d8807f00922eac02d8b9d05ca18e409c405b80122cac12e8b9b00922eac5d0805b014e1cfc73a8f831765029e0048b2b00464c52024cba100fe016c0008bb100122cac05586b1093e2ecc78884cf173e0b6c7858b9d03fe029c127822d173639d4011873f1fde2e642ed8bad028e0122053c0ab00022ec403f849f1e162e747888b9f03fe1ac45d9805b06360c5417382b51746029c3cd879f1d42209432c8ed117522e5c70c851508362ecc319927519664c0c2ad8597175d029e00480e9165501fe0008bb1014e1ac403f8b9d04f2491a03fcba700022ec403f80a70d62045c5d4811d174a0f745d992e925d9047623a84cc822f2e9c00080a7176612645d886b100b60f8421287e925da3a84127831b062a0b8c15a8b9f03fe1962074c25d1d35029e03f80ab1e162e745d58ba700122cac5d982df04ba) (ReplayFast.packedGroup 6 0xd7c11e86dd05d2013429e92ad073a0b7c1ce90b107320e849568a29258645fc1598091011601c422084a906371acc18d82ca8883414c1c3c3732096245216fca290a7a056c7b3917720c242c42a4868d20a6214c43f882d1d521d0c35a86b3071612a45c185cd063e1c441c1895882530fac25181290c6e0ae6349835e852714f4274856d07420e640ad92ad073a42dc2fd8c09063e4b0c22080910116070c890835f025208f439486b324ea3d9c8bb831b2162423414582c70a921c1414982b910fe3aa41c38958857310443ad8ce30e22172416f8ce719e20ae4666475b8e0a1d6c3888eba8eb735dc1318d1e852710443ad82930eba1d7c6c582631a651d7e2e48bcf1a020ae4669475d9ba209c46ca475b9b6a33d42e48db28eb33e344344757874e494216bc1b705ad1d561ce82208e9f1b9c76e4749a58638dc0bd474783aa3b723a1d08713c11cfe96187188e7b24541ba88a08e732ae455d9079157d1cb636e87188e533ee47a3471b8afe40da369d17313710386369892101c22272369c0e501ba230a34bc36b1371172e27485ab1db114ce1e6836488032ce460b835e809b067c1d083990ce213a41ce804d208225442a48e990d6e142c12484790a6616b437a82cb04020a6c069cd2304fd01361d083990ce213a41ce87010e521adc7b3804d080215b42b9924f0b5616b406991750e3218d41b2440187320e841ce86710e521adc02685cb0a8e1c0427484510e5a100419a81ad003510061cc83a109d21c04228872d0dba1a5c0cf867108021b4c38d801b00e21214399835f04fe463c18684ce8e6709e460b82ca8e5b1b841b2863521991c6e38080cf22ea0d9431a8e348b9713a4605871b0b9609240678882809b0e641ce83a10ce2067c394870109d21cb411c823d1e8616ac2d687190dea025c8bf804d05111cb633886b70e0213a41b28335249e40cc0d6803505091ca638084e9066639441b24727a49a493a38dc4e90fc91c661b2836323fe060a37ac3050616025a369c1ef1aea121235bc67f1d311a7655e81d5128914ce27485328d37375c906469789d216ac80c86f90e42428c349c1c3258519de05d827e8ce7411c290c7b106d9129e8ee8599211510760ad8b8086db0eb48f442b38dba1b6460b86408453034c0c042078a92386421784a70dba08a410386890db210cc101864106660cb46fa853d063e1074159836d211a1a545328a4513da1bd4290436d861e38c4862865f0ce627ec1b689d28ce729945228a6916ba28da159c54d14ad08a62a48e190dba1a0434986970a9219fc2a68e19085e129c18780951bea0c7c36f841d0d3638c40d6905922fe460c159908d112a08a45538a9d229240a2114c7090a7a13643398521144208a455f8ab7075a17ac4494673a2921bd4504452189b21c242bc8521101e205c4368dd50ce619dc6b8469b8a7a107452b8a4514ca15e453584d90dda1a6c2908813112e390c81b83ad13e60cc450a469b89b2204475946978a9210bc70c84a70d2b0c3c52746938a9210bc2538f51086519fe07a8101003519ee0f98150813b06a404e46798dda4352338c44d255d19a636d91ce8cb744ec77a40b9817243ba32cc5fb2505195e2a4927e8cab0b9c8b3412d825a46ea0b3c18702cd18ae37c85b28c53138493d4627816a1d8a087ce2f021d189637288708c331b9c82f45f1866a0d92247c48f0f69178e3838de083bb0ccc580409d813a07722edc2e51a4d172e084810d007a309a2cbc1b124c1163e2b58e168b1b1b5c80f438b87163b322c3c70b20bd157e0818e98879317341e4855e8b0b42dc1874583874a1dba2bfcc470f6d15ee2f485f10e4d15d608c8c828973160425c45518b5e1c72295c241041514963728b788a3f1b946ce45038bce183225cc3b3111d12d62a68e44895705848a5449d87a2219a0b1c6e502c50f862a683e0892f309c7ed830e8923079c2f0448b838605fa243c3291c390f8627083e10a1511fe05f84cd0bb911ce072818e888b403c5658691159d110e5668f0515a5110619880d31e4110fe37e8536886f16c42b887d10ad910d604b85af0ae215b401386d70db640bc3928c6b0d1110ae02f8de7058510a637d8364884f1b8c3728a3a884b17ec2ff82b28847114494584f1021600f401c8f3c880300f45ab42bd857a235c5db43e19c0e1772113c651044d0f7e154820a87b70c8c1a2418386c60d94176818287ab0bb412643cf82c2073c1d38e4d0f6249421d8ce4d0f0248ea1c7c43d103619e21bdc5ab13e10d662d584e916d10d5e2f38682869f011c36d8b8a863b14fc85e4225875a1c5a108c225042104ce097813316690c0e245835685fb17a437886d285ef114494542e9a0ae4742171c6f725950b7e5e9826317c90af602e88d718a60af462f42dd80c210ba16cc011002a042a16ac2ed0ef10b460469026857311b43058a32856f005400c91051692105a14cc9c1137a0ff44df429392be401c4ae429180763e8a136c68d225d099e37b872084ab0b7412a8b6484cb06fc0f9808d0789098614790b484bf0344841425b8b3e178c24f853884af1b7c1a442518cf61f2c1c0424b8656478489e4249a5123cca122cb631c9905f6066817c847700e486b42338dfa08f41b2835f23ce1b7c36e85350a6e463c25381c7085a025c8cb82e70463013c13f422da2d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f45c68b71172211a435384b6817b007c3f580c71d12320c6d183af1edd02d66ff853281533b1c3148109018a1e4428a85df0bca168c6fc8dfb0c4e00c42978e0522d217cc7a7846509760b340548c5119f22d4c5e681b10ba63c1a054c18903522ef45fc8c05166a04cc24a80a31d0d00c60b58b6680130e6402683a10012168c0bf839d021a059c38783870572145405a83c7231e0f2c59c82e7069607b416685e5031a11dc34280a901c200c40b081870272238c66e8cff0cea33e2054cc1b182630346168c3f187206a406580a9092a3aaa05ac399009a0e8400485a302fe167c1ce810d02ce1c3c1c382b9056a02d42f281ed013202dc05880bd191e04741d680e183a6038445a411d982630b461d8b3b000206cc169801f018e30e408e8ff7187d0476232846d1efa30d2063c4690b5902d61cc804d074205fc1ce810d0a2a37fc0c68477058e0b2405a8097059a1a140638c1b182630c461f8c21187230a40fe927c818f00c40c38ced19f2337467f837d0cea074c46240319926312465b8ca5198a049c5bd4009873a0e840868167070e0ae4026851507320acc2ee85df0ab606fc09581cd001231b464780cb0b2e11dc16386271c4236846ae8d211b3607f4018400987320ae40b382b30bba0e842ef855b037e0e74026838702560734709810d0e1e00241a580c71b9a30f40c58c0108ee0b1c6de86811ada19d408e40c7809a14541d08711187e321c0c580c7254230143b58477058e39cc6e08d6f06fa3dc20e6ccc319561c44662412b821a0734624812b182507362ef855b037e04340e6816102720eb461841cd83a6073461841d381ba037c4db41cd987a1c4461f4167870e0ae42e1804d0a2a0e841ce8399039a059c15985dd0bbe156c0d381bf250a48ac0e980dd0a6604346098c31181a30f451683a702c23dbc7e0859283a7239c464816119562e0c4604167839a0e1c15c804d0a2a0e841ce83990b4616840bf857f0bca17242d481cf11ce05840e98791021a059c60941d383a637ec3138b4b031a2f0c00f803d0212031462488791c421d141b980428b53172415c857f073201341d085a302fe16840e683870b52324a2e4c3990b4217240e645d3892a33fa2bfc04d073216841d085a3039a0e1c15c81ed017a15fc2e4c375119116b62448e808aff168c2d082d1079605fc2bf8cab0b530584898457fa26205842b1c3d1194907361c382b9009a14541d0839d073207342bb85a30b42167c0bf89d5117626ec0e78ab102c2273c64986291d8e0b442ec81ed0212036469383cb197e026406283cf1c9a31246528cab0efe0b4c1d58e3b1d5612242b141cd870e0ae402683a1073a0e6415985df0ab6072c0df92852456384c4ea88bb13762ac40b089cf19563d340e6455b817e07b42ef453389c2381c28544a7839647da15cc3a1073a1cf415c839d0a8e01341d08399094e0dd418d88d511ca231c6ad832302c2201c75491d28573151c026839d07320e1c253853301ca156c37c85a10e420e941ba88e50572231a2adc8f7145a38fc55a453386ea2352253c9cd1372274c71f88b8870f0e841ce873c8573356c19181612442201a159c3a1017e413c2ef404d87420e6402691dd0b3213a41ce82b30a9641047b3870117ce3d0c299823d05710c6e18d929301be03744e6431b91aa228407288b8856701342cc802d09d214d42ee85390dfa0fac6fe41db8a8e129c76341cd936a26ea026c04d0e021d520b3c0dd1145013602692ad14d50136274804d0ade16b42d485771e660e641d092ad073a0ad40b381cd0a7a302c28580d907ca0acc1c386b703b639448b590af0ab626cc18d89e68ab707541cc83c70aee0e74377888f12a22bcc37a814904fd0e1e29e8c0b01b21cf41c3844193720dd44634387938e0eb418dc1d50e0a1b9c3398619221e1f6c1b9815d091d0ace4eb836b13fa45040edcc0b09d2142c01e83e522fe47442d692ad01ea3fcc38c41cd82ce1c14274856f0aee3ccc1cc83a1073a0acc1d681db0636142c1f281cd10a6223c35b882d0dde1bac1c387b713fa077455c4387923e077449f431b89d215bc2bb83ad03b615240e641db8d7a1b9c72189d70afe24520e6c705039a45044eb41cd90a620b476e87b71cb9059e274856f07320e741d092ad0aee0ad42ad81670a7a073450890530e0a0ba41d6910f125a414c0ea815d0fb6161c25482f10d4a1ae43a1824f091d0736829870510a6224481b89fd13ae28841d6888f21620dd437588e904662ae20b3d0530e0a21fc75482b305d20eb4887888f0d8a1b1c1c082db02ce2a0c4eb90bf1275059e429882d1dba1edc92081cd03b624d40448b791cf2059a026c3a1073201347fc857702b64ab41ce831b128e2afc4f18a2d03aa1b9c3858edd110a14f43c38c0b08e62a6218dc399074201342d6857702b64ab4274839d0e0a0c6c4dc82b306d60dcc1ba853d13ce256446382330e7d0c6e1d682e90d7a1b0c72187c723a50ba61d6870510fe223c75486c723a50b7e1d283628567288449189b903aa1d3a149d1d523a504a659c82ca809b13a43aa83a107323d0c2b6853b07d614d429e8439255a0e741498b69145204a429986dd258645fc15982e90122022c0e18071211a0d7c11e90612162013418d84a905be3d742e981d511f90b7e8468386809b0e841cc92c30386) (ReplayFast.packedGroup 6 0x5541d0858b073200cc04b40a9873200a400f80090a7a48ac04f407593a6393448a4029801214f41d0839d005202f42d0908480530e741d0804d001200a403a831b00520e741d0804d001201d429e80a90aee02f62ef855b037e240a054c0a906ea235445088e502c2135c7ad836c80eb1c0429e84e11d8e036429a857700ea02a4373837511ca22840b082e8815322e439e81cf13a60eb40b08e4d0efe377c754829280eb3b6c8424029801214f41cc839d088202a41d0801f00521c0404f86df0dba0cd491585370b42167c04b80b70b16010c0aa80338066004c1f583e300e902de0a98157006a0442054c1eb0bca02ec0ab409f970640241768f09079500a638084e10c523b1c76d879101ea00a47f9872c805345d47a68109005245fa043d1ab1f6d00a61f18656801b058426b8f5b24a10026004801f0a9600342ee85e5052e167c0f58029010e010c3808155013e02a429b80b581d20bb42c640a987320e84019801307d60f8c1f780758d0211f402b840100ea0c1416540338732016c01991ab04860d7c32a8128813f07ac04b408783d6152c31487910cae0f8c04b805ba2fe021a021c39907420e74021865507962ce41769009066a4b1c165404387420e74904835f22ea485496385db059500c649189b901ca285a014c04d07420e741cc90ad00521b4c0b090ae805300242a58399009a0e8400f817f013e32ac0148bc30592158a014c0090a960e6400f809f009a0e840bf8cab19320e740068cbf12a2093c85685dd0aee17940928515014200a401190dd1d8e05245a58c4900860d440db8f96801b0e6402683a10012007c0bf800d00b6152c018858b01523ddc3b68bb5195500c62a5883719263b2c01840a98b1614e4481849f1a55016e0068399009a0e84004801f02fe152c09285c30a2a329402d834b18920f441eb8cab192607ac2c58cc30a7248ac70981b9201202a409082ed196e1dcc1e5849310562db202dc0090a96007c0068399009a0e840bf805b1949027e6508f7680b70f441eb8cab1926162c7bb401f8a964a5a006c0b5001a00242a5801f114e02fc09285c3009a145415a85391c26127c054809f058a0b2405e82cd060a0c1c05b805b1c02120c23f40b7818a368202dc15b0ea2033c06581fd016e165c6428bbd168a026c02d40b78ed61dcc750882b1da202dc6d440bd8a963c9c29c40b5801a00242a5801f114e177c05f81250b86013428a83990a72384c054809f1e12195204fcd8d1b06031c634400d8012152c00f88a70bbe02fc0ad81250b86013428a8399017a14e4709809f093e02a46de8c7b1e7e06d42cb8d670ee21dcc730882b1eee0d2c78483cb05da35340068f951b821ebc3488594813f04940268515073a48ac29c849f1e7e033c04f8c85036a157424980b7104620947399281168a052460680b51ef640245de82ed0ec9027e28a81250a72127c79f80cf059e0ad40d885970ed61dcc7108793105602dc0708d472502027c5c78c01029200cc02b8c3d049e399406540e1892a3732067cd6d18c6031e0da80c6819734d462d80c78aba124c7e18596818b359c6948c7b03fa4b242cb40bd8012152c00f88a7017e04942e1804d0a2a0f446d481b518da14e4709859701521dcc6d0882b016f15742498590816b32142ae90ac81533a34715829d0d05016e2ae8493226d007e2ec859f0b42168c00f80090a96016a04ece2f2589016e1d0839d02a6055c01a80bb0222005c0678097010e0e641e3839d00b62542043c7011cbe4b5202dc3051af1007e004804d07420e741cc854b0f220f842ec8ec71ff2168c07a8edb09c2049428a81571c02093c00f8c49192606ac04e852f1c0a187c02d8c9d05ae0d54655808712b5027632b83c700630f4c655401f8a961e4476383e11db617640ab8e010c4e168c07a84e1024a007c5e68bbd0062195c1e383d317dd00c612785150a5e381430f805b17ba0b5c778808717dd007e2a587911c02093c7638df907c217642d180f51db6138409285c30a2a00c42978e050c3e016c04e8233003d02762cb87711d1239843c7809d19b249bc7788ced010f0b341e5405b9ca20f3411e833a8063152c1f085d91db604942e185150cae007c2cb87731d121fc43c7809d19f2484c67b401f878e31b41e98c508013013428a83a1073a0e6415a82b902ce1c3c00486291d8e1e440848145002a0314066803115da312402d85331bf6189c05a857716962f0c649812f0146007c43c8e210e8a010c1748afa80b71e4431485dd0bca32fc2d1859f05a23cd43b283cb1a4e026405b8bc3195632945a582d3036e007c0638cb71efa11947fb8cc48063002476383a1073a18a408480cf0572059c3878387009a0ad405480b500b600c42708fd30c6610fa018c5dd0b3e1e442dd803080b70e8415a839d009a0ae41c380091d8e02a416881670e1e18a408480b50bba167c2d1876507320f2c0708015028a3cd405b8d27019e1e442e186b3010e032c3b08f7d08ca016c05e80031b56370c6c78c031722373c169801f1fed02f61cc8fd3084a49d2043c0990a2a10e4070808717fa300c5f48bef062e3f92043c0bd010e0d9c08e84691e061d4c40284b2823b368c1698d868197360c5c28dc11b7636fc139848e817b03840658489017903860d981b118d902f66418b8d1b8a06c424a80bc8197)) (q (ReplayFast.packedGroup 6 0x1c822c9c3672446006a2c8c6d51ec1162e24f859d0aff12dc39145218b3a1c8c1c48682843b0e5c8794049893e138c29085110912157410e857f0b1610545c581790091162e24f84e30a4214442ae857f08060f94042457f843a127c29084e30a2212241cb840b00760e6451b89c714b6264c10b8adf00be3f5a2bdc7410dc1158e325879c843b127c27185210a22103c24491d720b215742b182a9043a006a2b1d20d0ab914862bd852121e5125e271859d0a9a48f47b0830f0bba3cac36a8563092d15ee24f855d039a138c244857b0ae60e34343457b8912127c2ae81cd08b219fc2b1c2a90d0515763838a648a674a54520452f8a92302a290c3970911133e22883890d0912de24483bb0967454c1cb89c6894f115c21a449f8e12293a24ac6012459062e0c58a4489271be47a1448f8b3a177a244c70b142111de3848df088e7100c285446b919e0dc44f6446989aa1492231c4d702c504de5968bd7026e0af2221c6df0a2111062cc8f42887f307c0d2442586aa34fa12cc25916b110862f68250879b17bc2bd43538dc641d215bc96714c2193c52d4207830e36b2101c3c32509048e35086a71b2102e60b0879681071ecc8ef406794d2296c329896680b300dc1f18123084202e402c80671bae45448d584311bfa106c8d18095049a080c10282b70d1213842a4830f21463a640a4810304b6020c204800314d642b40c3906f06a5020e53590ad2192061c1a98a690afa12bc6e4406780b200dc1f18123084a019c0478057046e37741e68ddd0cfe081c286406787c6109431e842f09c2152404180f51ca2006a02cc03707c6048c02c8dfb00aa35d40478e27086210bc31d8237036a020c7c5806681072f04212406787c610c4217801b09da18ec713806701061a0c83380091bd5019e033856e884b3ee420b408387c610c404184630901108601b842100aa00dc2108057046a0f8c11e801b066a45442768431235640541fb898716a214f4075819f233110861f18037011e45fc218842f048218ec0cc440184e62efa1f0c567094a46d21dec7010a6e3edc36f8198875f0bd417f89ac833344740cc439193f20dbc4b8438f86560d8a1c3c3d307ae31921b6c6e106cf13c4277801a86a328041b7897a8677281c1d38a2a862f23fc1b7891e860f1c7c2e042dd940e0dbc4c042d793020bec4a741c18bca07042ee42cf8a0e3852166c5ed0d1644b2164d2c50c350b1e3849298858b024c22d40c380a207ac06142b9898e1ae2159c557032106ae59f8b4703562cf2150c60305421a0a149cdd70d0509ce1e983a507a22cc460a422d9bd639641b0421d82f207f627880d6824709ec4a486390032048c046824683a7070c1c892c2839b1804301867e836f01941874087810e384a0dac035251d03c607881a4836313a429a41a99b8a1a8c6c3418d8182133a0c5ca570a86233a0c3c445088505ae26086bb090202cc099416787fa43440d741398db21b74320413389023f8c23e412f89b205841c7412b8542180c90241298aee432c237412785ba192208ecde30db62e22026c6f11dcd00c619a80d6803f180c105400981c200240268031003e0e6408e8a21155205841ba90db11d21c046b58a8321ea039409387c90f9a20243c3881d09fe21ec3ba83f708d6017421c848314e5049e0b091e906da0e941e98abf0e4239342bb91190efd04760268a4f073204740b08a10823b0e64026803103aa047407284730f0620243bf8e3b1d520dac09383a5025208b40958d5b221214f42bb8902825728743398ab482530e64026803103aa0474239877f1c763aa409383a50df21c842bb9109149d049e8f48a10823b013401886e7073a0e6408e8a81142e1c240b090dd024e3e348f4412787321c041d291910e3e2a6208ec03122a600c400f8d6b21d1044618686630d6904260e88545156103760b0875681531b8c61940438dc60ef2018c39d138d007e1ce801f138d008e26b81610e16008c5bc85c70489007e0048a57009a293c07081d500621c2c00f86e7048900c61cc8a10803f1b9c1d0804d01c20e741cc80d901ca02a4018804306461c2c1ce801f22da08f41af83a5084102a6070800901b2039406e810903aa0e84026839d07323a640f888e5118e058482083430152322a084ca831d3223a2070c3a11259033e27081dd0189032e37c83e30b6610c2063c4af0d5d03162708e990a92195c33f83e30a1502f6330865a815308a40bf81c3170501d62188be6803f410474c90dc801301341d0839d0732007c054800901b23b1c8298f09143e0dac4f189d3122a05843ac4009803e02a4004853d1e1201341d0839d06d6278c4e9891502c221a43e687cf0f0e226403a84a7206d02a600f8399073a1a5a00fc39d003e0e641d0804d0012279c7848a6b075a02f42bb89b3123e27ec0b080a906d902f629e85df039602f406c8ec71362247c07290dc817b26cc856891f02c2148472640b7903e20743e78897052502a63e687cf103a2264848856080530f2c17386b8803f002429e8029003e1e441f0865707c6167c2188029003e195c004853d0f220f8c76380f50c52138404fc1dd0035010e0b08a8101ca274a019c21d0595007e1cc8029001214f400f83a1073a00cc05b8335013d00ce1cc8029001214f400f80a90b42167c0f58043013e1c0436f85370dba) (ReplayFast.packedGroup 6 0x95600584d70982303c1fb847d087211dc2bb891109223c242aa40b183f20e7c058853d04aa293a058c4c11222179422380b11eca04cc0098e1684ab0e7c005892d02c209520fcc4c11fd63c2435986b90532169c2d2842f120e19ac0fc80f78bf603da14cc5e10e461c7437d8d0a84ab135c43f8c0f1c760fdc2b2843924e108560248023098228441ce83a104aa08545274255898214f448881c10b4a07a435c421589ae271c496816101ca356c403880d1c761e242b08e4d027315dc57e402380462902070c28b06ad008e5278a110046109c00584d714b603843258a6500ce000c43a88850e1a1eac40587cf14d209544f6823d042a264c17d91df0c16085c27f89c7027248da10ac00b0e1a1efc442880b09ae0e744e382150c160a6427f421585320f6a070c4270046284452d8a6500161c343e7825513da1bec26b8215138e43fc4c9821f01c10a661d08532842b1bec26b821484ab0ca41d38757179205840708992843f1c742bb84aa8047293c2138a110016008c325806700064ad432c85fb07f232cc11e828b0e1a1f3c0ddcdd913d9008e26b842714b6284400581bb0df61c343e7802314c217ec1fc868308720a2c23b85770e4a0e9410f83808047002c50881bb10ea20ec26b8c5d043e3b9c3788a451e12295c12a8023125a0e7c4e382170531095612a89c7042e14cc14cc3a11325095637d8214843f1bec26b8323138e0856005871d073e15dc255892c8377135c00581bb0e1a1f3c10a8dd9051649d4530421593d20fe421c910b08ed06ee26b800b0bd227b419489328373408c10982f50367020c41f412d85d6082404d925881731a1424a8682809328dc5278a110092296c05c8a4103663d442bb8a65025a3b4a0d9c42709ae002c0d98a6514c217ac21e8bdb1eba3fd41bf86231bd906ce26b83fd001606cc21e85eb1da63d242bb883510761c7471d884b0dd2441c33e837f10d506ce005929914b902e6520804903661bdc2fd83f91dea02e4704809b0cc23dd20d9ca5b07fa0124213800b0366192c35984a9037210e475341b98d661ad439b86810f1a1b5438f41b387fa002c0b8c8731072191c530412d8c96196a024ca37148229a45278427009204b40b883fd084e002c43f8875109620ec3fd81b314ca10f48a786a108dd06ce1fe8f4914c905c65238a5909ae442c6f9412d94b605c45344049809204b42fd86f70e3a1c7c0e3856919521b82096ca3714820124332800302b610443878a5b07fa31d40b883fd149a297c096864682e30ff4044412d907a202c41a8e3b09ae1dd47c9856109fe10ec28d81b9025a1dcc41585951a82170c2648db08253005427940b9a56a38241fc409b8dae0f8438e408980160d4c5304049946e012470480890bf641f495a866f047a1bdc7a882d50e3d0226024800b0112290453484d70872109c0058a5b07fa217404d8a51110a3cec23b87fd0a7a04a2024c0490d09026e0058352809328dc02483f9001602241fc86650006104421380b914b6061404d8a0d131e058402f8cb119762f14233874b1981026e1fe8cb102c2026a05cc4270016000c52d80b9147e249c51e898f10ea20ec81c8217073e26fa05cc3fd14d2002c1a98613132224ac10b839f1385026e1638a0e80930a2c0708049145e282c0b08797073a26f2024c0e107f2002c044828b073a0122044ca4714722934524914306a5012621389c7009202e450640498016135c0728a6314b5011e5b481710db60072005c00b005f1c14535401d88a2011c1c9857080171574024849f091200bc2fa800b0a424ab4822400b805e17d4024849f0b16002c32e8683255a2dac2a78e190c2e2ca458e86631afe2bfc3168a60801700bc2fa849f0912002c37b8b6b241a16cc2d585671c321b8419892b280170854244849f005e007404d8b130b5631c458e85b10b5e162c2fa870b0e0a2dac9068b291f5215ac30b82a9054e0b8424c84c915de19b404b8b1f0366093c04c894b0112002c3ea8aff076a0d2c126409b8712483200ec215096e2c4c591802f0bea127c5948fa90936127c01784890f7a03b410a8b230376162c2fa80490992441458f8593003a00ec01b861715ee2b8456a866d0136093c77d825505a62bfc13c8b10842b162c024849f0a9e1be42d585a8805f16ec01740c99482453452d402f8092162c24f857f0b5641142a7802f09121c1c3828c710b5a2c7434f8b2907360e5c24c810d024a12dc38f8b131ef21b5417086830d322b9c1c68dd710ae2bbc10f8afe805f162c024849f005e14f482284e90df216ac80c837b203615b41f584a3086249d46358724805f162c024849f091215fc2d5854f15c6171c0178ef5071249d2017cb290d3e127c2d885af0b56012424487070e0a31c458e8499005e004400e82150d0a2c1c34181f50ad60b6c36e8411072a2bbc34c8b1b07760f54064885507ba3f2c57f421589321c2c38482a7071a0e2404b8aef162602640d980c905c22cbc044402f809212241cb839b20162ca424f802f0dba1b543018fa30e3e2c6c1dd84cf07aa2bdc14c8aff042a392a017cb290932012424483970736402c24f86831f520a9c1c683890822025c5778b1316362bdc04c81b301920b84017829907ba083c73845c78092162c2a785ad0b771bdc25b871e8b671bdc2d445ad8006199459245a9896e))) (q (q (ReplayFast.packedGroup 6 0x2e609290f3025a02e452b81cf14b61b8c0c2812503e20164005839d1326467c1bb87dd12ce06cc956862b00161c343c4887f1d5228440c28a4f02c209143ab877d01b227b402e820302fe241c13982e0836704b40c280b914b6295c005919f105a073c37181250046062c5228edd24760dc42bb8a4f13da3d447fd837f0df607a205cc12521e604941ce821d025a061452d80231db6049402c8993142229140e781b308d61bec05c835309c648f42ce838486a7299437d92cb030a293c26c81f9146e13047ab805d06a615dc40a43859ea207a60f4872086a71bec390891d07861e9a0fcc81b1d6104b6092835321e502e61ab81f90e3e1c7409680b886a70e7c49641b382b6058421d8a4e80b306cc02c82d3872608820eecf1b0202125a0d9c39700b102a608380f909c244fa02cc1b30152008c0058a5b0dc6119c5088a69125a0b4c52b81d5110a21fc40e8ea9033608844e381dd149e05841228e8f23d2036452283a50cae143c0aa805906bd077600584e31816309c07a810107ee493c1a991bf03ba29820cdc1031816293c0b08e8f0eae29140cd89ec85a728440058edb058e291452784d902c212ac43f85771d521d5c169419b833635aa163c4e3181648f42ce908a8153296c37180a90a7a06cc011892d043a15341cb822114ae07540058edd0aee40ba054c0230152152423881b30a7a002c52d86e3125a28445348a57148a075489a8edd2096214c51b85770af21f7452784e3058e2da418789ed14ca10e437d83851eb911ee1958364887f040c5dd40a988e214f42ab843f21e6002c5348a5b0dc628444678a57039e3b740548577073a1f744c9858317c111c6011854d08cf296c21f846b21e629a43718a11119e073c1ce899305f640942c3443f836624b221dc4e3247906fe39181bf09bd10de047809303d9107e6798cfb19f10a662d3872083670e6c0d941438286338212ac3c11de906ce14c839f04aa284452d8067000643cc32581b30db647cc11041b394d2008c07e80030c9639142888f8b07420fdc95a83eb1326299417d81b319d10416082804487bb056c3ab429987ba008c1cf908d083e1bec87980fd14d2095432580670006295c1e4823d0a2219641fb8a65053228dc08290ab05b745fc1b242998016217421c843d0d2909561cf8a5b004643cc723841f0df642341ee829909a6138c53489c700160e845088a57148a293c1f58993064615e416d90ff08ee298412a8a64853343cc07e851107ee391429e800b05320414855917f0dc2179c7454299801629a451b8a57095e0a6489a443583220c3a20fc39f04410fae1da89c687c30a14633828087bb008c1d8839f21e50f2636d91f2824f1b6c36f8126876b085c4c943b1a3ca12d407e854d03ce144c2f285df007611ec2b4843e80f302cc03c439580be2f320fac53d2181008e0fa89c700460dac4f683938df60e361dd871e870b1a9439283a507b10e0619883bb17050afe0ea882d24750a762ce8b6883eb0e5c01141e9838605ec27887488377167491e915f0ae106761fe89248047290401192ad004606740dd82bf03d20e3450884270016411452d8a4514ae299449684d52096303c5bc84a907ee14cc23e89c708720e74824828f132507a622881f507020e1421b829d03d2390421a438d8b3a13047a88911123a124c2aa81e30e461acc35c84df061219aa15fc023142206ec21383a1073e0e1452d899314ca271c14783232056085c5e487ab07a20afa1c2c45103ea3ea410486d5063b0bac38f41bb9482109c01181bb14b64ab4005831d10e50e0604a808f0126129a18ec809146e291418e8a5686ff1c8c38e86d70daa1bec2b78c6b0d0506ee5088023084e0dfc1ce81ba86ff008c4e38f610df6454a0ddc357043e06ea1bdc5ab0e3906ee4c9800b10fe3aa4532828f03750d5e2ce8f610b221c8c36b86fb0d0631ac91e434f82b64062170c47107090b6e2f486f11ccd0aa61478250804f009c2b8419d9422008c2138a5b033a29a4520800b0552295c42988730e1a20b440487b305b615dc2d59045148a17343db8fa5095224b41fb848509a20e8402e8a6513260a3c16042db858e0b4e20f89ec858f002c43f8ea906521d5c6ec815b051640642b7834f148a134c8958a6485530aa4005887310fe3aa4163821f13d90b1e00583290eae37640ad828b247a0d3c2698a650bd6216a154c6e91ec10a5e2ce8296833b0674520429987ae309214bcf6108fe1b5c84f419d94b60a5c5348023084e002c4398809146e032452b885d063a10e40ce8a44852f29a452d8023001603241a98a610dee3d8210fc6fb1ec102c62f483290de63b5c3ab40498db21b74196871f1c661a0a011ca410092109c50880b100460a5c52790450df2002c26b821f12590a5e527842709ae002c52b892d02c2412c79d887f09520fdc71d92270ac9095621c83f8842b442c2554023949e0124011839f1422085405884270016095429e89c71326411487e83230c56296c10b870d10e61efc41c834501b213e40a98ce90c22184c0ef8a650bce192c960425589ae0e7c00589c714ae3cec43f888522a60fdc71d88310df63b041e44215816228441ce83a1149e08540049044842b00244e38a570a6624b452281d5076102c650880230092109c10a80b10746293c26082550a7a179414b81e722b9) (ReplayFast.packedGroup 6 0x151c10e83e307b916163368f6c8943128426645278a4e16123c7c75f12fd1e362fd8257a0ca095c00d478b9efa1a023c1c66d0c2d15d626485748f0317cc2b54575919e29144f6877b0ae91dfe157820a8ef729a451b84af14ad1dde925920c8eeb3ae44d7477391ba23942c488f68edf03b48df8f988edb49d4906866a8ed338645b547658e821a0a3b1c03d0c651d8601e84168d4b005c009810a80c3018400d425d84de09a412e8d028247048c6e78d8f0d4a370a08cca7f023227da3afc96b087a25d23aec28f0d6d1d6e47b8abf03a2251a3acc28f13351d5606f81678c9a17a40b341b18e02152c0d84753966645fc7a6472d89c61cb41f285728ea30cc4338917e8e9f326c04f42c78d1e3a5a0eec54d03ba0b1a3a5ce7f00e6130c2f247499f8e2e2407a810116651d1660883488887110c1a44743895e376a39fcb871cfe1bba33ac5f30ce91cde197832d0c361cd6202840d003510763db841d208d1cbe37b863d0dc101f603e86dd13b91cb627191a11ff51ca62f98fd28e333ed430e47158ab214da388c40723051bf6331890a8a6714cc08545c785ca093219ccb890b8e3f1a0b9c33902e5021e2f9808689131b5424440cb81964542181c0a3060518f636c863c8ddf130424242cf87ce0b3a369c4e521551b1600591328d7b1c2c25546b78e0e395a122c70b048902ae34880aa8d4f1c1c73d42fd8dc60bf2124c4e904911a8e8f792da8d4309e49554699865646ba34bc0392025134625b845d0126044c2684305860a0a0231ec6df0c7a48f220ccf2f007a106234ac093097119f637b867c8d271b8479785071abd1a262708ec70c5203e489f406f80de00fa33ecff3096517f62fe911e8cf30d2436f90ab065a0d4c0d69182853f14f42f28fe0835313941a94123824606a211bc237053d19d637b836c8ce713642c484aa8cb7005c22e429f853e082a32ac70708d116d62da8b7c82ef05dc2b946478e161c1c4ab462587fa1892321c6db25150aa619482a88c7b16740e9872082e705cc06b463b865207a2040c6270df60a642a68080806700cc144430b86160144144463787860d8a319d169021518c600d8b332239080e101862b0c4e4b5c04b462d89da16b2313c3c11ef1188e6ee850a8c2b223433c44b5896a37ba2f7c0f3166517661b3856c8ba737742e145c9829617722e3c5f70bf20d4a2e1c67f19dd16ee2fa91748b6701fc46c8c01171e32148fe8cc283133004661818919f916be6bf8682827f04fc12343b987720d7a2d6c7010c2916a60a9815500a2410a2d3c64b065648c22cac7e300c9162e325861d0c2e103c599457f8c3a10145a4456b8daa15a636e86db0305158625e86ba810f17dc04344bd898a12f404b455d811e024c0f945339c6a45a214cc6fb07860a621d8c39b076114861d690988a370ff48604517887a43da27cc0e50a4913ce4838097098a1aea278ce3522e913be310873489bb16040ea8c4a89b7138429d44d19ff6129425b44cf8c061a0a104c2090d0912e65fd92531ff512de271928a8967377437044a781164492251c4e30dc1127e1e08096876f0edc1dc8096893713bc278845d1e4215c224cc0131a090d4e0838352892f0e946cc44958926143428584030cfd124e2728ddd0cfe102c28944918bfe1b6c2fe867f0a190a4623e82910901122636d863b0a750f7631483dc88e349e4286446783c6055a21dc64b12150f7620a8790876748cc0278284870b1bfc23d410581fa0412066c0cd03010e0e38290b886d7008c119435381f2006a180c4d502c507f60b781fc85df0d9c12542e19fe647ca169c3ad0b02312a139c2350509095e275913e84430334085420f9bba11ca096c4b301c327b452d802314d6038452b8a110dc60ecc377800b041e12e443f888f149e2914754857707ba30ba070c221004629ac5088a5b0dc627b4235812d04ae0384527425793da0ca41d986ef00160e744c9887f111e2f24754857714ca1d5c6ec815b05163f342b7421d8a8e1e4210dc4590d0108561478714841f15f444741f9820611aa070c02314d60ca43778a5b1482109c00584d71bda21fc2f58ea914ca038493b41b18b3206c20f4c28f0099066e6b182b081730754058c05f014902863718e8a80b3058426c81f8809b10f426c81611c7a1592011c02305a60e5c011ca5b0172233c02c80230162066c05083a3132628444e383230016391c522822106e6259c0f48a610bd2013426983be83d303f47a88661079208f472285111f16190a050c9c714220e841b98967061a02f45308221138e1b8c0058a57125a21fc71d8d6b148a3a3c52784e306d61b8c38683730f1221fc7548c33108220b443981d5064617a437883011bda0d0c10d820f09ba136c48281950e5e056c0ae805d1ff60b2c2bb828b0f6e1f6c5fa851701421e844a58630833702c405c88cf14b6008c52b86e3073e24b40ea8a11001630cc43f882d1c763aa41ce8993033614f42a48edd148a15dc91d8f51149e29841bf830f0bd2299421c92668163008c02c80b9119e296c76d854d07622914163892d149e087450889c7064613640b081e90dc6002c10a8a61233a02c417e89ed0f9e1bec1c18795259602041d2828b120e08e4177421d804602e409688ce83d3169c45341b38aae302a096c10304ae33ba05cc125043a02e208bc43d022d)) (q (ReplayFast.packedGroup 6 0x19941f0487d88063b14020487b8df621e63a088778dc20d9411a8ddc90e30cac211834888831c04220486f8bf64aa240dc81b2226262c4cc9163133921b65ef8169047247d48448c2e849b15dc865401d803a0932397c63d091e3d841a486d7005648f22b2c9f513ca246c0b08564897337ac93a424d8b3a164427187b10ade1cbc332824d0507044c0159255155d09365fd84b91f12105404887d5049a0a0a14ece1901ed00762ce8591053a0074859418f839e063a435c28f11e121a61b888b090cf064494641d9839e076449d485d958629d45608ac723b62aaa42dc941120a2aea384c7050e122ad242ccd5b2286140229cc53d0a72457242bca650d22298242ac741094511c628584711e9d212651b843d149d21163728e96907f17d4105876e82df05bc3a044638f4a118a41acaa711ee2a642a087f08fe717fc11b47f18fe223da3b9c54106011d86548899b142e3efc4fb472781be266a388c7f311e91c0e4768a851556288c71f893c8d3723dc45088c711ca1dcc0b0917a8cd319a428646958d2a1c9a209c4c1090a32e409940a78826029c03e883e8cbf198c5e54623897a04ca209c0a7082620fc2e3c9dd0dba0d22294c349065a171a0cec927033a24a2209c0a7106a104c01e883f0643198c4698320899f1a943b0441791e223bc48088f68827029c1cb89df01c1102601b8dfb1cd201520f6c1c103da1792154d1c906310a4e0838622814f0a4c1cb8bb5106a0e740538a65030e29844c989ed142217b415443c79c1a09fa149c397176a002c41a83c7073a0384076861d030e192c4c98a69162e3a5a0edcfa3082e10420c6c40f0e21029e1ce839703b617d40538349065a0cbc32f40a783b62dac01e81db0bea029c41a818d073a0e7c1cb83e5082611d42258451052638942f285e1029a15542948762852717d414982d90d060804152827f0faa3c4470685e50bc2152c8a342938bea1a6c42487b683b7029c41a839d072e199420882930692208c3b040a7906a06341ce8397099e029c3328409081e101c8c183490a0e20a41a986e1106e1c0c0ed878a899f20d40c682930692041c081882907c2171c6eb84ce85270e741cb86dd065a1edc8e48293050120f6599861a90573074242482982061424712882a88bf117c92a87e7022617547fd47e981220b443f4481994020dc447648019282248c4848bed128d1cc6511828f1349105e20b86d503fd1c6e6ee8510831b20640c683490dba1cdc38d8835072e0f1c414471b873a06341a483970dba0cb419788548b7b269c445805506aa1204045808f094e100c28381130e610d564d3888b0909063641e8397073a200441e8835068e20641cb83c7073a0e7c41f879d0bea03b42068405176a2114079801b10ae082c152871b13da0d541e3883704fe1a0470687d5031a11442de8ceb14ad1c6e1cf883d0016206441f80ed01b20fdc2fa853d0d021144860871a86ab389413e835490af375c3b248458bea0f1c0f8855921fa0b643db91c91af120f641a8819072e0f1c0818339020e03e433283e11bae1d94414cbb5040d030660e83190182121240cc397078e20f45da882910891a5640c92430d2a40d241ec83d06920cbc19686dd072e0e7442ac0e10cbf1e7432f80ed0d361fec3db80371093472413f48478d3608c43fd483d872e0f1c41e8bb5106a211626481870ef6369a41fc39701c120f61cb81f901c217d4076803d082610c61f286808837106c21883ef0d0120de04a808f0d060c64100827e906b0e5c414d22501c110964148a14870f2a4454c8d6915150d561aa838707ae10921aacc4d06aa3352419d1c704fd20ae44585e4905327cc4cb8fbf14f1209e5488a8b0d222a62412d17914591d665488759142d206e40d8a89150d13de43a90c1181e20ec27b48238c0207fe0ff844e904343044fb481f80a2056240dca97151a2a4a40bc05103d6055a40ac7051dbd1c6e541871b150215f454c481388b20fd238dca83126a2a6438d89f690232a0c54a84af14d9203e3328003030e36da103c6650006081a402ca23158a2b1c8b18ac090071d5c54081611269171e14485c7050920064f68a6b148228444c98eeb14c91ffe50c91e3133d1fee07687f9a37e1a023fbc6d30f62493c22990348feb23d44778ea511d91fce5528a95060225123f8caa715320c044a347ef916622ac4578c4511591f36048808b0f991fb65668ab90b022a823f5c37113e51f6e3ed892e8fd317042f047e7832212da3f1c6e317911f864a089231272247c4848c61125d1f6e50a89f3079e29c23ecc6e3214d10c6218841b012a08223ebc66124ea17ec8e683f8810b46fc04247b1802e1ec23eac09101160c623e9c371123d1f3618c929a80b323c445088dd11ca231c47688d100b222c23e5c9430a491f2622c84b68f8f1c243858a1c8f7b19c400d47b989ae3b9a3dbc2ab0d051ed649a8a81142e29b40978a7e8f63116492747af952a23d44a28ab3156228aa3cbd26d0f2d003654a8a07128a2acc0068a2a8f53287c8608a7f153224d45408673142d113e22786868f4f433c2b747a38f4626ba3d2c8ef1516151455c4463927e23bc545846315591e8e4a3875b016229f23d0c48904ad1e5e5568d5b15151e562578c248213251454a8ab3145623d40848abc87bb47c46e8421d8a8e087479783dc8f23) (q (ReplayFast.packedGroup 6 0x76408b86e310fe196c2f1884b014a017c53d8a77142a098453c41199776012e015801d0096058c06c8a1b1fc2046440c851b0c4904667f080d9073a046494383cf13be126c1fb88d5224e231a0b1c04b005600740b1839d01b24a1c1e7849b00b1058e06c810701f22ccc4ee8727073a4a1c24d83ce809700ac00e804b073a058c2e3805906fe0bf406f87d282c73f8450d87270fa60dc44a18162809700ac1a486df00950dfe28f8059079e1f6c17e83fd128613fc40687890fa6073c307402b804600ac1ce837f0b8e116687089de86ff00740158a1b06fe0b6494382b102320cac37d844384f20d92026ca1b117e1f2c3618a91150229fc5368a17126a1d64026427981b215548ae810f0c3a09e45eb899f08d2266a08cc6a508c203640df811922ba22fa1bfca1b06922eec36e861b21c60fdc08c915d110a248c6c0402b873a00ac2e389dd242203e4599402b80560cac5dd86fb085208d4149810701f2141459986e080570074058810701f22ccc30d8509105211fc015807f119d00ae01588ce81630d240c68442803b00741a3837f003a0cbc19686df016218f492784590036008c0768037124d0dfe00e8347088606340114307978e21fa058c01d065a1b7436c839d060e1a0a00ec01d004603b48708348803b15041ce85750692036494380f9020e21ec3a0801d0d06375c1bf401d803a07c42b680b90fa602c43f545758a820e743d680ed0ede0d24284872f031615d22a0c3490a821a9449080228a830d2407c810710f60d2407c81070e820e742a086830cee1a022a0c3490a8203e408386650eca375c1f0454186920e7494380d90bea1eb439080ed0ede0f3c28488e308fe07c424d80b88a3f2a7c47687030a822a1209bc8ed15562a1409b851e82331b9408c88d4917f40fc3e5887f15022a445368a8b10964452312c625117d146e3f5851b06e30dc44fb486993ce28044c489fb1d622812312c8c70652189217ec7c713ee2a0453f8a8b150a285c3b090a906521f3c17e41198dca2a04548811914da10f457246f38c2233a42f48ac88c4b22fc46888ef11ba235437985e909aa189222fc45f096d1c9e47a88d111de237447288e911e213642bc82cc87ab0f5438f465b83b224dc49d89390a86426a2f1c99f1342268c84a909a8adb21a44c4449b8fb607c43e980b183b202c221bc7eb0fa607645e68c1b00be1c9a0ddc59d086e126c0dd856d0cb63c822ebc909128224fc2f1893c855f24fc326893c805716941688d271c4a00aa05cc8b111a2228405c88e8837f2b3c53d8a07154a26b44a28ab30c7628aa09bca850a8a2ada08bca7515562a7c5618117156d00ae21b928701b200ac09b81bb079d04de16881bf055e175c09b49338e161c1c5134931935604c495f89a2925726ac02189a49253396438f492783e204f44674925851e08aa09ecfe10279248e4a18ece82cf265c4d4899b02ce26923aac8b1132e24244cd90fd0eaa2692490cd5f01d91c963548e9702611c8620380ec860f0aac7198091012a0c1c39243cf931a22c44c48909079e268219dc33b001904f62a9813c838b05fc0e181c50e410b1671982eb078a006416247798ef21c7248fc0f302d2016c11a825e811f404c01c802500e611f4047907e9237481400d4917977603cc46d49158aee2052250c47f228e12840f648378db616b4784855882fb00f42aa915d05b2108c34087b708ea11e4225808d01220b443f4805502f91e2e01e9169113207fa3b7cbbb01da00f41cb878b020603cc88288b50edd1e2e1958bbb01da17d434986fb007a1eb41cf90e1115e101c1a9878b011e015441b490d880e0d4a481c18d210123f67978fd491f31b64340863d24ba1c72473d2ad0d0218ac7be447f88fe024c2ad48e3a45a1a0246fc01b046a104c13948db8e020cac44c801a91b303cc12f48d78d961dfa107c107041e0d4a446c10701f22232209c6b104fd0fbe1f7841311730c4415c43ef80e602cc15c421d8e020872016cf4b219a00b212fc7010656068c5ef91f50332097c00d83ef0a7509267a590cd04910d9e1b387c88917122c1af417d82fa16ca06bc32b17be05a445c823901e613b406b83972111204e1b38812919b1c041cf839717760b6423d88b50d0622f4260841b0ab23eda2d9c5b70b6523263428df7117920ce3e48b8283df0d9436b8681237e142c0f78833118122be5dd80f9020e1d04195839f072e138c3d888af06a5137e340922d08b6024c26f835e918b1b6c461c7c9241123061b286d50d0522f635c82790d6522ee35c8c1d03b612120ffc74103fe006a45cc1a3065605a411a8741033122de45a87648b9317242f048b59bd622ce719835e913b1d0444e86d72516116400d88af846a082c15288ad86be1f2684491f50add086e3a0821b003519de6f585b10612471c00c88ac8b631ae4445827e86ff041c07c87410d021d941cb87c906fe115c1a985b1054a241c04b86770d7122b6916845b0e46024c26f429381f2041c00d8f2f052522ae11a909d00431f548e58ecb0042082a1e0c6fb07823af2452c0d10b59228e11c91c92139227e1758682913b0db444cc23506c9225e37d8f61255a3f8244acdeb0ec9224e1aa80c10511223643e801a9113451c0f648839776040c08381ff1105221e5dd8103020e1bec1cf832b10fa220e1a982351103) (ReplayFast.packedGroup 6 0x6ee5328a370a2e293a0d7c8db014d059e27081af234d008600280a7003a0cac0268f4d01f2041c3a0401d803a0014010816682c72dfc95d8bf2804300840d9816313be00f432f4163800a029c010801d073a06cc94380d9143e058c1fb861b22021b5445a847b04f2068c2f74163830e287c532840102c5029644485dc8043001400e81b301f2041c01080a502cf29ac521885702cd04268f885b703e20422097c41307c1029659989dc804300140d98107020600741ce8021010a036494380a5030e000c3328881094234ec60382ad0a1235cc6db82bb0c1226ac4cb899f131a242409789a08043029c083810301f20e741958b330c36142448684a1046a082c8f885b703e2062c0108e59234906761128aa2810b04dc42e401d800a029c1ce81b3250e0364042876f065606740088013034622d400e88c91181067600280a7073a1dbc04281b3037607bc079819d116d08a682287a8833b029c1ce842703de03cc3a080cd250e0364195823504160a9411482731c4a05341af8b3923ea229c8f8819c845307bc0798741003208a413e90c308b61a02114c0a700320e7421381ef01e61d04066928701b2237c340845b245a17248f8854f0aba067682287a9031206720f7c0a7073a0b6435288b50d061b54464847a8377001405381b3073a4a1c06c80850ede199400e80f30e82032c45182850502014418c401d8aaa128400e41b3800a013208bc6e31ebd021600280a70656013407c81070e82021443b41098316076467e4085800a029c1ce804d020e040c07c874106561b5c084801b010a1a0428584550aae225408b416794b629ac5228a4f0dc604f62c48814826f4174563411783de1fa415588c08213006411a820b054a137a065c23504721eda026cbbb014d00161ce8004801b07c487e8559017207646794005800a003401186f90b8e277c33189dd007a234c36e890d01d5007609b80b8801b008c0b3804d003a001437c800d06562eec95680d9250e1c7c1d280cb2012068c07982350c61032e49981f10212156487e80b903b22bd44988f7317c100360b3801d009a001400680cb0b96045c2ac40cb801a007402681670992001406580ff01e62ccc08b90df0c3613ac37c83e30a6d045e07f80f31666036437c853d04a2186a065d28701b207c42ac90fd0d4a438405c846103b2107c3ed400d800a4ab41a486dd0c2e0014026861b0196192c36f816712661be400685310aee04f419d400d86921b7430b8005009a0cb40d9827d02ce1be400e86df0c36032c38a8f130c96438c1ea819b045224cc0a781170a760e942bb813d001906ce37c83d50f9a09fc667871e835f17dc2fc83531775059e002802309c2059c07c81071666240c30d4167869206342884137884e1f1c084813708c6214c44288750eaa19342f48863101620ec6ed8167102215140d78a7282cf21640b388111bb5013600280230bea239c076401d9e1200161ce804d000a007408180ff0cbe008a026c01d000a040c07980ff009a1bec19581ba809b06cc1ca801d000a040c07980ff01b24114011804d050620f4128c93307ee03ac41090c1063e2a445458a170eb22a542f6868b074e0942141c6d70daa186c9459105237d013602681be8367001400e81b30df60cac079810301fe06ee075883d004506ce1ca801d000a040c07980ff01b20a0c0df82a9166606cc30d893307ee03ac18f8a65037617b434587b508031b941fac94320e506ee0dd8a24836724cc0d98c18879f1de438f4395803a0014079810301fe008c2fa80ed220a1fea141c59d050615bc36b8f6086e31f1c511893d14022aac1b8848686ff221494c87fd08de29da1b8ca23074e28020f4ca751586288c49e8aab0162058421e86be800b2eec00240b18e622b0a002c005016207a401142fd89c61a545fd41e986921b7c36c86dd065e186c92792430e3902c605885c7004506ee49f8aa1155a29dc0f489a8816300141ce80b103760aa650d8427037e0bf42eb887f1d52212c212886905520ff483a8a2501ba2ab2154cac314463efc4d241bb81620e740028a1b069206fc36e86170367192c09e4163951617b43da413d94c2264c5208a650d16211208bc4010fc102c60588022800b0e74002876f0045012e409801a80572a84545853f15710016011802b073a00742fa87ad01da1e741a488f9220a38bc2a78847055209f4002402b804603b40c68348803b045c00e802b00960cac37d81190d4a0e7494380d9043e07c405c8553027a154422e81630a6600d403f41638c86277209ec02b003a012c10f832b0df6045c08c85531fc203641ce9287017207c411681d915ea33745e68cd1057624c208cc4d11d8a12da08bcbbb0097012c08b81191fc2154c1ce81f101b24a1c05c856d0fa61fac0ec83948233012c0158117003a138c26880f9020e12dc00c91bf212d02e60f880b8822f012c015801d0376123c2aa859d1ff6044c0e1872280970e74015801d1266012c0f881b31fc2154c08b88190c4a10dc4d3813c822f0d2436f86dd065a0cbc30d924f124e00dc8df404b805618f41a4402b8232036402586fb003a0e74195822d0056045c16c86a51c2a1b8430284590aa63f8450d81090f9622fc3ac8b04822f012c08c86fb065603e40838429046a01841a98ddd1d8a3cbc1fa85f70045029602c81f11436))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc2d3829f0daa186c1fb81bb10e621fc43a88091bbe1cec0f1881b1529052e509915d0aaa1fc43e58b2700a9032e0268021014e001419c810702060e743328881046a08e44498509041d0306001866522ba15546e7401d8042029c1ce80c10e02007406586db04720cac38083630796071c20d8be68183001401080a7073a0cac026814b02fa063c07980ff0e82032c451866503b60304140418f884e0364509842303de21cc43f818f106a20246ef8797151e1a3c74b877482fb0084026814b000a029c195839d0696093c07685f507ee10340be80cb0f1603cc41f86d703320bdc06c81bb0451066606581990faa1a0413f8475029a07020cccb3906bd052e00280a7073a03e408387410672220a026c0210099048e37d863680430084091814b0009058e195800506ca08d4446414b86560f0437d871f078612f445e83648247048c010807d0045048e0108023000a07841904021873a0014010814b02460cac0b481a3046a2eec07981630332006c0ff90cd07d201020b1c1a30656245c2fb911e8247052c95680210296048c01180cd01e603fc06c855f1e120d1c3e38b330c36428c1fb84d31422058c37289f7126a2a0454183a702c20754575826515d1058e439870d10121f3c27f880313ed048e010812302c5052e010814b000a0aa43388279004603cc0d186fb06560014599861b0f1608b448d42a982961bec010827901e6040c011829f83460cac599827d91fa186a13ccbbb029509ce49a893718ae24ea12fca9b18ae2aa2128ca7f15023a3c541421d942e286462b8a2082c719941a4832d0db20f54294828100a2058a0a5c14b004507d608186788297008400283390246036407f80f303ea081c4998027208a2ccc30d83f72182208450b8a8b152a2a443ac83a706521a2c210402781e603fc397859d02962ccc2f0861b08ea4a2c01387d10ae1081e2fa8fa883eb00840028339024603fc079883d027303641fb81bb02721f1c439870d10121f3c3b081e3928613fa09cc3f70376036409c41bb8dca290209cc7c710e622143868809103a1f3c5b5920d08720a2c6bd90a909fe434c2b24123800a0d243a2832d065e1cd2010c023004211ac37d8005067204e45dd92ad0d4a048c0d9c08f0c35048e35286fb106e1d8a010c46b06560f0437d80051776036409181b305b21a9415581bb10e2225c010821f1266181429984d30aa61d8c01c852501822f5c4cd41bb8d4a109c06c86fb0f8e147c70a86e10bce07bc0c78e1b0c1a0fdc06081e303e2154c7f088e10375078e37d829909760b7c0f141ef928a456c47a81cf0f5d078e28f87c7084e03640c78e1b0c1a0fdc2428e7f053e06ee38687cb0fbe24d44cd88d505f6073c1ec41b388d6221c002412388d62eec19586fb000a0ce409c915d0aaa24cc1b281b30e2207c4467807f04ee222c13d8122836711ac19583c10df6001409c871f07862eec19c86a50aaa087c2ad8e150dc2023c206874b0976111a0c7c51f055e19345128a8b155a49b471f88ee82c70a3438f4139867203b42fa8405081a18cc1a481378dba415c8c14135863a0f3a002c39f000903ae0c38b93026a321a02ad191070d00161cb800480434a2c86686e0801b1b5436b889f0f910016006800500aa008205cc32b05b2092202ac86d014d00860758021036603cc02a8005014e003405c839d03460cac19e8137046a08e41b38363046a0324208880f01b201ec509834b0dae4a2c21c801b14b6114c45e813904f64ae209cc4a9019210444078427024a093c0b1882706fe192c35a92d7120e132c0f181f502ad04de00280a7001a008402a80b901921044075880f0366109c23d86d7251610e41af8a130f920b9c52d86b90d6a12a4325837e81d700840d980f3000a029c00681a30656227205cc1a306560d24079883d050603aa02ac005087e029a010c005142600848ae80550192462c0d940558042001450980a7073a0cac3b78349250e0b6487082b10c361b542214021801a06cc25b80210566003425b8005020e02142688453014e0cac08c80210fce10e406c839d00aa08e41ae80b9117222f404b8f410baa07240ad81390dc62b0c5608ac7026e240209cca13110a21fc3c38ea9100229ac0c7929f082d02e63f38509250e000c332818708be203c1038dcb180e29ac236919a80ab138c4568881011a01543654085915e029a010c10701f2003400280a7073a1dbc26884071079007623d80a6801b001405381b3003a0cac006900901e608d411c825e801b001405c80210822032409c880f010a029c1ce801d0e020cac21381b3250e036450f86a508f608e400688b9117a37f425f8097110a168c4058b830a7221641d2838682730014053839d143e00743808021017206cc09c80d70d4a0b6423d88b5119104e6053839d084e0324001885310ea224441d847b100a140c06540b9800a029c00e870106560d2423d82350472236400280a7003a1c04010847b04460e74195834901b21dbc1168a1f021e277c30d861d030e179c32588cf02ce02e435484a902721c9205cca1f15a625140e780b88273287c4298891030e29ac05c81390e25059e3728759161102e642981ef10821bac317402180420014053801d0abe287c1ce832b177603649438167010a1b8c10e81f101721e8c0ec81bb03df289449f82451559) (ReplayFast.packedGroup 6 0x994585412d851610e47cc40eb800a17d4481858481bb3c24010c39d004101264aa804911fd013605c897e809303744ba4025950a24f454f830111d9008602480210cba0382010c02500921bdc00280eb00420294026836f140d013600280a512660c548c082f90172062402685f3026a192c320924b025904d600280a523020be41c88933062a41142a78b0f1b1e1c3444287cf10161d847d283f71f6904b6822854f14ca2844093c28f1aad03ae00280490dee3d8437b80eb12520c540e28139024e0c5c8c082f906de27ac4f3813513f5049e4d68a2b128a2b3c559828f02c20bd464f40eb8dee17ec25c812d0ed21922012c0eb004a012477a865d1ea2071c00283c5012a049c2dc916f020619e417e412780923d4477a81c7078a025416a86f700aa040c0938cee831317ac329812f84261f62012c0eb00921bdc002802522de040c5fd812f03ea0bf2097c5f3031a128a012c02501d6008c002812f062a24cc19c81bf05fe13243bd8b0d10fe38ec5088a4f14ae24b47478a44825f0014097833901c1009602486f7000a06248b7854d0206143438e86db0049062602486f705c600142f98f511dea0b54324842f23ae040c8b74139862a253c4bf895911fe0b5c4ba8135851e058464f40eb80921bdc09a92748043012437b802101d60014337412d9ea217ec012c66f004903ae14e8b6a80930e7402440d78c9e032e1fe92988183032c4bc40a782c225d2024c12d01d6012436e87368093029c075832f0dba1b7c00280490272062430d80c1249e0f9406b4189800a04e436f86d9243a001418a80a50cda350a09cc6dd031a186a053c0eb027218f400280a682731b7447c80ec81d704e407581890691058e32881628313001406c839103120dbc4fb89e713fa1b9469e8c56831304244ac896d0e1611a209cc1f906910306060812e81d703841a480550312009c075813909821724651844682730d2402a8189004e040c00281390e3103ae1a4818900aa009c079810301fe036400280ed0f3a07fc1fb87770cda20fc26080eb05160a9435c85c9087238e42bb85e50a7a01cc28088fb100e3aa46bd418986920154079810301fe00140c480a70b2220f41418692831707040f68295057106262fa835701d61a0c162872324ba03b20b3c2130de6408c802416385f21a2c355886310ca21344218261044e279a0a5c95906de279a060c0c1072201cc1b7853f13f9030618b83910f8e01cc1b7926913fa0afc4fd40a7814e02c4060412f8182253a084c97912e214fc4b640eb8d0a1a0436a813481af476422e40cb86de27f2052c647014a253a060c97512fe23fc4b8895512b218ec4b540b986de2812058c36f13d9029e8c0894e814b25fc4b6895512b2021614786e5060d01f6264877b05fe40346c4407393ee0dbc4b64055800a45ba026c93d158a26940588ab7144628040ea82fb04550016026832b03ca0012026c0a70046489400240258dee3bd416a8640804312e432c4005872e0e7c002401d875a0852002c021003a0214012804d00aa029c380832b000a2eec23d8235047209240a585330d4a059a02ac0a7000a27740f086fd0b8e17dc48f810b0ab22292026c021014e0094042801d073a001406b88cc804b013406c8025010a007401080a7073a0cac509800500e6109c03e904510e621fc4048e3b043a09cc02a80f301fe02943de823508f61b540be40a58f96094202aca13084e21cc404821d0fe201541d6852508d21b443ff407d873a001405280ff07dd01ce01080a7009a0214002801d073a27744ef866303c21b5496b890b08f601cc822854f047201f436d834b049e088420481f1118616ca012c04d010a001400e8021014e0e7419587ad084e02e407980ff113a03340ff8741003208d4105847b054a22ec37484c1004a237c25e90450a9e16dc8f88e25039206241d2888f128d02e6042801d0f5a109c010804d073a001421180a503e2154c82285b723e233f43ad83d31486223a052c555099e1cfa042c021010a013408380f9000a029c380839d065621f40d74085810a0084053839d003a0014195834b177603e4083810302c61b5405280b90182032c33883528197093c06688bd098200940f8818b0aae16ca060c27f025e0c4460e8133237e121205cc23511ad029608181070b7a20a41aa40858042029c1ce801d000a0cac02680f9020e040c04281ff0e8221e411a820b0dd20f84145869b0b62307435884850a120294084401d809a032c01080a701821c0400e800508f608d411c814b0d4a03ac29980b902cf00f434b40eb8042030402680a701961c0423d82350472052c1ce801d065608b40c38167000a03ac274883281d7284c5bb80ea8297236405340eb8d4a03ac01e81b281d71a9406c8701021618cc452808f0a7a2e0c1fb83a50a020e1a060c0cb009a008400e80a706560e7400280eb029619c406080f301fe22ac00d40c1830e03020a5c0cb01d60084053804d003a0e7419580cd11560ac45098427030e000c3328cc71ae6461c5218d9906fa2842075c021014e032c026801d073a0cac002814b0ce203ac07980ff003608d42fc817d841639641af40eb830e284c16c915d0aaa0ac43f88b271a6e35bc521817d007200d460280eb057622c20bec10b122a49ca0a5c021014e032c02680d9003a061c1ce8a130296)) (q (ReplayFast.packedGroup 6 0x6e610b8ea28367136435e41af8d161aa205dc0bb0999064e00881928357138c3d8417b8bfe05ea0ccc0170c59065672384b4831f001434c41098bfe04220c6c601089d0626272847282f70cdc11b40ab8dd602aa0b3d147202d058e271919682bf46fc2ec414583be217a09dd1b30a15035e6b580d6827308d41ef41378a96055204dc09b0d0104d62f6875c8253103c2038752824f4a346058c2707ca134208cc4070a15044e1a181948133138c04c408f89c6023c2514109866614aa075c25700361b7c216853a81af3b1c2708547028a16b201bc289179600dc30e40b982aa1f9401b9192810f152c04340998d461e9a047d2c30f4d0216764811280f7090483d407389821722013c5c9170e1d2c0f5811b090100962fd86b5258243b43594021875e0b5a008c39f072e00840128027023200940108027017218ac0b4855f0c4e0cac09186fb0e1e001434c8d7f012e060c00a8205177613a40bd839d0d063da40428011098a0a42008c0050e1e008401280b9004e157c0b4862b0d32189c1958123012e1bec0c18bbb002a05ec1ce8d7f040a1a0c2748f69010a286c008807b083201cc0f48127084e21d441d81671352035c4cd408589d2286c26980990a2a1a7c8de910111a6119426283f724363d5c4d38e7f183a042429e8523010a023c131826903562dcc5a781f716dd023e0708d171a26332c0478b5881c309bc1eb8b4c811f0c0c62a40278172023c1ce802300420094313832b02461bec0028bbb0206009c09b8d7f01d615442a790450252269c7f380e0825300146bf802500422eec08190450a9e189c00281571cfe38e4070cbd71325009e01280211776040c3138005026e091c0758027237902e601080b9004a038408cc16904820cac2fe80a51775038601280b900422eec081832b034603cc1ce80230df6325c2f9827d01c208b429586748213269c73f8156817302e401140eb9776040c37d832b000a0e3c0c18129235902e60108025000a2eec0d180f316661e0a02ccb3306d900960128059004203ac01186fb065617cc394816280b3008402c81370df6001407582d9021101660028137004a008437d832b1e9a08140844025872e0084012862701d6001402c82d9026e091c047d0c50045016607580210656016424c813704820d4a02cc0eb00421bec3138005026e091c72885072202008a02ac1350dc100961ce80210df603ac08c813b00b206240af832b0272305c06c808f000a3f842a9831500aa24cc05c802504260ebc68c408f8042087c075802100b20cac37d8119027604e40c486a51c2a1b84267808e82731a942fd842320d101661ce815f0276046407580d9000a0c549438deb24ea01642a98fe117ae02e202cc021065604ec0af8deb24ea03ac08c86a5000a0a6410f81131c2a325c09c837700b106262f981638ec6186a0afc021070a04ea0a5ce3306d104ee01080eb02320b6437d832b000a04dc8d68362826f008437d847a8233008c0758021065604dc08e8119192e141c7d9411981d6041c07c80210df60cac09d8855023104ee075802106561bec09d86e1059e186a09dc021000a15aa09bc021065603ac282810701f204dc427867c826f03ac00280210a0a1bec1958182826b082c6ee4127932e29dc53c896b03722852045c08b1b4904268d6871e81d72eec01040e19ea2159c1fc40dd8a92143a060c8a912e2150c4bc4021872e008205cc9ab133e19544cd40b18896025a052c0f301fe006a042cc0f12d901ce4b6894f11fe25ac3c7897b00be0ff45f84055862a25fc084894f12b20b5c09340499442285c29f8a1880430e7c01086f906f6012402a90c501c101560588005004201542af8f09073a01cc0608a1b014a02e48c0831701ba02144f640dd8dca28944f38a1d03aa0bd42f684d7069902c601086f9079e04ec05882eb24e902c602480210df200141e7813b05ce0bac906807d8cd61ad2026ca7314da151446840498092001416e4049826e11940588005004201f409a893301ba052c0758427009a214c38687dd10c61e243e7804905fe0c5c1b780c1140227dc0ea865303120f640219129184a1aac1d483ab07fe0fec10684ad09623fdc0af877c80932554024834f0ead04de0588005004201f409a89331e12052c09b842710e6013441c816306de27cc50089f70ca64a920b1c70d0f9e23fc4b58979009212bc2e5853d209504de002802100fa02c478481350df204dc2d585cb0a4e136a09bc005026e1b8c1a84137926600140a5813705fe214c1b888630ca61dec3574137800a25ec371887f1d5245bc02481030a5d04d62fd818d22ad02c60588137000a058c1ce813482c700840028edb073a029209bc07d0be6008437c8005031a48345b5864902c604dc17585b5078904de21685fb04ce14b409b90a2831b492c93a4163885a48ba03ec39d0042001403e8f0902c626b45038a2b13021a7456782f51249058e002802100fa3c2409a918101720dbc0b18a0280fb001403e82dc81d700142af916e80fb001406e8135004201f41ac918105f21f1c060916f062e0dbc2af807303aa279c4fd86e509ae12ac2c385770b0501f606e8005026a0bfc03e836f13ee280c4f389fd13e61b94328870b0f2901f600280dd026a0c5401080eb0cce01f209ac31512f225544ac88ff05ae0e9c0ea858715e2) (q (ReplayFast.packedGroup 6 0x6144d189af135a267c88b89a8805f02f405584e3000a181c28883f7000600bc0fe415f800a0e8a02ac1ef00a904c60f18657085a19fa06ec0430c0e06544954055807e001402a80dd0262002c0af8d6b0431057e6b584e301b21b8c30388850f0e20c40dc864b14ae057c613853d083a24b20afc0f502023e240af84a723d506e60dc8a60826303d4080866105c1037601f8005017a04c410c80b983c613842a480dd033202e210cc6e30e1221fc6ef88750f56295c52289c714d628dc49689930e2e017c10b83d1058506e6371887510760fac62e41318dc62fec1fb8f13026221d441d8a610bd2271c479899282631c144a389e3135e06e453e4055807e181c0988055000619940558d6b099204162db91f10ef6371a055cd6b0c0e199400180f50202036400286e304ca08641118235047207f41fb8c27029a0a243ea83190166129c0ad830f0b2610e442d8a6b0156298202ac0f502020514002823d1fe608ac37f81050662244c1c480548457138c0b190bb074505f66f285108263181c00286e302fa000c332821910ea22140fe873b10620fdc06e8bfb23e2061409842198e0a2be44ca89e283fb1b8c0e5c27d253226a20bec03f01790546027874e828b152411941058dc61c2443f8ddf23e216dc26480ef01fa085c3bd8d3081fb278c4eb89d1044a26e205ec23d000a431c1d140b389c61e9a01fc3a1007d01164f189d117fe274a01fc1ef007e02f40028e470432264c02291f10e12293c1158a57052203f47238e450a2214f41fb86e310ea3b7441d8077042e18442f48a6080ef278c4e883d32131011607e86d3043245fc30384e3073607f43a78045000500fe4c980bd020a0e6c03b864b033637740278285047a192c027828905e20a146f587090dc621d43d580fd000a02cc01f805d02fa0b0a059c6e310ea20ec36d83f70d0605f4379407781fa391c722851123e21c2452b8607249a14f432586e31dba3aec0e584a900ee0e6c32591c102a20d7c13b823d0d76000a03bc1a510be02bc03b80b30511041607e8e470c0e2fec271924d1f12295c08281450e5904160ad8e47073602f432580050dc60a540828323142105162b987a708ae46fc0488144852b391c271839b14260014371815b020a0efc2f48a61047a0a041c5835e820b278c4e889b90b020ba205ec607004602f44c940ef933e26bc4d08521131902f605e80ef04320414148c19b1bb9086607e804f081601ba0cdc2350b1904160cd81050e12001407e851107ee09f20cec2910dc1066e7238005045606162db860723e2199469c817d842e271a077c0fd017a00145fd839b07ee284c077810504f905b6568819d144d011607e8bfb08161b4c8bf81fd008a08d4723810502da1b547d4817d1c920d7a0bec0fd0da62fec205917f22c2011411a817c82db03f45fd840b09c61b4c723816d0dc2226430240ef817a0e6c07e8bfb0816138c0c284f5024a093c303834b045619940cd86d51f52061c69d8c43042e086407783790f861d9a0cdc0fd0da645fc00286e10522066c0c38d731a76462462142918c0607da098c9a3132e04c44d685d107ae031a05ec1ef017909f637189d92532276a0cac93304f902f64c980fd000a1b8c05e853d0a26302c1fb81950e120a520cac0fd1816391c2db800523e21c248cf819510c627844eb8743139102f672380050dc60a4414e91f10e12467c44880bd13c6275c4e88edd07a61c5a05ec6e310ea20ec10b8c5d017a298214ec00501fa1b8c5fd83f70736284c14ad29913b202f44ed42919c8e001414885b723e21c248cf882d032a27844eb902d1391065630389d9042e0fdc69c81950cc90a4607e86e317f60fdc1cd8a1313b2278417d82838ef630920d0c1a1177509f64ec89c481d71c047f9824101d5078e19981e2823715342608495170e24440f5813302360fcc1d1427987260e8a139cc2717f60534142827f0d6220aa133c54d0493125411a82490cca0996140828500a20a341af42498a9a125411a833320f508de14e83f8820b1bfc11e8661079247cc2f885ff020908ae07e86d30dfe065411e840b05b508a63309228817b0e6c07e8661047a02f41e482850cd21ad428880af24020c2490781a4832b37940ca405b80b601d2113c2350501086e37d82990e3a1694036809384720c1203ac3cb23ea024c03a41f783f207dc11c85f083ff013c0ff41f58e02152c6f285350b4208ca061c0c30cc9022e37d862703ea17c496c82a10e3a086c04540c3847a07d4171825500db12ec04b86f500da030a110c3b906be459c0ab421d847a083e37f886e82f715340c4823d0dfe12441078095043a0cc40bd84930dc108768b38214812b025482d4215847a41ec0ab804f22fd083e11e87c522e20ccc2e1420d846a09ec27186710e661ef433f806d0062410c0a841ff80e20404205803e83f337740fb833501ea1e1401841f79fd6006a0fac3c306bd03a61e580e882df1b5c36a850b04160fdc145908e82db1144271816d0d0205bc3d341ef8c0e008a0efc1df1dcd07b60b08d9e82d711441fc816a83d31304850890a82d71144335816a81371b6c04d41e586563d2c2fd844083c708d480441df867e1f620edc4910cc219141e4847083930a6437d871d1ef2169424f419397be064c1768168838b0ff427f41bf8f22195a0ddc5fb232d) (ReplayFast.packedGroup 6 0x194332828680e3052405d85e480cb00bc01d803f0df60a6438e85a50dea0954069404585321bec38e85a50dea33bc36f83c10086025c11e8665061500fe017803b007e153437186070742000c3328065020203d40458ddd00e2142c1fb91bf0502011404ac2390a9a219c21a81770b36024e40b8096811f219c21a859b076d022e00c8f8922aa01da038c60700061b8c6ee850b07ee46fc0228867086a05dc2cd86f480cb15343718f1b0a261c241fb817080871534677851309ca08c420a403f8c0e1534248823d0dfe3794021403b805e00ec30382668077181c011802f00760ec400286070a9a000c332805509c6219c0c88435007e05dc2cd8265051208e469140558e1206e201fc54d086a166c13282770bb6055a01dc23d000a153401d8de5218e142c1fb82650c96037201dc6070a9a07d411e803b020203d47f983b1007e015403281491bca0854218850a80cb08f413f40558dfe059c1469171008711c4324403f89c6058c85d88668077153467786d70dbe00ec14c871d0782169404b81eb103d00ee2a6860704923c6c384854d0a260fdc00286070076000c0fe403b99de139436d86d70a9a144c763823d082a025402783c702b100be3038023005e00ec021805500e235ac07a8101007e022c8f891110dc60192045c7510732138c3de8235030a1b54105835f05361f2203bc1010cfe45fc44c40719fd601a202ac02f007e01dc01d804300e207bc6b58399061a03d402a84e3024e493c0a6843914ca412414582cb04fe08ec45e4071861a03d408080690032139403886fb0e3e15ec1ad80c5011501c66b5807080ef181c011803f005e00ec02180770c0e13240018665030e1dec6e5407780d235ac303802300e30e640d5805480d3040433f917f025501763e390a510b5010e01d810101ea3fcc021866123e5010e01f802f0076040407a8ff300d204c4303804300460172034c6ff06621fcc259405d8dc608f437f8de500ba29948f886c51489017604780911159010e098821c808329bc539892f142a29c42bc81b2807707bc017803b0da6010c0208bfb0a22404c27380710336006a020c02f073201040219111007600bc95880b90dc601748f8806594c2299443f8ddf20f229aa02ec40b005e0c3401f84e300ba089c3de803102ea0c34049856080bb102c10684e306be1f2472482eb061e11e4165404380761b4c0178041256202e4186803f00ee102c8bf839900ba16dc8f8812b003637740fb8031015605fc1ae81bd19c500ee0178041256202e401f804300ca181c9268f89007610546ee83990fee015201dc30d009e00ec144827f07321cca021c02f00824ac405c803f008601965fd839900ab1c243718a4514d624b452786731421010e303924d1f12010c3a087f880870fdc186804f0512192c0214041805e001402086d31d3201540348607000619940c39111188601941fb8bfb0b6e0f72034c02f008201a403bc5110dbe07fc095871a80d300bc02083991426181c3698e9900aa1994001800507ee102c8bf805d0b6e47c462080658dc6184c94c834313b501762718fa90daa067202ac6ff047a17c40ff8de5013d010601780410172132430380030cca010c1fb8bfb02090116384817080871b8c1cc8a1302e1010637180410e1221d439d804502fa1bfc11e85f10c0e0fdc021804f082a3fcc1f1864880870a1413f864b05e2010c53c8abb018e2b3a022c6ff047a05144374041807e1bfc11e85f1028a138c5fd83f7041e1cb453280430c960d7c14281d302a100be303802300aa00fc00280bd1ad600bc04c85b70e12011406c805d00d201940808041080619fc11a833122ca0cc400283f7080607f433f864b046a082c14283b90546014431140698e121b8c43f8ddf10e61eec8f880b301fa0d141ed86c7145a209440a405d808a01540e6813300ba3fac33f405d866204e2022c02f00aa00fc05e8d6b013247c438485b7000a1b8c022887f110a377c418873900ba019403480770a2611f429e8b0280ef102c6ee82351f0a0e248b84069a3e21c24371887f1bbe1ce4442883110ea20ec288850d07ee14f437985cf076a01dc4e9405d8dc61c24442883110fe377c43a87ab10761b4c8f8816d016603bc67483f70a26404c29e805d0b9e0f5c1614045805e0154099833100d2011436d81391bb9011602a802f026601a419886d3007e02f46b5809923e21c242db80050a22143429e80b10bce1b543a0803106c6056c1d28045076a308c1a083bf1212268c4d781d51486312a058c3f70e120cc40028139003605cc058805106220a2432581fc80d3102c0d686d70db6075c05884c500d21212058c683054e02c43404133807e057a059c7090dc621fc0778ddf042e03f2055c48b0061026602a802f007e02f46b58005015604043a88133013206dc05984a7080611347298482813303d40808d6b0f7a08d40c286d504e6142404c80910efd06161b080851c923fea099c1cd1f5102ae271802f00aa00fc05e8d6b000a1b8c3038c0b0da62fec0d6853d07ee02ac36a8fa90166444443a887f110a295c41d8ddf0f0e20c437980fd042e0d0c20e89088167001484981b70036129c11a83b9016616fc2c781328157138c0d686d322fe128c1b282350472006c302909303f100be01f80bd1ad6001401786e30c0e1c24001887f1bbe)))) (q (q (ReplayFast.packedGroup 6 0x1e64047411783e2014c6728b7504d2226a082c0030c0e199c0618011072e284c5dd831500421b8c6be80fb020621fc6ef8049020a37ac08acd4312f2260c1128970820b4824080c68301fb061c6cb40499442012450c8045145903ee0f883d319c903d649a8251142d00ae37187d910e61b3c2f48809151600ac27e40ef8f4a149454540dda01a199c68d40d3862a008405ec0670179030e4e383730006259a05bc3ad0afa07b40b080b6817f284c37188ff12b2260c4b8867312e902f63378d1a81771bfc93a8deb245102e643588c6816731141e9882e8143303c36780a081631bac376896e815f0cac1cf834905b20d8c8d6836481572d341378cca813f34441378b5a812b025404cc25d04b22d5204ac26304a609a45b040939342284c48489af131a19cc4cf408fa2221b8c42988911a5a2b448c386a681171d6454c8a9504da2a42044c9a3116207444844081866604aa00fc333046a358c00f40558e0a0202023c6c10389010e376813c807722c41ba89848007001400190f2805f29143628a64800707bc02a8399008e0154198803b005e001400180430a962e0c40b83b70b3e12fc2ee4043938e29040218607011210ec06440898016264c53082170bd2045a021c9c7001629ac5228a61148613540444003808e181c00186e3008629a2023c055073200ec0fa802f000a181c023808b0132032404989c722221b8c43a887310761eec4048a6519d20d0c0474093a2221b8c4e6899b152221d410b8f52808f015448983a5007607d401786e314820254005887f1bbe024c5348a6b148a1bb484c8c2b008d024e30386e310e620243dd80c9011e03947eb408f89fe436426a9138808f223c5278a650aee011a02ac6070046023c049830d00aa192c35a4055805e00ec04780550126290450986e30c0e298406581e9146d024e303802300aa1b8c5098a1114d6298453483ad2289015604792b10c0e008c01d8a13047a07d437f86e3142229ac5228a69075a1bb46cc868d00a9023e3038023000a271c017803b011e024c5208a13013e06c45358a1114c2293c19186eb0f71027e5098a1114d629145308a43064613547734093800a024c4e340998cc2242a049c7d7142229ac4c98a65075a024a047c6070046001404789c6812b00144e3408f9426181c002808f000606e2028c3ad0d1e0142047ca69142200ec0fa8a6b047a1bfc4c983ad012629942fd808f0c961902047c217011d024e19187e2811f374c02ac86f14c901464309112807707bc02a80090076015404780510e0214540178125000a1b8c303834b14c217a404980c907f60ffc00589c714ae29ac4c986eb042e1c3443987bf101202541ed834513fe284418f8327064a479c0eb8b830e5608e425e83a50ed6223c08f85c518b1025637189ee8127001453085e90dc6002c4e38993042e3d7a047c701047a19841d9408b8dfe08f41144051805e290201dc03b005e0142044c5e903bd019626a90fb08d101463038a6900060144004806481031bac347807790ea12746cc406f8e0a1a3c35440658dc6181c0118043801629844c982c714d500ee11e8043007601541af900923ce379418f800914d20e9437f83f7000a1b8c92c800b138e295c508899305f618645e481d514ca24b40c681bb009e03ec0374055805e01463718607208a008c52b8a4514d6011637685810e0a446c85c404394d202240178a41005e00143718607001621d4439883b1012010c27d89c6808714f41b59044807f1c1434786148077181c0118607005e032420884c90ef62c64371803f008600ec29e84f7148100fe33280031b6100ee303802f01921044264877b16321b8c43f8ea900760ad4092824f0696187c11e80431a9214f42a781fb0a2a0d7c8f3822f18e60e943cd879f0f2638843e08e630b2e0de486091e9142d00ee303802f0076008c303803f008713242088233019241143bd8dae807700bc01d823d0c0e00fe00280c900061b8c00581ca8077181c0118607005e00ec2a784c908220494127834b03c60d7c80491e71c66074c064877b18e635246578f591ac100ee017803b009e053402880af029e0d7c146828106be06940e191ed0c0e1044002864b0a9e1c040f1900923ce17c400d811501921994216881301b900ee13f802f0faa153c1af91e71d9500be017854d000a00ec1d8803f092a2e1c11a811b061a066c13f814919dd00fe017803b076202042a68607037e00fc1cc830d10ce0114021823900ca119c13d86b4808b12fc35c4043861a181c022807700850116186827e807f00bc01d8045007e153495c8467051247e44834045807e08f411a8607000a0ec4040854d0c96011408080f51bba142c8df809500a901962e080bf012d011678d8054807f181c01f80770b1a0a14303803f00ee0114040854d00c901de0df80810762153402881490bbe17941af81c7097e023c2e04065800a192c13f86cb0622088404b909f00a901162a686ff03b500fe3038005010215346778f1b0a2613943848415009e0a143258661037100ee0178607007600fc02280c3043501160ff854d031245fc24a812b03c608d4303817b030e000c33284331b72373c0cd8cef00ee05bc644851d154500fe01f802f0df6153438e85a50532011411c8092808b00bc2a6803f0df61c742d286070076011403882990dea) (ReplayFast.packedGroup 6 0x1bfc00886e30bf61e347a581b50ec600e401a821300ba2e0c04791c500560ff404f404786561a22020c0c3073e030c1ce8041005a00940448046809343ac01540478006030c00891110c0e012402e80670426028437f832b072e08b45dd80d920f61a941218053007200f404588c50dc2134c023808f8dde034a045c05d0142243c8098047808e00aa024c8a9009223fa029c24301862eec001839700ce1bfc00886e3034218cc0688635241205943e491c500a6394c01a8b2d04ea001a044c041005a1bfc061832b072e08b41958bbb021212641a9404181860e74061832b005a1bfc2fd8365072e37ac341402d81860e7c061802500820224045839d005900d645488ff12ea25644b681cf01be0912016c6070006030c0088051065613c41cb80670e022eec0d086a505b200f401c802d202600d44bf896d12d61d7c3664051a01a0142045c0c3073a000c06180250082019c2a38ec701121c041958011072e3adc7a68293045a08141b08165238a394c04a8b2d17ae051c454408981860cac01280410e0202441ce808b072e022401ac00300ce084c061832b0022181c5dd82d90106023c1b08035238a0262048cec701f21384314857a8117000c303808900ce008418a821301b9022600188ff0186009402081e5072e25d44ac8003018622a40e786e3032e0912020c0c3073e010202ec37711a90106001860700820adc061839d0006030c0088067072e0074109805c8107091c172807c803b260c4be80b112fe2564348801c80a3199c010831501f90106001808b01860e74001806701f6036401280c300221b8c303839700a2020c04480af0daa16bc0478035008208443588094811f000c0338213018600441af918f238a014c04c40898c0e1b8c00180c30022009407d80d900ce0e5c02880831d6e03e408387410b5e19ac1084083942622a44c188ff12e225640e7867312ea05ac873896a80a3019c303808900420c5406e8213130625f4058805112b101061af8041012200a202ed129014101264b8877312d901061af916723ea1782012c0c3073a0092015c37711a1009602080c30022000c015864b004a2f7c1cb91c50d690096012802b016e030c1cf801100061b8c1cb8bbb087e284c047805d01b203d4386804904e209ac041404d86ee233a012c00300ce00ac32580410186004419586e3072e2eec1cf8a1301b20134380847b1bd602dc01280a90e1a1ecc05c80bb04e20ddc46391df11e102ee0f8889b12b225fc1478cc880cf019c4a740b98c1609ac454897912da25642a29126816f000c015808b8c0e0ada026ca130c961b8c045804d04e209ac033802506ee02e46f4408f8dfe030c0088a13233e224411b808e80bb24244d189af133e266c627898c8057030c02e839f0022000c3038397177610fc0d180f300562f7c0b482ed02ca47146f591f51ca603ac7a380ad0cd6001a056c909134626bc4cd898d016e2682015c0c300ba10fc5dd80f301b200441cb8a1303460cac00180f5015a084c8cf802b2252224437f807b0e9e023c05283ed01ed02b64d189af133e02cc4cd405d81860e7c02e40a186ee23c202ec04101821c0434f80c300220cac00186e3072e2eec50980d9019602a416c80a100ce084c3ec91290bce3d2c02e80bb01ee49d431c814a8143284c37188a9113625e44c188ff129e25b44ac83ad089215140508587120a1d1c24680ad07fa0bcc0ae8efc8197030c5dd80d900220e5c50980030206032c03382130fb21b3c2f480ee8197284c3718979130623fc4b6897d12b2040405b80cb12ea108c4b54103818600441cb8a1317760304380832b00061b8c07c84e1020e3d342bd85e7020204bc0334101930625f44ac918d12fd0306061839f018103d64bc898312da02cc4b840c181860044001808b00ce030410986c911220ddc47b88e911ba089446340c1872e030a045c89b0dc625e44c180c1070625c2026c6e3009a019c1bb88f711d2228446381d5075a0bd42c3406786ee22c2026c89b12f2260c05880c112e20b4c4ac40418186000c303804100ce0e7c026408993020ddc47a406780ce0e745ef816905da1c04195801100420c541cb91f51bd6022412081a30f410226333856902010136001860700ce030c1ce80030186004407a804101f60c5401081f106560e5c054808b009a33940448d1a81170e14061404d8022284c3718873107221fc425832b1d7e03643808deb0c6a1a0c7a58633234e1d8c02e808b0072134c95285252026013207ac315004207c4303866701ea3394044c89b0426022207dcbbb018503d618a80210cce03d2020c0030c0e019c061839f01860e7402040f583e203ec67281d90fe9023e0b68aba8083000c18a80210186004419586e3072e2eec50980d9011e04140b28e491ca6045408180f3034601ec7f9824b05de21fc4398e3300360b3c1f891f11c76202434384831b0a03d412f805d087a010208acbbb0022059472983a501b20e5c19581f1093241ec6f58241022a0d4c01a85531fc2050c5eb87ee822b0cac24c86ff04820d4c2a98fe10c6618d46c741058dfe0e3c061408f81862eec1cb8003062a008400886070cce037408281651ca6023c0818107022d023e18a8607004239246c987ed0cce284c371887f0092377c08a83a50c0e199c6bf91ad000e081434189af1356)) (q (ReplayFast.packedGroup 6 0xd4912854d003204ec2078407002645fc11a9207051610a400a8acd13c62b440c386e70049005601a9225001e43cc2a6813b1486005437389c6802b000400c9225088a1c142078013002a162c03b4019810217d47b18012801f29140078035244a298482286f10032002e30d85e720a6002c4e380651481006682283f7002f290426a800b181d003e5348035244a298400790f3000200d400b8a6b00321bec3a488d30c2e2c5430e867f0dba103c0918b330be248241dd91b907420c2c0f992a700650066000803521e61d2400780170ef6192c00589c714ca1b9c0d74017810217d40768f63080e37748bf86e10df629aa007ca4514d21c3c01a922514861c1487987490ef6132400781871642214c6cc886307a21ab2007c70f0e0a43cc00080350e921dec91280810bea03b41d08f63080e377400d8069006216a429e800f1572276c53b87ed002d003e0078a56802f1b9c77140138a9a174c6ee81188003467401a8fc9002e004c78480350032198c46980170026038c06b890b0002152c0438199003900660098035002e43cc0f1854b010e066400c801d03ce055c0a9825b00e10076062854b059204dc027801b077a0f8c30d401983c603142a5801902aa055c0f382c88033013c00d84050c35005e01a8013002e00748628018803b1bec14c92cb0c4e025c48384c71231006601a80170032004c37e89c701c6414c52087ad003a29ac5308a6507a635a200ed053132628dc4968a65257a1e1c8914017806a3f244e38a69002e43cc00c8013006a414c00e801f07362984005887f1096264c37d8a1104c229940e4808d0136497c906401f94c2007c1cd821f0f8e243c5228a1114ca1bc41918f00803f079c10f839b0df607242fa882300d6130c4658e4f22fe23f437080d501e1007613c80178032004c01a8a6914c229148298b371326005c00e800b14d61a3c6cc83ad003d00760058a6b148224b451b870d0d1e36643c483d32579005e4c98b3720a600745358a410d1e13540218a4f040e0e6c53285ed0016284482a8016803f0e6c508401d966e002c5358a41125a1a3c26a84f9102a359429e824c800346a401d873d021a0c6c0004019806a004c00c86632422234c58a85d321e500664e380351f921b9c009803500321bec879854d0762077408e871d0aee29a45308a37148a002c4c9892d149e1c3402f84d9059a1ecc1608477025a299200cc013006a43cc2a6811d076229ac53086e70e0a21fc6ef870d0f1224b44c98a69146e0bec828805f08560f4c089400180be00044d380790511005e508826114c9004e8ce8a57002e007400980350cc6080a009c01d002e00d43d690c5138e29ac5308a650dce43cc375869100322054009857d149d00764e380170006264c52d90f3003a00b4532801f0726284200fc6e7064640945e4401d8006296c52286e701c629ac022853d003a411200bc9c7003e00d4373899314d23f24530802303c60e0450882fb002e29943458134802f29a400585630b76005c141402394d629a44c9800b003e00d43738a610d1e1bac0118a65006e28441988497170500de2f6868f0dce1d72011c5630bea29ac53086eb14d21a3c40a806f0afa1dec7d48a4e803f271c011803721e600fc534899300162914373801f208a2904234804101ca3f5c508401f8df6007c1c68a10803f264c373800b14d221d4428887f148a1bc417d832304c229943a4801f0ef6293c6128d6509b213ba011c023006d010626a853f0de20bec3858c3300ca11a4607886301ce036c1e684af018e18846b24037806a29ac53489c70dce00dc01fcfc914c100de01f8a44806b000c52d402d8df61c7c906871d16d60f0c1dd9259094a159c2dc40258bda1ada00fc4e30df617d400f84a31ec61da419a917f0862012a009c7ad01c6198c46984e90e02004c19891e703ae185c11c85f7004a16542b9817900b2013c4ef8037013a0c4433d4025833e13ca009c0e3001a0094274865f0cc6004c02788eb00ea482a012c66311a607843de401d8cc6234c9088b150036377433f85a9006100660678d6a802f208c00d840d01d9003e2c085cd188e2a3a006c00f002e13b402d92d48007030c012802d0326030c1ce80c3005a0e7c3038003004a003419580110dc60e5c5dd843f0346284c06c80f300f61d3c7f9801b05de0f9c1f8907b1bd61a1c05f801924e2032400e8d0907ea1d6200ec60704d6084c495401980220e5c05f86070dc6008418a8093042602f2006c02d018600440018607072e068c1ce800d00a200640468035003a19ac02b8210803b00744a74035847e020a00cc07d21da19ac359400d805a030c5dd839d072e0e7c01280110006181c01a8041008e0064006835e803303344598019054a0124029820900fa470c22d405380e6451c189807c809340343338021062a350c65388ff014e2562023c0c3005a068c5dd80f30ec90106061802d03462eec0798741000616ba01acbbb01e6068c19583650e8216ba016c0c3073e030c1ce800301860cac012802d0082011c0338ebf072e1b8c5dd808900a600e401e8085006a404c050821300920172042c32b072e1bfc2cc8f4b23ba12240424053805a1bfc061832b004a01040238397011208b45dd82d904ae014c8f640898c0e000c0618025005a01040238bbb05b20cac0338ebf072e) (q (ReplayFast.packedGroup 5 0x4c000832b1d7e00d486285f322ea2eec011803d002a006a001c0130e021454000832b000a0cf41a58003073a2eec0038125073e063c0c98bdf02d2157c07985f9040208fc1cb8f4b0302186c7288011015a003c0b291c522ce069c75a9103165a0af409091050ed61dc4232874d0f860de4005826901562f4464a80a300c5001e00080130e020cac1b280010026000c1cb8007002200345dd80051d6e0e74033839f1afe002416c810b027e091c01c82e505a21ae43b68b2d002e2f5c0a388ce802f284c03385590baa247400f801d00ba09a405586e502820062004cbbb065600147a681070011001e0008013000600145dd839700221c043368719001a15fc094810e8007004c000800500060e7c0c78bdf02d208041cb8bbb073a26940088165238a394c33582b7000d004e00b8035218a005c0008013002b0cac03d40138002005c37f8013002a008419580a51e5e008a010c0010656005c00a907b002609042f986ff192e06a40108023800a1c62010c39f0ec5004e00080050026005400b832b0cde41ec07980ff1fe61bfc195824100c218fa009c00300020014009401780020e7c00b401f805625aa00ec96d130625644be919512fd005e00a8001006a005c008839714260364002801d003e03fc0798b330c36343486f83f707ce4a2c2008a40803f1e04870861a803b001421f804d12cd005e0008035072e005406c8011073a001419c801701fe03cc599857f0c360fdc202866d014a0074260801f0382009c014823f06bd007e33680730aee130406c853d1482007c4038500803f377c5358a430e26390c1d283ad0d720d7c3509178803b0fdc509904521822a2c54c8a8314fe24d48c886eb09b9005e19c80d900220e7400287810c363dfc2aa8017003a13040c58b86803b03d40f8805d00fe23a447b80b311b9006645082f50855005e336915d062a00848068d8e802b2eec000401392f60ddc476400b84c60382000c0012339002636d85f70e0245fc0c1400180020024005400f816a03a2005c0010016044401a400b94d200640078013006a489400e801514c229148298a6b072624cc43f884b001614f4532829710923cc2005c6f1002e0fdc005401d948a43cc01a8001244a003c0098019002a414c5328a6114d6087c38385ed0de21bec14c890f0e3a37b42d2831f078201b200aca4520a6007430e864b00290076387844514861c1482983f722a2005c5328a610bda290426a89c7005e37b428c833f1a490066879800f0032007c00e8a44803f14f453588170391007601a80ed07ee004c00b4019806a1e74325801320a6489400ac05514c1004e8798001001e) (ReplayFast.packedGroup 0 0xc4e3800122a5000e00089ed000a0dbc4b340018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34774 : (runProg 6 (evenMask 217) (s34774,get4 s34774 0) p34774).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h54 h60 h64 h75 h82 h94 h96 h100 h119 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u3 := (R (R (R (R Z4505 u36 36) u60 60) u100 100) u124 124)
  have u67 := (R (R (R (R Z4506 u36 36) u60 60) u100 100) u124 124)
  have u5 := (R (R (R (R Z4507 u36 36) u60 60) u100 100) u124 124)
  have u69 := (R (R (R (R Z4508 u36 36) u60 60) u100 100) u124 124)
  have good : Claims4 f s34774 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R (R Z5497 u60 60) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1735 u36 36),Z7031,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u121 Z2550 121)⟩,⟨⟨(R u7 Z306 7),Z3874,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1018 u82 82) u92 92),(R (R Z5766 u60 60) u124 124),(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z7282 u75 75) u119 119),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R (R (R Z2766 u118 118) u119 119) u125 125)⟩,⟨⟨Z481,Z4921,Z481,Z481⟩,⟨Z1201,Z6469,Z1201,Z1201⟩,⟨(R Z2162 u46 46),(R Z7488 u119 119),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z650 u69 69),(R (R Z5190 u60 60) u124 124),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1469 u30 30),Z6863,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2407,Z7718,Z2407,Z2407⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3750,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z888,(R (R Z5570 u60 60) u124 124),Z888,Z888⟩,⟨Z1782,(R Z7091 u82 82),Z1782,Z1782⟩,Z2614⟩,⟨⟨(R u7 Z338 7),(R (R Z4749 u60 60) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1056,(R (R Z5809 u60 60) u124 124),Z1056,Z1056⟩,⟨(R u71 Z2012 71),Z7337,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2884⟩,⟨⟨(R Z518 u3 3),Z4969,(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R u57 Z1239 57),(R Z6685 u119 119),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2210,(R Z7535 u82 82),Z2210,Z2210⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u94 Z692 94),(R (R Z5290 u60 60) u124 124),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z6890,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2433,Z7783,Z2433,Z2433⟩,Z3505⟩⟩,⟨⟨⟨Z141,Z3786,Z141,Z141⟩,⟨Z958,(R (R (R (R Z5670 u36 36) u60 60) u100 100) u124 124),Z958,Z958⟩,⟨(R Z1894 u5 5),Z7170,(R Z1894 u5 5),(R Z1894 u5 5)⟩,(R Z2661 u119 119)⟩,⟨⟨(R u71 Z370 71),Z4812,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5855 u60 60) u124 124),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2070,Z7390,Z2070,Z2070⟩,(R u57 Z2936 57)⟩,⟨⟨(R u28 Z563 28),(R (R Z5052 u60 60) u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1291 28),(R Z6753 u75 75),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2246,Z7582,Z2246,Z2246⟩,Z3352⟩,⟨⟨(R u71 Z740 71),(R (R Z5357 u36 36) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1597,Z6926,Z1597,Z1597⟩,⟨Z2453,(R Z7839 u119 119),Z2453,Z2453⟩,Z3585⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3826,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z980,(R (R (R (R Z5700 u36 36) u60 60) u100 100) u124 124),Z980,Z980⟩,⟨(R Z1922 u69 69),(R Z7232 u75 75),(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2699⟩,⟨⟨Z456,Z4876,Z456,Z456⟩,⟨(R u7 Z1149 7),Z6087,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2112 121),Z7440,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z609,(R (R Z5133 u36 36) u100 100),Z609,Z609⟩,⟨(R Z1389 u92 92),Z6807,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2318 u46 46),Z7662,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3412⟩,⟨⟨Z788,(R (R Z5415 u60 60) u124 124),Z788,Z788⟩,⟨(R u1 Z1672 1),Z6978,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2504 u110 110) u128 128),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3710,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R (R Z5508 u60 60) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1755,(R Z7038 u75 75),Z1755,Z1755⟩,Z2570⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3878,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R (R Z1022 u82 82) u92 92),Z5780,(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨(R u7 Z1981 7),(R (R Z7292 u75 75) u119 119),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z2771 u119 119) u125 125)⟩,⟨⟨Z487,(R (R Z4935 u60 60) u124 124),Z487,Z487⟩,⟨Z1215,(R Z6489 u119 119),Z1215,Z1215⟩,⟨Z2177,(R Z7504 u82 82),Z2177,Z2177⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z654,(R (R Z5220 u60 60) u124 124),Z654,Z654⟩,⟨(R u94 Z1475 94),Z6872,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2413,Z7725,Z2413,Z2413⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z935,Z5583,Z935,Z935⟩,⟨(R Z1791 u3 3),Z7114,(R Z1791 u3 3),(R Z1791 u3 3)⟩,Z2623⟩,⟨⟨(R u7 Z342 7),(R (R Z4766 u60 60) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1067,(R (R Z5821 u60 60) u124 124),Z1067,Z1067⟩,⟨Z2030,Z7364,Z2030,Z2030⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨Z548,(R (R Z4996 u36 36) u100 100),Z548,Z548⟩,⟨(R u57 Z1248 57),(R Z6699 u119 119),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2221,(R Z7553 u82 82),Z2221,Z2221⟩,Z3318⟩,⟨⟨(R u7 Z707 7),(R (R Z5305 u60 60) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u32 Z1555 32),Z6895,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2438,Z7791,Z2438,Z2438⟩,Z3521⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u36 36),Z3800,(R (R Z165 u3 3) u36 36),(R (R Z165 u3 3) u36 36)⟩,⟨(R Z967 u67 67),(R (R Z5682 u36 36) u100 100),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1899,(R Z7184 u75 75),Z1899,Z1899⟩,(R Z2665 u119 119)⟩,⟨⟨(R u1 Z392 1),Z4825,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u94 Z1116 94),(R (R Z5864 u60 60) u124 124),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R Z2077 u100 100),(R Z7399 u82 82),(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u57 Z2942 57)⟩,⟨⟨Z583,(R (R Z5061 u36 36) u100 100),Z583,Z583⟩,⟨(R (R (R Z1338 u82 82) u92 92) u122 122),Z6773,(R (R (R Z1338 u82 82) u92 92) u122 122),(R (R (R Z1338 u82 82) u92 92) u122 122)⟩,⟨Z2272,Z7607,Z2272,Z2272⟩,Z3359⟩,⟨⟨(R Z754 u75 75),(R (R Z5371 u60 60) u124 124),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R Z1602 u96 96),Z6937,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2463,(R Z7847 u119 119),Z2463,Z2463⟩,Z3593⟩⟩,⟨⟨⟨Z286,Z3830,Z286,Z286⟩,⟨(R u28 Z984 28),(R (R (R (R Z5705 u36 36) u60 60) u100 100) u124 124),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1928,(R Z7244 u75 75),Z1928,Z1928⟩,(R Z2715 u100 100)⟩,⟨⟨Z461,(R (R Z4887 u60 60) u124 124),Z461,Z461⟩,⟨(R u71 Z1167 71),Z6233,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2121 121),Z7455,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3018⟩,⟨⟨(R Z625 u5 5),Z5142,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R Z1393 u75 75),Z6823,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2334,Z7676,Z2334,Z2334⟩,Z3422⟩,⟨⟨Z799,(R (R Z5449 u36 36) u100 100),Z799,Z799⟩,⟨(R u65 Z1695 65),Z6988,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z2509 57),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z875,(R (R (R (R Z5530 u36 36) u60 60) u100 100) u124 124),Z875,Z875⟩,⟨(R Z1759 u100 100),Z7062,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R Z2585 u54 54)⟩,⟨⟨(R u71 Z330 71),Z3882,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1044 u5 5),(R (R Z5784 u60 60) u124 124),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u7 Z1990 7),Z7301,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2836⟩,⟨⟨Z491,Z4946,Z491,Z491⟩,⟨Z1227,Z6519,Z1227,Z1227⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7514 u82 82),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3231⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5253 u36 36) u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1485,Z6879,Z1485,Z1485⟩,⟨Z2423,(R Z7729 u119 119),Z2423,Z2423⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z942 u3 3),(R (R Z5656 u36 36) u100 100),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R (R Z1814 u67 67) u100 100),Z7141,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,Z2639⟩,⟨⟨(R u71 Z362 71),(R (R Z4782 u60 60) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1074 u69 69),Z5834,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2050,Z7375,Z2050,Z2050⟩,Z2923⟩,⟨⟨(R u28 Z552 28),Z5013,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u121 Z1274 121),Z6720,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2236,(R Z7558 u82 82),Z2236,Z2236⟩,Z3322⟩,⟨⟨(R u7 Z716 7),(R (R Z5315 u36 36) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u32 Z1563 32),Z6899,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2443,Z7810,Z2443,Z2443⟩,Z3531⟩⟩,⟨⟨⟨Z184,Z3806,Z184,Z184⟩,⟨Z971,(R (R Z5688 u36 36) u100 100),Z971,Z971⟩,⟨Z1905,(R Z7198 u75 75),Z1905,Z1905⟩,Z2673⟩,⟨⟨(R u65 Z422 65),(R (R Z4857 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1135 7),(R (R Z5871 u60 60) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2082 u100 100),(R Z7407 u82 82),(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z593 u75 75) u92 92),(R (R Z5086 u60 60) u124 124),(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨(R u28 Z1347 28),Z6787,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2290 u100 100),Z7621,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3378⟩,⟨⟨Z771,(R (R Z5388 u60 60) u124 124),Z771,Z771⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z6948 u82 82),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7852 u119 119),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3608⟩⟩,⟨⟨⟨Z292,Z3839,Z292,Z292⟩,⟨(R u28 Z988 28),(R (R Z5730 u60 60) u124 124),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7266 u75 75),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2719⟩,⟨⟨Z467,(R (R Z4899 u60 60) u124 124),Z467,Z467⟩,⟨Z1182,Z6305,Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z7459,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3032 57)⟩,⟨⟨Z635,(R (R Z5163 u60 60) u124 124),Z635,Z635⟩,⟨(R u32 (R u28 Z1400 28) 32),Z6835,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7686 u119 119),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3428⟩,⟨⟨(R Z807 u96 96),Z5460,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u65 Z1703 65),Z7010,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2522 57),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3737,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z883,(R (R Z5557 u60 60) u124 124),Z883,Z883⟩,⟨Z1763,Z7076,Z1763,Z1763⟩,(R (R Z2610 u82 82) u122 122)⟩,⟨⟨Z334,Z3886,Z334,Z334⟩,⟨(R Z1049 u5 5),(R (R Z5788 u60 60) u124 124),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R u7 Z1996 7),(R Z7316 u82 82),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2849⟩,⟨⟨Z503,Z4955,Z503,Z503⟩,⟨(R Z1232 u96 96),Z6611,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2194,(R Z7518 u82 82),Z2194,Z2194⟩,(R Z3235 u64 64)⟩,⟨⟨Z680,Z5272,Z680,Z680⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6886,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2428,Z7770,Z2428,Z2428⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3778,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z948,(R (R Z5664 u36 36) u100 100),Z948,Z948⟩,⟨Z1871,Z7159,Z1871,Z1871⟩,Z2649⟩,⟨⟨(R u71 Z366 71),(R (R Z4797 u60 60) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1079,(R (R Z5845 u60 60) u124 124),Z1079,Z1079⟩,⟨(R Z2055 u36 36),Z7385,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R (R (R Z2928 u118 118) u119 119) u128 128)⟩,⟨⟨(R u28 Z556 28),(R (R Z5034 u60 60) u124 124),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u121 Z1280 121),Z6742,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2240 u75 75),(R Z7564 u82 82),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3328⟩,⟨⟨(R u7 Z723 7),(R (R Z5338 u60 60) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1591,(R Z6906 u75 75),Z1591,Z1591⟩,⟨Z2449,(R Z7832 u119 119),Z2449,Z2449⟩,Z3550⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z3822,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨(R u28 Z975 28),(R (R Z5694 u36 36) u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1914,(R (R Z7210 u75 75) u82 82),Z1914,Z1914⟩,(R (R Z2691 u36 36) u60 60)⟩,⟨⟨Z440,Z4868,Z440,Z440⟩,⟨(R u7 Z1143 7),Z6031,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),Z7419,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z598 u92 92),(R (R Z5113 u60 60) u124 124),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1358,(R Z6795 u82 82),Z1358,Z1358⟩,⟨(R (R Z2294 u100 100) u124 124),Z7641,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3385⟩,⟨⟨(R u32 Z777 32),(R (R Z5406 u60 60) u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z6957 u82 82),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,Z2489,Z3613⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3861,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1003,(R (R Z5748 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1957,(R Z7278 u75 75),Z1957,Z1957⟩,(R Z2740 u54 54)⟩,⟨⟨Z476,Z4907,Z476,Z476⟩,⟨Z1195,(R Z6395 u82 82),Z1195,Z1195⟩,⟨Z2151,Z7475,Z2151,Z2151⟩,(R u121 Z3056 121)⟩,⟨⟨Z644,(R (R Z5176 u60 60) u124 124),Z644,Z644⟩,⟨(R (R u28 Z1418 28) u60 60),Z6850,(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,⟨Z2402,Z7701,Z2402,Z2402⟩,Z3445⟩,⟨⟨Z811,(R (R Z5479 u60 60) u124 124),Z811,Z811⟩,⟨Z1717,Z7023,Z1717,Z1717⟩,(R u121 Z2542 121),Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3691,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R (R Z5501 u60 60) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1743,Z7032,Z1743,Z1743⟩,(R u121 Z2551 121)⟩,⟨⟨(R u7 Z314 7),Z3875,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1019 u82 82),(R (R Z5772 u60 60) u124 124),(R Z1019 u82 82),(R Z1019 u82 82)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7283 u75 75),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R (R Z2767 u118 118) u119 119) u125 125)⟩,⟨⟨Z482,Z4926,Z482,Z482⟩,⟨Z1205,Z6471,Z1205,Z1205⟩,⟨Z2164,(R Z7490 u82 82),Z2164,Z2164⟩,(R Z3069 u124 124)⟩,⟨⟨(R Z651 u69 69),(R (R Z5192 u60 60) u124 124),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1470 u30 30),Z6869,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2408,Z7719,Z2408,Z2408⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3752,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,(R (R Z5575 u60 60) u124 124),Z917,Z917⟩,⟨(R (R Z1787 u3 3) u36 36),(R Z7092 u82 82),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,Z2618⟩,⟨⟨(R u7 Z339 7),Z4750,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1060,(R (R Z5812 u60 60) u124 124),Z1060,Z1060⟩,⟨(R u71 Z2016 71),Z7347,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2885⟩,⟨⟨(R Z519 u3 3),(R (R Z4977 u60 60) u124 124),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u57 Z1242 57),Z6691,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2216,(R (R Z7538 u82 82) u119 119),Z2216,Z2216⟩,(R (R (R Z3261 u119 119) u125 125) u128 128)⟩,⟨⟨(R u94 Z695 94),(R (R Z5296 u60 60) u124 124),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R (R u94 Z1547 94) u96 96),Z6892,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2434,Z7787,Z2434,Z2434⟩,Z3506⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3787,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z961,(R (R Z5675 u36 36) u100 100),Z961,Z961⟩,⟨(R Z1895 u5 5),(R Z7172 u119 119),(R Z1895 u5 5),(R Z1895 u5 5)⟩,(R Z2662 u119 119)⟩,⟨⟨Z386,Z4816,Z386,Z386⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5858 u60 60) u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2071,Z7392,Z2071,Z2071⟩,(R u57 Z2937 57)⟩,⟨⟨Z564,Z5053,Z564,Z564⟩,⟨(R u28 Z1302 28),(R Z6758 u75 75),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2249,Z7586,Z2249,Z2249⟩,Z3353⟩,⟨⟨(R u71 Z745 71),(R (R Z5358 u36 36) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1598,Z6928,Z1598,Z1598⟩,⟨Z2454,Z7844,Z2454,Z2454⟩,Z3586⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3827,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u28 Z981 28),(R (R Z5701 u36 36) u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1923 u69 69),(R Z7234 u75 75),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2705⟩,⟨⟨Z457,Z4879,Z457,Z457⟩,⟨(R u71 Z1158 71),Z6155,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),Z7441,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z615,(R (R Z5134 u36 36) u100 100),Z615,Z615⟩,⟨(R (R Z1390 u75 75) u92 92),Z6812,(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R Z2319 u46 46),Z7667,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3413⟩,⟨⟨Z791,(R (R Z5417 u60 60) u124 124),Z791,Z791⟩,⟨(R u65 Z1689 65),Z6980,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2505 u128 128),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3713,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z859 u82 82),(R (R Z5521 u36 36) u100 100),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1756,(R Z7047 u75 75),Z1756,Z1756⟩,Z2576⟩,⟨⟨(R u71 Z320 71),Z3879,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1023,(R (R Z5781 u60 60) u124 124),Z1023,Z1023⟩,⟨(R u7 Z1984 7),(R Z7293 u82 82),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2826⟩,⟨⟨Z488,Z4941,Z488,Z488⟩,⟨Z1220,Z6497,Z1220,Z1220⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7506 u82 82),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z657,Z5225,Z657,Z657⟩,⟨(R u94 Z1476 94),(R Z6873 u119 119),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2415,(R Z7726 u119 119),Z2415,Z2415⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3757,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z938 u3 3),(R (R Z5584 u60 60) u124 124),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1803,Z7122,Z1803,Z1803⟩,Z2630⟩,⟨⟨(R u7 Z343 7),Z4774,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1070 u69 69),(R (R Z5826 u60 60) u124 124),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2032,Z7366,Z2032,Z2032⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u28 Z549 28),(R (R Z4997 u36 36) u100 100),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u121 Z1265 121),Z6713,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2223,(R Z7554 u82 82),Z2223,Z2223⟩,Z3319⟩,⟨⟨(R u7 Z710 7),(R (R Z5308 u60 60) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u32 Z1556 32),Z6896,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2439,Z7792,Z2439,Z2439⟩,Z3522⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u36 36),Z3801,(R (R Z166 u3 3) u36 36),(R (R Z166 u3 3) u36 36)⟩,⟨(R Z968 u67 67),(R (R Z5683 u36 36) u100 100),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨Z1900,(R Z7185 u75 75),Z1900,Z1900⟩,Z2666⟩,⟨⟨(R u1 Z398 1),(R (R Z4842 u36 36) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1125 u82 82) u118 118),(R (R Z5866 u60 60) u124 124),(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨(R Z2078 u100 100),(R Z7400 u82 82),(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u57 Z2943 57)⟩,⟨⟨Z585,Z5066,Z585,Z585⟩,⟨Z1341,Z6775,Z1341,Z1341⟩,⟨Z2275,Z7618,Z2275,Z2275⟩,Z3372⟩,⟨⟨Z758,Z5374,Z758,Z758⟩,⟨(R Z1603 u96 96),Z6940,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2472,(R Z7848 u119 119),Z2472,Z2472⟩,Z3594⟩⟩,⟨⟨⟨Z288,Z3833,Z288,Z288⟩,⟨(R u28 Z985 28),(R (R (R (R Z5707 u36 36) u60 60) u100 100) u124 124),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1931,(R Z7259 u75 75),Z1931,Z1931⟩,(R (R Z2716 u100 100) u124 124)⟩,⟨⟨Z462,Z4888,Z462,Z462⟩,⟨(R u71 Z1169 71),Z6257,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2123 121),Z7456,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3029 57)⟩,⟨⟨Z626,(R (R Z5146 u60 60) u124 124),Z626,Z626⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6830,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2336,(R Z7677 u119 119),Z2336,Z2336⟩,Z3424⟩,⟨⟨Z802,(R (R Z5450 u36 36) u100 100),Z802,Z802⟩,⟨(R u65 Z1698 65),Z6990,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2512 57),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z877,(R (R Z5531 u36 36) u100 100),Z877,Z877⟩,⟨(R Z1760 u100 100),Z7064,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R Z2586 u54 54)⟩,⟨⟨(R u71 Z331 71),Z3883,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1046 u5 5),Z5785,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u7 Z1992 7),Z7303,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2839⟩,⟨⟨Z492,Z4948,Z492,Z492⟩,⟨(R Z1229 u96 96),Z6587,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z7515 u82 82),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R (R Z5256 u36 36) u60 60) u100 100) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1487,(R Z6880 u119 119),Z1487,Z1487⟩,⟨Z2424,Z7730,Z2424,Z2424⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z943 u3 3),(R (R Z5657 u36 36) u100 100),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z7144 u119 119),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,Z2642⟩,⟨⟨(R u71 Z363 71),Z4783,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1075 u69 69),(R (R Z5835 u60 60) u124 124),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R Z2052 u36 36),Z7377,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R (R (R Z2925 u118 118) u119 119) u128 128)⟩,⟨⟨Z553,Z5017,Z553,Z553⟩,⟨(R u121 Z1276 121),Z6725,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2237 u75 75),(R (R Z7560 u82 82) u119 119),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3323⟩,⟨⟨(R u7 Z719 7),(R (R Z5325 u60 60) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1566,(R Z6900 u119 119),Z1566,Z1566⟩,⟨Z2444,(R Z7811 u119 119),Z2444,Z2444⟩,Z3534⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3818,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u28 Z972 28),(R (R Z5689 u36 36) u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1908,(R (R Z7203 u75 75) u82 82),Z1908,Z1908⟩,Z2679⟩,⟨⟨(R u65 Z430 65),Z4864,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1137 7),(R (R Z5872 u60 60) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,(R (R Z7410 u82 82) u119 119),Z2083,Z2083⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R Z595 u75 75) u92 92),(R (R Z5090 u36 36) u100 100),(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨(R u28 Z1348 28),Z6789,(R u28 Z1348 28),(R u28 Z1348 28)⟩,⟨(R Z2291 u124 124),(R Z7622 u119 119),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3380⟩,⟨⟨(R u32 Z772 32),(R (R Z5395 u60 60) u124 124),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z6950 u82 82),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R (R Z2480 u46 46) u64 64),Z3609⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3840,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z989,(R (R Z5736 u60 60) u124 124),Z989,Z989⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7267 u75 75),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2731⟩,⟨⟨Z469,Z4900,Z469,Z469⟩,⟨(R u32 Z1184 32),Z6313,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2131,Z7464,Z2131,Z2131⟩,(R u57 Z3033 57)⟩,⟨⟨Z637,Z5164,Z637,Z637⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6836,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7687 u119 119),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3430⟩,⟨⟨(R Z808 u96 96),(R (R Z5462 u60 60) u124 124),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u65 Z1704 65),(R Z7015 u119 119),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2535 121),Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3738,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z884,Z5562,Z884,Z884⟩,⟨(R Z1764 u100 100),Z7078,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R (R Z2611 u82 82) u118 118) u122 122)⟩,⟨⟨(R u7 Z335 7),Z4733,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1050,(R (R Z5794 u60 60) u124 124),Z1050,Z1050⟩,⟨(R u7 Z1997 7),Z7326,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2850⟩,⟨⟨(R Z514 u3 3),Z4956,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R Z1233 u96 96),Z6615,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2196,(R Z7520 u82 82),Z2196,Z2196⟩,Z3256⟩,⟨⟨(R u94 Z681 94),(R (R Z5275 u60 60) u124 124),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z6887 u82 82),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2429,Z7772,Z2429,Z2429⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3780,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z950,(R (R Z5666 u36 36) u100 100),Z950,Z950⟩,⟨Z1873,Z7163,Z1873,Z1873⟩,Z2655⟩,⟨⟨(R u71 Z367 71),Z4798,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1082,(R (R Z5848 u60 60) u124 124),Z1082,Z1082⟩,⟨Z2058,Z7386,Z2058,Z2058⟩,(R (R Z2930 u118 118) u128 128)⟩,⟨⟨(R u28 Z558 28),(R (R Z5040 u60 60) u124 124),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1282,Z6744,Z1282,Z1282⟩,⟨(R Z2241 u75 75),(R (R Z7566 u82 82) u119 119),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3335⟩,⟨⟨(R u7 Z725 7),Z5339,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1592,(R Z6911 u75 75),Z1592,Z1592⟩,⟨Z2450,Z7833,Z2450,Z2450⟩,Z3566⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z3823,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨Z976,(R (R (R (R Z5696 u36 36) u60 60) u100 100) u124 124),Z976,Z976⟩,⟨(R Z1919 u69 69),(R (R Z7211 u75 75) u82 82),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R (R Z2692 u36 36) u60 60)⟩,⟨⟨Z450,Z4869,Z450,Z450⟩,⟨(R u7 Z1145 7),Z6041,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2097 57),Z7428,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z2961 121)⟩,⟨⟨Z599,(R (R Z5127 u36 36) u100 100),Z599,Z599⟩,⟨Z1378,(R Z6798 u82 82),Z1378,Z1378⟩,⟨Z2295,Z7654,Z2295,Z2295⟩,Z3386⟩,⟨⟨(R u32 Z778 32),(R (R Z5410 u60 60) u124 124),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1659,Z6965,Z1659,Z1659⟩,Z2498,Z3614⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3866,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1006,(R (R Z5750 u60 60) u124 124),Z1006,Z1006⟩,⟨Z1963,(R Z7279 u75 75),Z1963,Z1963⟩,(R Z2741 u54 54)⟩,⟨⟨Z477,Z4914,Z477,Z477⟩,⟨(R u32 Z1197 32),Z6425,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2157 u46 46),Z7479,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 Z3057 121)⟩,⟨⟨(R Z646 u69 69),(R (R Z5181 u60 60) u124 124),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1447,(R Z6855 u119 119),Z1447,Z1447⟩,⟨Z2403,Z7702,Z2403,Z2403⟩,Z3446⟩,⟨⟨(R u1 Z814 1),(R (R Z5486 u60 60) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1720,(R Z7026 u119 119),Z1720,Z1720⟩,(R u121 Z2544 121),Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3696,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R (R Z5504 u60 60) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1744,(R Z7033 u119 119),Z1744,Z1744⟩,Z2556⟩,⟨⟨(R u7 Z315 7),Z3876,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1020 u82 82) u92 92),(R (R Z5777 u60 60) u124 124),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7287 u75 75),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R (R Z2769 u118 118) u119 119) u125 125)⟩,⟨⟨Z484,Z4927,Z484,Z484⟩,⟨Z1209,Z6477,Z1209,Z1209⟩,⟨Z2166,(R Z7495 u82 82),Z2166,Z2166⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z652,(R (R Z5206 u60 60) u124 124),Z652,Z652⟩,⟨(R Z1471 u30 30),Z6870,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2411,Z7720,Z2411,Z2411⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3754,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z924,(R (R Z5579 u60 60) u124 124),Z924,Z924⟩,⟨(R (R Z1788 u3 3) u36 36),Z7101,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,Z2619⟩,⟨⟨(R u7 Z340 7),Z4754,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1062,(R (R Z5814 u60 60) u124 124),Z1062,Z1062⟩,⟨(R u71 Z2018 71),Z7349,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2888⟩,⟨⟨Z546,(R (R Z4991 u36 36) u100 100),Z546,Z546⟩,⟨(R u57 Z1244 57),Z6695,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2217,(R (R Z7551 u82 82) u119 119),Z2217,Z2217⟩,(R (R Z3263 u119 119) u125 125)⟩,⟨⟨(R Z700 u110 110),(R (R Z5301 u60 60) u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1553,Z6893,Z1553,Z1553⟩,⟨Z2435,Z7788,Z2435,Z2435⟩,Z3517⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3795,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨(R Z964 u67 67),(R (R (R (R Z5678 u36 36) u60 60) u100 100) u124 124),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R Z1897 u5 5),(R Z7179 u75 75),(R Z1897 u5 5),(R Z1897 u5 5)⟩,Z2663⟩,⟨⟨Z387,Z4822,Z387,Z387⟩,⟨(R u94 Z1104 94),(R (R Z5860 u60 60) u124 124),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2072,(R Z7394 u119 119),Z2072,Z2072⟩,(R u57 Z2940 57)⟩,⟨⟨(R u28 Z565 28),(R (R Z5054 u60 60) u124 124),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1313 u30 30),(R Z6760 u75 75),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2255,Z7599,Z2255,Z2255⟩,Z3355⟩,⟨⟨(R u71 Z746 71),(R (R Z5359 u36 36) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1600 u96 96),Z6930,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2459,(R Z7845 u119 119),Z2459,Z2459⟩,Z3589⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3828,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z982,(R (R (R (R Z5703 u36 36) u60 60) u100 100) u124 124),Z982,Z982⟩,⟨Z1924,(R Z7239 u75 75),Z1924,Z1924⟩,(R (R Z2713 u100 100) u124 124)⟩,⟨⟨Z459,(R (R Z4881 u60 60) u124 124),Z459,Z459⟩,⟨(R u71 Z1161 71),(R Z6209 u75 75),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),Z7442,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R Z620 u5 5),(R (R Z5135 u36 36) u100 100),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R (R Z1391 u75 75) u92 92),Z6816,(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R Z2320 u46 46),Z7673,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3415⟩,⟨⟨Z795,Z5421,Z795,Z795⟩,⟨(R u65 Z1692 65),Z6983,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2506 u110 110) u128 128),Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3715,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z868,(R (R Z5522 u36 36) u100 100),Z868,Z868⟩,⟨Z1757,(R Z7049 u75 75),Z1757,Z1757⟩,(R Z2581 u54 54)⟩,⟨⟨(R u71 Z321 71),Z3880,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1025,Z5782,Z1025,Z1025⟩,⟨(R u7 Z1986 7),Z7296,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2827⟩,⟨⟨Z489,Z4944,Z489,Z489⟩,⟨Z1221,Z6513,Z1221,Z1221⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7508 u82 82),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩,⟨⟨Z663,(R (R Z5233 u60 60) u124 124),Z663,Z663⟩,⟨(R u94 Z1481 94),Z6874,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2417,Z7727,Z2417,Z2417⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z940 u3 3),(R (R Z5586 u60 60) u124 124),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1805,Z7124,Z1805,Z1805⟩,Z2632⟩,⟨⟨(R u7 Z344 7),Z4775,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1072 u69 69),(R (R Z5830 u60 60) u124 124),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2038,Z7367,Z2038,Z2038⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z550,(R (R (R (R Z5000 u36 36) u60 60) u100 100) u124 124),Z550,Z550⟩,⟨(R u121 Z1270 121),(R Z6717 u82 82),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2226,(R Z7555 u82 82),Z2226,Z2226⟩,Z3320⟩,⟨⟨(R u7 Z713 7),(R (R Z5310 u60 60) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u32 Z1557 32),Z6897,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2440,(R Z7796 u119 119),Z2440,Z2440⟩,Z3524⟩⟩,⟨⟨⟨Z179,Z3803,Z179,Z179⟩,⟨(R Z969 u67 67),(R (R Z5684 u36 36) u100 100),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1902,(R Z7193 u75 75),Z1902,Z1902⟩,Z2667⟩,⟨⟨(R u65 Z418 65),(R (R Z4843 u36 36) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1129,(R (R Z5868 u60 60) u124 124),Z1129,Z1129⟩,⟨(R Z2079 u100 100),(R Z7402 u82 82),(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u57 Z2944 57)⟩,⟨⟨Z587,Z5067,Z587,Z587⟩,⟨(R u28 Z1342 28),(R Z6779 u82 82),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2281,Z7619,Z2281,Z2281⟩,Z3373⟩,⟨⟨(R u32 Z768 32),(R (R Z5380 u60 60) u124 124),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R Z1604 u96 96),Z6942,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7850 u119 119),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3595⟩⟩,⟨⟨⟨Z289,Z3835,Z289,Z289⟩,⟨Z986,(R (R Z5715 u60 60) u124 124),Z986,Z986⟩,⟨Z1937,(R Z7261 u75 75),Z1937,Z1937⟩,(R (R Z2717 u100 100) u124 124)⟩,⟨⟨Z464,(R (R Z4892 u60 60) u124 124),Z464,Z464⟩,⟨(R u71 Z1172 71),Z6277,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2125 121),Z7457,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3030 57)⟩,⟨⟨Z629,(R (R Z5155 u60 60) u124 124),Z629,Z629⟩,⟨(R u28 Z1396 28),Z6833,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7682,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3425⟩,⟨⟨(R Z805 u96 96),(R (R (R (R Z5452 u36 36) u60 60) u100 100) u124 124),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u65 Z1700 65),Z7003,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2518 57),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z879,(R (R Z5540 u60 60) u124 124),Z879,Z879⟩,⟨(R Z1761 u100 100),Z7071,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R Z2607 u118 118) u122 122)⟩,⟨⟨(R u71 Z332 71),Z3884,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1047 u5 5),(R (R Z5786 u60 60) u124 124),(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨(R u7 Z1993 7),(R Z7309 u82 82),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2846⟩,⟨⟨Z499,(R (R Z4950 u60 60) u124 124),Z499,Z499⟩,⟨(R Z1230 u96 96),Z6589,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2189,(R Z7516 u82 82),Z2189,Z2189⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5257 u36 36) u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1499 u125 125),(R Z6884 u75 75),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2426,(R Z7731 u119 119),Z2426,Z2426⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3775,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z945,(R (R Z5660 u36 36) u100 100),Z945,Z945⟩,⟨(R (R Z1816 u67 67) u100 100),Z7148,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,Z2643⟩,⟨⟨(R u71 Z364 71),Z4785,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1076,(R (R Z5837 u60 60) u124 124),Z1076,Z1076⟩,⟨(R Z2053 u36 36),Z7383,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R (R (R Z2926 u118 118) u119 119) u128 128)⟩,⟨⟨(R u28 Z554 28),(R (R Z5019 u60 60) u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u121 Z1277 121),Z6727,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2238 u75 75),(R Z7561 u82 82),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3325⟩,⟨⟨(R u7 Z720 7),Z5326,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1579,(R (R Z6903 u75 75) u82 82),Z1579,Z1579⟩,⟨Z2446,(R Z7816 u119 119),Z2446,Z2446⟩,Z3545⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3820,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨Z973,(R (R Z5690 u36 36) u100 100),Z973,Z973⟩,⟨Z1909,(R (R Z7204 u75 75) u82 82),Z1909,Z1909⟩,(R Z2689 u36 36)⟩,⟨⟨(R u65 Z431 65),(R (R Z4866 u60 60) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1139 7),Z6015,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2086 57),Z7414,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2955 121)⟩,⟨⟨(R (R Z596 u75 75) u92 92),(R (R Z5100 u60 60) u124 124),(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R u28 Z1349 28),(R Z6793 u82 82),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2292 u100 100) u124 124),Z7637,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3382⟩,⟨⟨(R u32 Z774 32),Z5396,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u32 Z1614 32),(R Z6953 u82 82),(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2485,Z3610⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3841,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u28 Z990 28),(R (R Z5741 u60 60) u124 124),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1951,(R Z7270 u75 75),Z1951,Z1951⟩,Z2735⟩,⟨⟨Z470,(R (R Z4901 u60 60) u124 124),Z470,Z470⟩,⟨(R u32 Z1193 32),Z6333,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2136,(R Z7467 u119 119),Z2136,Z2136⟩,(R u57 Z3034 57)⟩,⟨⟨Z638,(R (R Z5170 u60 60) u124 124),Z638,Z638⟩,⟨(R u32 (R u28 Z1406 28) 32),Z6837,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R Z2347 u125 125),Z7699,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3441⟩,⟨⟨(R Z809 u96 96),Z5465,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1706,Z7016,Z1706,Z1706⟩,(R u121 Z2538 121),Z3665⟩⟩⟩,⟨⟨⟨⟨Z35,Z3739,Z35,Z35⟩,⟨Z885,(R (R Z5564 u60 60) u124 124),Z885,Z885⟩,⟨Z1765,(R Z7088 u82 82),Z1765,Z1765⟩,(R (R (R Z2612 u82 82) u118 118) u122 122)⟩,⟨⟨(R u7 Z336 7),Z4737,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1053,(R (R Z5800 u60 60) u124 124),Z1053,Z1053⟩,⟨(R u71 Z2007 71),Z7328,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2851⟩,⟨⟨(R Z515 u3 3),Z4962,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R Z1234 u96 96),Z6639,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2198,(R Z7533 u82 82),Z2198,Z2198⟩,(R (R (R Z3258 u119 119) u125 125) u128 128)⟩,⟨⟨Z689,Z5276,Z689,Z689⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6888,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2430,Z7776,Z2430,Z2430⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3782,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z952,(R (R Z5667 u36 36) u100 100),Z952,Z952⟩,⟨Z1879,Z7167,Z1879,Z1879⟩,Z2659⟩,⟨⟨(R u71 Z368 71),Z4799,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1088,(R (R Z5850 u60 60) u124 124),Z1088,Z1088⟩,⟨Z2059,(R Z7387 u119 119),Z2059,Z2059⟩,(R u57 Z2933 57)⟩,⟨⟨(R u28 Z560 28),(R (R Z5045 u60 60) u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1288,(R Z6748 u75 75),Z1288,Z1288⟩,⟨Z2242,Z7572,Z2242,Z2242⟩,Z3341⟩,⟨⟨(R u71 Z733 71),(R (R Z5352 u36 36) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1594,(R Z6913 u75 75),Z1594,Z1594⟩,⟨Z2451,Z7837,Z2451,Z2451⟩,Z3569⟩⟩,⟨⟨⟨Z247,Z3824,Z247,Z247⟩,⟨(R u28 Z978 28),(R (R Z5698 u36 36) u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1920 u69 69),(R Z7221 u75 75),(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2693⟩,⟨⟨Z452,(R (R Z4874 u60 60) u124 124),Z452,Z452⟩,⟨(R u7 Z1146 7),Z6043,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2099 57),Z7430,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z2962 121)⟩,⟨⟨Z602,(R (R Z5128 u36 36) u100 100),Z602,Z602⟩,⟨Z1385,(R Z6800 u82 82),Z1385,Z1385⟩,⟨Z2310,Z7656,Z2310,Z2310⟩,Z3388⟩,⟨⟨Z780,(R (R Z5413 u60 60) u124 124),Z780,Z780⟩,⟨(R u1 Z1663 1),Z6967,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2501 u110 110) u128 128),Z3615⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3868,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1015,(R (R Z5752 u60 60) u124 124),Z1015,Z1015⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7280 u75 75),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R Z2744 u54 54)⟩,⟨⟨Z479,Z4915,Z479,Z479⟩,⟨Z1198,Z6427,Z1198,Z1198⟩,⟨(R Z2159 u46 46),Z7483,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z647 u69 69),(R (R Z5185 u60 60) u124 124),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1461,Z6857,Z1461,Z1461⟩,⟨Z2404,Z7703,Z2404,Z2404⟩,Z3447⟩,⟨⟨(R u1 Z817 1),(R (R Z5492 u60 60) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,Z7027,Z1729,Z1729⟩,(R u121 Z2547 121),Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3707,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R (R Z5506 u60 60) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1746,(R Z7036 u119 119),Z1746,Z1746⟩,Z2560⟩,⟨⟨(R u7 Z316 7),Z3877,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1021 u92 92),Z5779,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1977,(R (R Z7289 u75 75) u119 119),Z1977,Z1977⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z486,Z4931,Z486,Z486⟩,⟨Z1212,Z6479,Z1212,Z1212⟩,⟨Z2171,(R Z7499 u82 82),Z2171,Z2171⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z653,Z5218,Z653,Z653⟩,⟨(R Z1472 u30 30),Z6871,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2412,Z7723,Z2412,Z2412⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3755,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z926,(R (R Z5582 u60 60) u124 124),Z926,Z926⟩,⟨(R (R Z1790 u3 3) u36 36),Z7112,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,Z2620⟩,⟨⟨(R u7 Z341 7),Z4761,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1064,(R (R Z5816 u60 60) u124 124),Z1064,Z1064⟩,⟨(R u71 Z2021 71),Z7351,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2897⟩,⟨⟨Z547,(R (R Z4992 u36 36) u100 100),Z547,Z547⟩,⟨(R u57 Z1245 57),(R Z6697 u119 119),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2220,(R Z7552 u82 82),Z2220,Z2220⟩,Z3317⟩,⟨⟨Z705,Z5304,Z705,Z705⟩,⟨(R u32 Z1554 32),Z6894,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2437,(R Z7790 u119 119),Z2437,Z2437⟩,Z3519⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3799,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨(R Z966 u67 67),(R (R Z5681 u36 36) u100 100),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1898,(R Z7182 u75 75),Z1898,Z1898⟩,(R Z2664 u119 119)⟩,⟨⟨(R u1 Z389 1),(R (R Z4824 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u94 Z1110 94),(R (R Z5862 u60 60) u124 124),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2076,(R Z7397 u119 119),Z2076,Z2076⟩,(R u57 Z2941 57)⟩,⟨⟨(R u28 Z566 28),(R (R Z5056 u60 60) u124 124),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u94 Z1320 94),Z6764,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2269,Z7606,Z2269,Z2269⟩,Z3357⟩,⟨⟨(R u71 Z751 71),(R (R (R (R Z5361 u36 36) u60 60) u100 100) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1601 u96 96),Z6935,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2461,Z7846,Z2461,Z2461⟩,Z3591⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3829,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z983,(R (R Z5704 u36 36) u100 100),Z983,Z983⟩,⟨Z1925,(R Z7242 u75 75),Z1925,Z1925⟩,(R Z2714 u124 124)⟩,⟨⟨Z460,Z4882,Z460,Z460⟩,⟨(R u71 Z1163 71),(R Z6219 u75 75),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),Z7453,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R Z621 u5 5),(R (R (R (R Z5136 u36 36) u60 60) u100 100) u124 124),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R (R Z1392 u75 75) u92 92),Z6818,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨Z2332,Z7674,Z2332,Z2332⟩,Z3418⟩,⟨⟨Z797,(R (R Z5429 u60 60) u124 124),Z797,Z797⟩,⟨(R u65 Z1694 65),Z6986,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2507,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,(R (R Z5527 u36 36) u100 100),Z873,Z873⟩,⟨Z1758,Z7059,Z1758,Z1758⟩,(R Z2582 u54 54)⟩,⟨⟨(R u71 Z322 71),Z3881,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1032,Z5783,Z1032,Z1032⟩,⟨(R u7 Z1987 7),Z7298,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2830⟩,⟨⟨Z490,Z4945,Z490,Z490⟩,⟨Z1224,Z6517,Z1224,Z1224⟩,⟨(R Z2186 u122 122),(R Z7510 u82 82),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3211⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5248 u36 36) u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1484,Z6878,Z1484,Z1484⟩,⟨Z2418,Z7728,Z2418,Z2418⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z941 u3 3),(R (R Z5655 u36 36) u100 100),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R (R Z1813 u67 67) u100 100),Z7139,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,Z2635⟩,⟨⟨(R u71 Z361 71),Z4777,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1073 u69 69),(R (R Z5833 u60 60) u124 124),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2044,Z7372,Z2044,Z2044⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨Z551,(R (R Z5010 u60 60) u124 124),Z551,Z551⟩,⟨(R u121 Z1271 121),Z6719,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2232,(R (R Z7556 u82 82) u119 119),Z2232,Z2232⟩,Z3321⟩,⟨⟨(R u7 Z714 7),(R (R Z5312 u60 60) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u32 Z1560 32),Z6898,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2441,Z7808,Z2441,Z2441⟩,Z3525⟩⟩,⟨⟨⟨Z181,Z3805,Z181,Z181⟩,⟨Z970,(R (R (R (R Z5685 u36 36) u60 60) u100 100) u124 124),Z970,Z970⟩,⟨Z1903,(R Z7196 u75 75),Z1903,Z1903⟩,Z2670⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z4847 u36 36) u60 60) u100 100) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1132 7),(R (R Z5869 u60 60) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2081 u100 100),(R Z7405 u82 82),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u57 Z2945 57)⟩,⟨⟨Z590,(R (R Z5071 u60 60) u124 124),Z590,Z590⟩,⟨(R u28 Z1346 28),Z6782,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2289 u100 100) u124 124),Z7620,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3375⟩,⟨⟨(R u32 Z770 32),Z5381,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1605,(R Z6945 u119 119),Z1605,Z1605⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7851 u119 119),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3596⟩⟩,⟨⟨⟨Z291,Z3837,Z291,Z291⟩,⟨(R u28 Z987 28),(R (R Z5723 u60 60) u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7262 u75 75),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R Z2718 u100 100) u124 124)⟩,⟨⟨Z466,(R (R Z4896 u60 60) u124 124),Z466,Z466⟩,⟨(R Z1177 u119 119),Z6279,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u121 Z2126 121),Z7458,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3031 57)⟩,⟨⟨Z632,Z5160,Z632,Z632⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6834,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7684 u119 119),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3427⟩,⟨⟨Z806,(R (R Z5453 u36 36) u100 100),Z806,Z806⟩,⟨(R u65 Z1701 65),Z7005,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z2521 57),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,(R (R Z5549 u60 60) u124 124),Z882,Z882⟩,⟨(R Z1762 u100 100),Z7073,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R (R Z2608 u82 82) u118 118) u122 122)⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z3885,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R Z1048 u5 5),Z5787,(R Z1048 u5 5),(R Z1048 u5 5)⟩,⟨(R u7 Z1995 7),(R Z7314 u82 82),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2848⟩,⟨⟨Z500,Z4951,Z500,Z500⟩,⟨Z1231,(R Z6597 u119 119),Z1231,Z1231⟩,⟨Z2191,(R Z7517 u82 82),Z2191,Z2191⟩,(R Z3234 u64 64)⟩,⟨⟨Z679,(R (R Z5266 u60 60) u124 124),Z679,Z679⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6885,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2427,(R Z7732 u119 119),Z2427,Z2427⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3776,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z947,(R (R (R (R Z5661 u36 36) u60 60) u100 100) u124 124),Z947,Z947⟩,⟨(R Z1817 u67 67),Z7158,(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z2647⟩,⟨⟨(R u71 Z365 71),Z4795,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1077,(R (R Z5841 u60 60) u124 124),Z1077,Z1077⟩,⟨Z2054,Z7384,Z2054,Z2054⟩,(R (R Z2927 u118 118) u119 119)⟩,⟨⟨Z555,(R (R Z5027 u60 60) u124 124),Z555,Z555⟩,⟨(R u121 Z1279 121),(R Z6731 u75 75),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2239 u75 75),(R (R Z7563 u82 82) u119 119),(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3326⟩,⟨⟨(R u7 Z722 7),Z5330,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1590,(R Z6905 u75 75),Z1590,Z1590⟩,⟨Z2448,(R Z7817 u119 119),Z2448,Z2448⟩,Z3546⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z3821,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨Z974,(R (R (R (R Z5691 u36 36) u60 60) u100 100) u124 124),Z974,Z974⟩,⟨Z1911,(R (R Z7209 u75 75) u82 82),Z1911,Z1911⟩,(R (R Z2690 u36 36) u60 60)⟩,⟨⟨(R Z436 u75 75),Z4867,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u7 Z1141 7),Z6029,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),Z7417,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2956 121)⟩,⟨⟨(R (R Z597 u75 75) u92 92),Z5111,(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨(R u28 Z1350 28),(R Z6794 u82 82),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R (R Z2293 u100 100) u124 124),Z7639,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3384⟩,⟨⟨(R u32 Z775 32),(R (R Z5401 u60 60) u124 124),(R u32 Z775 32),(R u32 Z775 32)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z6955 u82 82),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2487,Z3611⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3854,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1002,(R (R Z5745 u60 60) u124 124),Z1002,Z1002⟩,⟨Z1954,(R Z7272 u75 75),Z1954,Z1954⟩,Z2738⟩,⟨⟨Z473,(R (R Z4903 u60 60) u124 124),Z473,Z473⟩,⟨Z1194,(R Z6387 u82 82),Z1194,Z1194⟩,⟨Z2145,Z7470,Z2145,Z2145⟩,(R u121 Z3055 121)⟩,⟨⟨Z641,Z5173,Z641,Z641⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z6838 u119 119),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2401,Z7700,Z2401,Z2401⟩,Z3443⟩,⟨⟨(R Z810 u96 96),(R (R Z5471 u60 60) u124 124),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1712,Z7022,Z1712,Z1712⟩,(R u121 Z2541 121),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3741,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z887,Z5565,Z887,Z887⟩,⟨Z1777,(R Z7089 u82 82),Z1777,Z1777⟩,Z2613⟩,⟨⟨(R u7 Z337 7),Z4747,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1054,(R (R Z5805 u60 60) u124 124),Z1054,Z1054⟩,⟨(R u71 Z2010 71),Z7332,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2878⟩,⟨⟨(R Z517 u3 3),(R (R Z4964 u60 60) u124 124),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1235,Z6675,Z1235,Z1235⟩,⟨Z2207,(R Z7534 u82 82),Z2207,Z2207⟩,(R (R (R Z3259 u119 119) u125 125) u128 128)⟩,⟨⟨(R u94 Z690 94),(R (R Z5283 u60 60) u124 124),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6889,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2432,Z7782,Z2432,Z2432⟩,Z3503⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3783,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z954,(R (R Z5669 u36 36) u100 100),Z954,Z954⟩,⟨Z1885,(R Z7169 u119 119),Z1885,Z1885⟩,(R Z2660 u119 119)⟩,⟨⟨(R u71 Z369 71),(R (R Z4811 u60 60) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5852 u60 60) u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2064,Z7388,Z2064,Z2064⟩,(R u57 Z2935 57)⟩,⟨⟨(R u28 Z562 28),(R (R Z5049 u60 60) u124 124),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1290 28),(R Z6749 u75 75),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2243,Z7579,Z2243,Z2243⟩,Z3351⟩,⟨⟨(R u71 Z739 71),(R (R Z5353 u36 36) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1595,Z6923,Z1595,Z1595⟩,⟨Z2452,Z7838,Z2452,Z2452⟩,Z3570⟩⟩,⟨⟨⟨Z267,Z3825,Z267,Z267⟩,⟨(R u28 Z979 28),(R (R Z5699 u36 36) u100 100),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z1921 u69 69),(R Z7227 u75 75),(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2696⟩,⟨⟨Z453,Z4875,Z453,Z453⟩,⟨(R u7 Z1148 7),(R Z6047 u82 82),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2100 57),Z7438,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2963 121)⟩,⟨⟨Z605,(R (R Z5132 u36 36) u100 100),Z605,Z605⟩,⟨(R (R Z1388 u75 75) u92 92),(R Z6804 u82 82),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R Z2316 u46 46),(R Z7659 u119 119),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3390⟩,⟨⟨Z785,Z5414,Z785,Z785⟩,⟨(R u1 Z1666 1),Z6976,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2503 u110 110) u128 128),Z3619⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3873,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1017 u82 82) u92 92),(R (R Z5759 u60 60) u124 124),(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨(R Z1973 u118 118),(R Z7281 u75 75),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2764⟩,⟨⟨Z480,(R (R Z4919 u60 60) u124 124),Z480,Z480⟩,⟨(R u32 Z1200 32),Z6435,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2161 u46 46),(R Z7485 u119 119),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z649 u69 69),(R (R Z5188 u60 60) u124 124),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1464,(R Z6862 u119 119),Z1464,Z1464⟩,⟨Z2406,Z7706,Z2406,Z2406⟩,Z3451⟩,⟨⟨(R u1 Z823 1),Z5495,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1732,(R Z7030 u119 119),Z1732,Z1732⟩,(R u121 Z2548 121),Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34774 ok34774)
