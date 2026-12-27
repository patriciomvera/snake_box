import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s32019 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 128652189450280) (lf 155653) (lf 155653)) (node (lf 14966595743) (lf 1053965470321688630) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311491) (lf 7969714098252183502870) (lf 125907840311491) (lf 125907840311491)) (lf 8855504637150434525356)) (node (node (lf 221195) (lf 9150404799263056248856) (lf 221195) (lf 221195)) (node (lf 1035927981061849222) (lf 1130512367248523272) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062963875027697804) (lf 7231916398394055458848) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 16712130775)) (node (node (lf 10805715081) (lf 819754091852234792) (lf 10805715081) (lf 10805715081)) (node (lf 7449600047) (lf 1130512368859136032) (lf 7449600047) (lf 7449600047)) (node (lf 103367511432038939215151126) (lf 8191246185913173721150) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293463)) (node (node (lf 48929945346069) (lf 1008923975818592300) (lf 48929945346069) (lf 48929945346069)) (node (lf 450601) (lf 1130534362850115672) (lf 450601) (lf 450601)) (lf 1153045214564843680) (lf 3539291))) (node (node (node (lf 1204359) (lf 1035930177937129530) (lf 1204359) (lf 1204359)) (node (lf 725166411895472272) (lf 15034122444) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 12027736550504854511622) (lf 7674701301061115166742) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1076488969238724782)) (node (node (lf 112711552835717) (lf 1080987066072694808) (lf 112711552835717) (lf 112711552835717)) (node (lf 58827831877675) (lf 1130514566540247052) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966989007) (lf 7969741127546529169444) (lf 14966989007) (lf 14966989007)) (lf 140754267570412)) (node (node (lf 14161207443) (lf 1080963973643681832) (lf 14161207443) (lf 14161207443)) (node (lf 7583703081) (lf 1130500274633703462) (lf 7583703081) (lf 7583703081)) (node (lf 66526426882073) (lf 7969903275824812474438) (lf 66526426882073) (lf 66526426882073)) (lf 3408169)) (node (node (lf 88520954929301) (lf 8412535051706494795828) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015911211163) (lf 8781397851398063046664) (lf 105015911211163) (lf 105015911211163)) (lf 195719848542244) (lf 3375473))) (node (node (node (lf 2483134469) (lf 774702701744554008) (lf 2483134469) (lf 2483134469)) (node (lf 12013887651) (lf 136354475966584) (lf 12013887651) (lf 12013887651)) (node (lf 14564253833) (lf 7674566195271317061658) (lf 14564253833) (lf 14564253833)) (lf 974947)) (node (node (lf 647215) (lf 116560313417780) (lf 647215) (lf 647215)) (node (lf 8633913991695749628042) (lf 1130488178931875862) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 132505178595533) (lf 7969930279830390702118) (lf 132505178595533) (lf 132505178595533)) (lf 3252619)) (node (node (lf 117108257235077) (lf 1080981565829988392) (lf 117108257235077) (lf 117108257235077)) (node (lf 12148170899) (lf 1130525563669954602) (lf 12148170899) (lf 12148170899)) (lf 14564368537) (lf 3391803)) (node (node (lf 3959644179) (lf 1026943872423198772) (lf 3959644179) (lf 3959644179)) (node (lf 105015911309471) (lf 7453223273088327909388) (lf 105015911309471) (lf 105015911309471)) (lf 16175128805) (lf 3359103))) (node (node (node (lf 188423) (lf 9150359763266782461976) (lf 188423) (lf 188423)) (node (lf 810742502000967812) (lf 1080992568462671978) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 113813212455107) (lf 7674728324857902694426) (lf 113813212455107) (lf 113813212455107)) (lf 1859795)) (node (node (lf 7600842271574581133446) (lf 136353670201464) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130303739076749) (lf 1130496975293464602) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 8191210149419573297200) (lf 14295916691) (lf 14295916691)) (lf 3260685)) (node (node (lf 84023517546408279781031942) (lf 1008905284120641580) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228309031) (lf 1130517868833275972) (lf 4228309031) (lf 4228309031)) (lf 123710025162911) (lf 3293511)) (node (node (lf 86321998758028) (lf 116561924243510) (lf 86321998758028) (lf 86321998758028)) (node (lf 13624713411) (lf 7969786154746709934100) (lf 13624713411) (lf 13624713411)) (lf 131407546245347) (lf 15033663627)))) (node (node (node (node (lf 286731) (lf 1116987274916986924) (lf 286731) (lf 286731)) (node (lf 12819095703) (lf 8634112154473037873206) (lf 12819095703) (lf 12819095703)) (node (lf 15369674949) (lf 7010510428015306260502) (lf 15369674949) (lf 15369674949)) (lf 7584211047)) (node (node (lf 1269899) (lf 1080976070956417048) (lf 1269899) (lf 1269899)) (node (lf 2751782949) (lf 1130525561388253192) (lf 2751782949) (lf 2751782949)) (node (lf 5436465227) (lf 8191147090228696973344) (lf 5436465227) (lf 5436465227)) (lf 16577650871)) (node (node (lf 14027071633) (lf 1026919677798285352) (lf 14027071633) (lf 14027071633)) (node (lf 16040468655) (lf 1130525562998865952) (lf 16040468655) (lf 16040468655)) (node (lf 135804250415255) (lf 8781587032269226901566) (lf 135804250415255) (lf 135804250415255)) (lf 3244315)) (node (node (lf 1677910025) (lf 1080987067414872108) (lf 1677910025) (lf 1677910025)) (node (lf 434217) (lf 7010429355525432049672) (lf 434217) (lf 434217)) (lf 7181492323) (lf 3391845))) (node (node (node (lf 1335435) (lf 14228750475) (lf 1335435) (lf 1335435)) (node (lf 1008894837687255184) (lf 128657894506602) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 15503777987) (lf 7305793441184017317910) (lf 15503777987) (lf 15503777987)) (lf 202317723713584)) (node (node (lf 7527046280383705464964) (lf 9150666008041444212760) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90068884532267570048622602) (lf 1130485979774369812) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040714443) (lf 7969786163542802956324) (lf 16040714443) (lf 16040714443)) (lf 210014640652350)) (node (node (lf 10182836929063844724740) (lf 1053944574500093992) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 97318457409680) (lf 1130514568285077542) (lf 97318457409680) (lf 97318457409680)) (node (lf 136903762043093) (lf 8781587036667273412678) (lf 136903762043093) (lf 136903762043093)) (lf 3260715)) (node (node (lf 119307817394327) (lf 9150404814656219037748) (lf 119307817394327) (lf 119307817394327)) (node (lf 1126002723126591642) (lf 8781442887394336833544) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 15369543845) (lf 3482023))) (node (node (node (lf 4630814725) (lf 112160386908184) (lf 4630814725) (lf 4630814725)) (node (lf 29140078370853) (lf 1117021364676395114) (lf 29140078370853) (lf 29140078370853)) (node (lf 1777861) (lf 6493992588950267789338) (lf 1777861) (lf 1777861)) (lf 1666396739890462770)) (node (node (lf 1302673) (lf 116560447635510) (lf 1302673) (lf 1302673)) (node (lf 24741897609229) (lf 1130496975025029142) (lf 24741897609229) (lf 24741897609229)) (node (lf 16174948557) (lf 7969786166841337839658) (lf 16174948557) (lf 16174948557)) (lf 3350935)) (node (node (lf 117110136348821) (lf 131956428636200) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550824099) (lf 1130514568956166192) (lf 12550824099) (lf 12550824099)) (lf 136904298930329) (lf 3375425)) (node (node (lf 6862900449933387776138) (lf 1117015864970772532) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015575691422) (lf 7969759128750899150860) (lf 105015575691422) (lf 105015575691422)) (lf 1974503) (lf 3473791))) (node (node (node (lf 1237127) (lf 8412526029114077249560) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 9150666050922397696102) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8634004080183119200394) (lf 7969885237237047148570) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2040053)) (node (node (lf 3288473613) (lf 1053968767111741542) (lf 3288473613) (lf 3288473613)) (node (lf 1062944631225090188) (lf 1130512368456482842) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 117112149942421) (lf 7969885249331675054128) (lf 117112149942421) (lf 117112149942421)) (lf 3211535)) (node (node (lf 118209782161559) (lf 6863008545114027376684) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642841255) (lf 1130517868967493702) (lf 105015642841255) (lf 105015642841255)) (lf 123160269275294) (lf 3342667)) (node (node (lf 2214846487) (lf 1053954475205410870) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 7969930269934786052116) (lf 14161633475) (lf 14161633475)) (lf 9224444023324234301610) (lf 100064618266664)))) (node (node (node (node (lf 548899) (lf 1116991672963498036) (lf 548899) (lf 548899)) (node (lf 1318945) (lf 1035940076964331578) (lf 1318945) (lf 1318945)) (node (lf 117111747289221) (lf 7231916392896497319958) (lf 117111747289221) (lf 117111747289221)) (lf 7449927759)) (node (node (lf 9887652990688889487364) (lf 1053958871238656024) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 2751782921) (lf 1130488178260787212) (lf 2751782921) (lf 2751782921)) (node (lf 5302214727) (lf 7674728328156437577760) (lf 5302214727) (lf 5302214727)) (lf 17249018073)) (node (node (lf 1812111379) (lf 1116991671687872552) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 1130500274499485732) (lf 12819226791) (lf 12819226791)) (node (lf 122609976533143) (lf 8781541999571487998020) (lf 122609976533143) (lf 122609976533143)) (lf 3195173)) (node (node (lf 2214797333) (lf 9150611975841031946284) (lf 2214797333) (lf 2214797333)) (node (lf 991273) (lf 7969669054559328321544) (lf 991273) (lf 991273)) (lf 15772475619) (lf 3424615))) (node (node (node (lf 1597603) (lf 136354475335800) (lf 1597603) (lf 1597603)) (node (lf 2886000675) (lf 1117024662674407536) (lf 2886000675) (lf 2886000675)) (node (lf 127008023044291) (lf 8781541974282720559126) (lf 127008023044291) (lf 127008023044291)) (lf 16175194321)) (node (node (lf 253969) (lf 14228357160) (lf 253969) (lf 253969)) (node (lf 129204227498147) (lf 1130496974890811412) (lf 129204227498147) (lf 129204227498147)) (node (lf 8781650092566125297862) (lf 7969903257133114802212) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17249018081)) (node (node (lf 99516071190675) (lf 128656551526440) (lf 99516071190675) (lf 99516071190675)) (node (lf 131953275027600) (lf 1130534359494672422) (lf 131953275027600) (lf 131953275027600)) (node (lf 123709622509721) (lf 7969930299621600002122) (lf 123709622509721) (lf 123709622509721)) (lf 3391789)) (node (node (lf 119307817394313) (lf 1117004869854494772) (lf 119307817394313) (lf 119307817394313)) (node (lf 516155) (lf 8781623031379431981064) (lf 516155) (lf 516155)) (lf 13208400242012121219110) (lf 3375481))) (node (node (node (lf 13221568645) (lf 1035911484024356888) (lf 13221568645) (lf 13221568645)) (node (lf 88253503491431971867082756) (lf 1053965472469172310) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564335753) (lf 7969759136447480545306) (lf 14564335753) (lf 14564335753)) (lf 2007219)) (node (node (lf 1433739) (lf 112162669559866) (lf 1433739) (lf 1433739)) (node (lf 1351104630041640972) (lf 1130514567211335702) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 132505178579089) (lf 8781532978078582079530) (lf 132505178579089) (lf 132505178579089)) (lf 3178761)) (node (node (lf 7822230218758660702340) (lf 1080990361923141672) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557072917) (lf 1130511271360757822) (lf 3557072917) (lf 3557072917)) (lf 778267) (lf 3178821)) (node (node (lf 837756402512576650) (lf 918836590779252790) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4228259873) (lf 7674737324360576057356) (lf 4228259873) (lf 4228259873)) (lf 2040037) (lf 85772108652568))) (node (node (node (lf 79790579942186610048679940) (lf 9150395792063801491480) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811084653856798556166) (lf 1130485978969063432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724082885) (lf 8781559990880253329434) (lf 114912724082885) (lf 114912724082885)) (lf 991351)) (node (node (lf 5435957257) (lf 819749693805658152) (lf 5435957257) (lf 5435957257)) (node (lf 3288719399) (lf 1130525562596212762) (lf 3288719399) (lf 3288719399)) (node (lf 9002984002601856041108) (lf 7969930285327948841008) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3326223)) (node (node (lf 7895918115861830975622) (lf 918836590108164140) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 855784546461073558) (lf 1130517869235929162) (lf 855784546461073558) (lf 855784546461073558)) (lf 123710025179297) (lf 3260753)) (node (node (lf 4228112411) (lf 1035944474742407222) (lf 4228112411) (lf 4228112411)) (node (lf 178125514752004) (lf 5903651740395191353366) (lf 178125514752004) (lf 178125514752004)) (lf 15906726093) (lf 14228217896)))) (node (node (node (node (lf 1204357) (lf 1035927978913873974) (lf 1204357) (lf 1204357)) (node (lf 88521223381137) (lf 1053965470590124090) (lf 88521223381137) (lf 88521223381137)) (node (lf 1630279) (lf 8191147084731138834454) (lf 1630279) (lf 1630279)) (lf 1080995317913796814)) (node (node (lf 95118293082253) (lf 9150548914451132366872) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288670217) (lf 1130496974353940492) (lf 3288670217) (lf 3288670217)) (node (lf 7449731143) (lf 8781559994178788212768) (lf 7449731143) (lf 7449731143)) (lf 2105595)) (node (node (lf 12013707411) (lf 123157516566568) (lf 12013707411) (lf 12013707411)) (node (lf 3288719401) (lf 1130517866685792292) (lf 3288719401) (lf 3288719401)) (node (lf 9076770979996205891734) (lf 8781587035567761784900) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227943)) (node (node (lf 2214797321) (lf 9150638997438796218412) (lf 2214797321) (lf 2214797321)) (node (lf 1531963) (lf 7969732104954111623176) (lf 1531963) (lf 1531963)) (lf 15772442787) (lf 3457387))) (node (node (node (lf 1409359877) (lf 1117021359777448042) (lf 1409359877) (lf 1409359877)) (node (lf 15235063971) (lf 125359359688804) (lf 15235063971) (lf 15235063971)) (node (lf 1630405) (lf 8781623039076013375510) (lf 1630405) (lf 1630405)) (lf 16175177905)) (node (node (lf 647179) (lf 136349911810088) (lf 647179) (lf 647179)) (node (lf 6862972516324592599178) (lf 1130514567077117972) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1513271052884099088) (lf 7969786164642314584102) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 3187075)) (node (node (lf 117110136283283) (lf 128657088397352) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959873587) (lf 1130512369530224682) (lf 3959873587) (lf 3959873587)) (node (lf 15101272277) (lf 8781650089261079969866) (lf 15101272277) (lf 15101272277)) (lf 3211569)) (node (node (lf 972865490711134344) (lf 1080980470881976372) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4228341815) (lf 7674521151578461880332) (lf 4228341815) (lf 4228341815)) (lf 16577781927) (lf 3473785))) (node (node (node (lf 11074183301) (lf 6641602569237720039448) (lf 11074183301) (lf 11074183301)) (node (lf 99517413499013) (lf 1117018066946818148) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 7674638252865355120666) (lf 1663051) (lf 1663051)) (lf 2023603)) (node (node (lf 1695879) (lf 126457528680550) (lf 1695879) (lf 1695879)) (node (lf 95119232770189) (lf 1130534358420930582) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 7969930282029413957674) (lf 1728595) (lf 1728595)) (lf 3293449)) (node (node (lf 84022336846697872777953286) (lf 1117024657037197352) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134152566751380) (lf 1130522266477199422) (lf 134152566751380) (lf 134152566751380)) (lf 1826911) (lf 3162439)) (node (node (lf 88521223348365) (lf 8486340043499488362550) (lf 88521223348365) (lf 88521223348365)) (node (lf 4765294659) (lf 6493929535256949604372) (lf 4765294659) (lf 4765294659)) (lf 1630363545429098570) (lf 1026904287253135384))) (node (node (node (lf 10268778629) (lf 8412535036313332006936) (lf 10268778629) (lf 10268778629)) (node (lf 127005875298467) (lf 1130494775062216712) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724033677) (lf 8191327230915257237530) (lf 114912724033677) (lf 114912724033677)) (lf 974903)) (node (node (lf 9731940489) (lf 1035922479140667432) (lf 9731940489) (lf 9731940489)) (node (lf 4228243499) (lf 1130496975696117792) (lf 4228243499) (lf 4228243499)) (node (lf 52232775721031) (lf 8781650074967428808752) (lf 52232775721031) (lf 52232775721031)) (lf 3162391)) (node (node (lf 1253401) (lf 1026937274816561196) (lf 1253401) (lf 1253401)) (node (lf 1107989974220062870) (lf 1130522267685158992) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 141302345375905) (lf 3277145)) (node (node (lf 6375858207) (lf 1008923976489680950) (lf 6375858207) (lf 6375858207)) (node (lf 13758931139) (lf 8781343815899115896854) (lf 13758931139) (lf 13758931139)) (lf 16175177901) (lf 125353654517800))))) (node (node (node (node (node (lf 286725) (lf 131950455947304) (lf 286725) (lf 286725)) (node (lf 10671579287) (lf 1080987068085960758) (lf 10671579287) (lf 10671579287)) (node (lf 14295867589) (lf 8191075027137100775446) (lf 14295867589) (lf 14295867589)) (lf 1957999)) (node (node (lf 352267) (lf 8633913979596758794264) (lf 352267) (lf 352267)) (node (lf 1035927981531652230) (lf 1130514566271811592) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1062962225558880396) (lf 7305703374689027883040) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16712130743)) (node (node (lf 11879456905) (lf 112162266054696) (lf 11879456905) (lf 11879456905)) (node (lf 11879702699) (lf 1130514567882424352) (lf 11879702699) (lf 11879702699)) (node (lf 119311441748119) (lf 8781541996272953114686) (lf 119311441748119) (lf 119311441748119)) (lf 3326231)) (node (node (lf 18143619768329) (lf 1026943871886327852) (lf 18143619768329) (lf 18143619768329)) (node (lf 450585) (lf 1130534363252768862) (lf 450585) (lf 450585)) (lf 1153045214162190496) (lf 3318163))) (node (node (node (lf 1335431) (lf 1053944576446644282) (lf 1335431) (lf 1335431)) (node (lf 1008894837821505688) (lf 131955624083568) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 98531217821735768159698950) (lf 7969849206241004863510) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1974385)) (node (node (lf 112711552966797) (lf 1117015863091724312) (lf 112711552966797) (lf 112711552966797)) (node (lf 58827831894059) (lf 1130517865075179532) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040730831) (lf 7453250307880231714852) (lf 16040730831) (lf 16040730831)) (lf 7986864223)) (node (node (lf 12013756563) (lf 1116992771199516712) (lf 12013756563) (lf 12013756563)) (node (lf 7583703057) (lf 1130507971215212582) (lf 7583703057) (lf 7583703057)) (node (lf 189124053770264) (lf 8781560015069509140550) (lf 189124053770264) (lf 189124053770264)) (lf 3162411)) (node (node (lf 84122774184073) (lf 8486322028001467220020) (lf 84122774184073) (lf 84122774184073)) (node (lf 1126004372998078634) (lf 6494019600652427411464) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1603336999258325028) (lf 3408241))) (node (node (node (lf 4630618117) (lf 810731499300388888) (lf 4630618117) (lf 4630618117)) (node (lf 15235113123) (lf 1053968770869837926) (lf 15235113123) (lf 15235113123)) (node (lf 1630345) (lf 8191075029336124031002) (lf 1630345) (lf 1630345)) (lf 974931)) (node (node (lf 81605370723245044590002182) (lf 123157383184436) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1417261) (lf 1130491477466808342) (lf 1417261) (lf 1417261)) (node (lf 15101206735) (lf 8781623047872106397734) (lf 15101206735) (lf 15101206735)) (lf 3285391)) (node (node (lf 117110136316053) (lf 125359358771240) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550856883) (lf 1130534359763107882) (lf 12550856883) (lf 12550856883)) (lf 136903762026649) (lf 3473723)) (node (node (lf 10404224882845061103626) (lf 1035951071677956148) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105015844192430) (lf 7969732107153134878732) (lf 105015844192430) (lf 105015844192430)) (lf 16711999717) (lf 3383707))) (node (node (node (lf 319495) (lf 6715425574329711493144) (lf 319495) (lf 319495)) (node (lf 1026919682631049378) (lf 1117021365481701482) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 129206509478091) (lf 8781532969282489057306) (lf 129206509478091) (lf 129206509478091)) (lf 1859763)) (node (node (lf 1187857) (lf 128657894113386) (lf 1187857) (lf 1187857)) (node (lf 792728653582860428) (lf 1130500273828397082) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134467) (lf 7969876242132420296752) (lf 14430134467) (lf 14430134467)) (lf 3293453)) (node (node (lf 100615582834835) (lf 8486313016404165951532) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228309015) (lf 1130525565414785092) (lf 4228309015) (lf 4228309015)) (lf 123160269340878) (lf 3342663)) (node (node (lf 87971467526284) (lf 963882482657837110) (lf 87971467526284) (lf 87971467526284)) (node (lf 14161584323) (lf 7969849205141493235732) (lf 14161584323) (lf 14161584323)) (lf 131407411962027) (lf 136349911965816)))) (node (node (node (node (lf 548875) (lf 123157383012404) (lf 548875) (lf 548875)) (node (lf 14966579351) (lf 8855491097756464660534) (lf 14966579351) (lf 14966579351)) (node (lf 14295801989) (lf 7969741119849947774998) (lf 14295801989) (lf 14295801989)) (lf 7449960551)) (node (node (lf 1400971) (lf 1117004867975446552) (lf 1400971) (lf 1400971)) (node (lf 22542605918217) (lf 1130534357481406472) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465223) (lf 8781442900588476366880) (lf 5436465223) (lf 5436465223)) (lf 1117028512710705334)) (node (node (lf 14027202705) (lf 1035926877187244072) (lf 14027202705) (lf 14027202705)) (node (lf 11745452199) (lf 1130534359092019232) (lf 11745452199) (lf 11745452199)) (node (lf 122609976631495) (lf 8781623061066245931070) (lf 122609976631495) (lf 122609976631495)) (lf 3178785)) (node (node (lf 48929945346057) (lf 1117015864433901612) (lf 48929945346057) (lf 48929945346057)) (node (lf 434201) (lf 7969660047360073564168) (lf 434201) (lf 434201)) (lf 15772459235) (lf 3424613))) (node (node (node (lf 1597579) (lf 123159664312331) (lf 1597579) (lf 1597579)) (node (lf 1335331) (lf 131956429389936) (lf 1335331) (lf 1335331)) (node (lf 14430101703) (lf 7674728322658879438870) (lf 14430101703) (lf 14430101703)) (lf 1657386792661942320)) (node (node (lf 7527046286980775231620) (lf 94568469332008) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90068884532267569981440010) (lf 1130488178797658132) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972615) (lf 8191147092427720228900) (lf 14966972615) (lf 14966972615)) (lf 210014640521278)) (node (node (lf 1243006692703223812) (lf 1080966172666970152) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 131953275027628) (lf 1130517866820010022) (lf 131953275027628) (lf 131953275027628)) (node (lf 119311441764505) (lf 8191327255104513048646) (lf 119311441764505) (lf 119311441764505)) (lf 3309867)) (node (node (lf 119307280507017) (lf 123158993993780) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564735) (lf 7969849198544423469064) (lf 1564735) (lf 1564735)) (lf 9003074083391570215076) (lf 3391859))) (node (node (node (lf 9463472261) (lf 116558433419288) (lf 9463472261) (lf 9463472261)) (node (lf 55528357437477) (lf 1117024663211278448) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564237449) (lf 7969741122048971030554) (lf 14564237449) (lf 14564237449)) (lf 2023669)) (node (node (lf 1433745) (lf 1035927980323160118) (lf 1433745) (lf 1433745)) (node (lf 26941055082509) (lf 1130500273559961622) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432081) (lf 7969849217236121141290) (lf 14027432081) (lf 14027432081)) (lf 3449251)) (node (node (lf 117110136283269) (lf 136354475212840) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550824083) (lf 1130517867491098672) (lf 12550824083) (lf 12550824083)) (lf 16711884953) (lf 3408193)) (node (node (lf 711654513434574986) (lf 9150611980239078457396) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 860289795624386718) (lf 7305703363693911605260) (lf 860289795624386718) (lf 860289795624386718)) (lf 2040039) (lf 3506559))) (node (node (node (lf 1368199) (lf 8486313005409049673752) (lf 1368199) (lf 1368199)) (node (lf 1026919682631049348) (lf 9150666053121420951658) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1053955576194228362) (lf 8781541976481743814682) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 2007269)) (node (node (lf 5435957261) (lf 1080990364876013670) (lf 5435957261) (lf 5435957261)) (node (lf 1062946280693858444) (lf 1130514567479771162) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311307415701) (lf 8191246178216592326704) (lf 119311307415701) (lf 119311307415701)) (lf 3244303)) (node (node (lf 118209782145171) (lf 954863188103839788) (lf 118209782145171) (lf 118209782145171)) (node (lf 100617327796375) (lf 1130522267014070342) (lf 100617327796375) (lf 100617327796375)) (lf 1008928926440472734) (lf 3178833)) (node (node (lf 4228128799) (lf 1117004869988712502) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 8781587009179482718228) (lf 15235375299) (lf 15235375299)) (lf 9224435015574619766954) (lf 100064886702120)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837769590141796359) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1297054836638023696) (lf 1053954475473846330) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 125907840311429) (lf 7305703369191469744150) (lf 125907840311429) (lf 125907840311429)) (lf 132507192090831)) (node (node (lf 1206973497100812292) (lf 1080980469002928152) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3288670245) (lf 1130491476795719692) (lf 3288670245) (lf 3288670245)) (node (lf 6375989323) (lf 7674737335355692335136) (lf 6375989323) (lf 6375989323)) (lf 1153058410315284696)) (node (node (lf 1812127763) (lf 837769590141796392) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 1130507971080994852) (lf 16040452263) (lf 16040452263)) (node (lf 9076798002144061571270) (lf 7969903274725300846660) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3309861)) (node (node (lf 1677893641) (lf 8855473077860397006892) (lf 1677893641) (lf 1677893641)) (node (lf 991257) (lf 7969687068957837836296) (lf 991257) (lf 991257)) (lf 15504007363) (lf 3359083))) (node (node (node (lf 7158066364012550996100) (lf 1117018060974129252) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 123159665344598) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 7969930271034297679894) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16175194289)) (node (node (lf 385041) (lf 15033663528) (lf 385041) (lf 385041)) (node (lf 129205167038635) (lf 1130500273425743892) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 8781623046772594769956) (lf 1712209) (lf 1712209)) (lf 17248952545)) (node (node (lf 117108257235091) (lf 136353133035560) (lf 117108257235091) (lf 117108257235091)) (node (lf 131953275011216) (lf 1130500274902138922) (lf 131953275011216) (lf 131953275011216)) (node (lf 16711885015) (lf 8781587038866296668234) (lf 16711885015) (lf 16711885015)) (lf 3440941)) (node (node (lf 7969714099905612644488) (lf 963886880570130484) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4228309039) (lf 5903633720499123699724) (lf 4228309039) (lf 4228309039)) (lf 15504007335) (lf 3408249))) (node (node (node (lf 10000375941) (lf 1053925882802274328) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499043) (lf 1080987070233444438) (lf 99517413499043) (lf 99517413499043)) (node (lf 1712265) (lf 8191120065332397817882) (lf 1712265) (lf 1712265)) (lf 2056439)) (node (node (lf 1695883) (lf 1080966175620202554) (lf 1695883) (lf 1695883)) (node (lf 1351106279510409228) (lf 1130517865746268182) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16175079633) (lf 7674737340853250474026) (lf 16175079633) (lf 16175079633)) (lf 3211529)) (node (node (lf 7822230220957683957892) (lf 1117019159478976552) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1387137825643986964) (lf 1130512370872401982) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 614427) (lf 3195205)) (node (node (lf 88521223397525) (lf 7896044233139708969014) (lf 88521223397525) (lf 88521223397525)) (node (lf 401441) (lf 8781541968785162420236) (lf 401441) (lf 401441)) (lf 2040049) (lf 83571943735320))) (node (node (node (lf 9739988966106397196292) (lf 6863008534118911098904) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 88859811120682653817520134) (lf 1130488177992351752) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724082829) (lf 7969930273233320935450) (lf 114912724082829) (lf 114912724082829)) (lf 8121147495)) (node (node (lf 3288604689) (lf 837764092583575592) (lf 3288604689) (lf 3288604689)) (node (lf 4228259887) (lf 1130534358689366042) (lf 4228259887) (lf 4228259887)) (node (lf 1098995421161226388) (lf 8781587024572645507120) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3178773)) (node (node (lf 7896026202252887867526) (lf 123158993928236) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1107989974220161190) (lf 1130522267282505802) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 123710025113761) (lf 3293521)) (node (node (lf 6375596059) (lf 1053958873251921974) (lf 6375596059) (lf 6375596059)) (node (lf 1459221259480481796) (lf 6493947550754970746902) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 15906726061) (lf 117656804573224)))) (node (node (node (node (lf 1335429) (lf 1080963975187660854) (lf 1335429) (lf 1335429)) (node (lf 123705863938201) (lf 8634112156672061128762) (lf 123705863938201) (lf 123705863938201)) (node (lf 12027664488512300269574) (lf 8781442895090918227990) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1080995317913796782)) (node (node (lf 112711552868493) (lf 1026943870544150552) (lf 112711552868493) (lf 112711552868493)) (node (lf 10920688686960707141640) (lf 1130500272888872972) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 7449862223) (lf 7969930276531855818784) (lf 7449862223) (lf 7449862223)) (lf 2056429)) (node (node (lf 14161191059) (lf 1026920777309929512) (lf 14161191059) (lf 14161191059)) (node (lf 3288703017) (lf 1130525563267301412) (lf 3288703017) (lf 3288703017)) (node (lf 9076798002144061472918) (lf 8191327254005001420868) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260711)) (node (node (lf 48930482233353) (lf 9150666019036560490540) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638576050203) (lf 6272640657369000624136) (lf 34638576050203) (lf 34638576050203)) (lf 8634112179769926238370) (lf 3506539))) (node (node (node (lf 2483101701) (lf 1117024658043895920) (lf 2483101701) (lf 2483101701)) (node (lf 11476983971) (lf 126458871316582) (lf 11476983971) (lf 11476983971)) (node (lf 13356277897) (lf 8781650060673777647638) (lf 13356277897) (lf 13356277897)) (lf 17248952529)) (node (node (lf 253959) (lf 963864888726962220) (lf 253959) (lf 253959)) (node (lf 8633859947400709554314) (lf 1130517865612050452) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1513271052884099088) (lf 8781442903887011250214) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 3195139)) (node (node (lf 99516339658901) (lf 131955623329832) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282405043) (lf 1130514568553513002) (lf 12282405043) (lf 12282405043)) (node (lf 136904298930389) (lf 8191327260602071187536) (lf 136904298930389) (lf 136904298930389)) (lf 3309873)) (node (node (lf 972865490711117960) (lf 1117009267901005876) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4228341807) (lf 6051225687487578062860) (lf 4228341807) (lf 4228341807)) (lf 15503777959) (lf 3187075))) (node (node (node (lf 13221666949) (lf 954857689203441688) (lf 13221666949) (lf 13221666949)) (node (lf 125906229502117) (lf 1053968771675144294) (lf 125906229502117) (lf 125906229502117)) (node (lf 7181295691) (lf 7969786158045244817434) (lf 7181295691) (lf 7181295691)) (lf 2056419)) (node (node (lf 1433759) (lf 136353133330552) (lf 1433759) (lf 1433759)) (node (lf 130303739125925) (lf 1130491477735243802) (lf 130303739125925) (lf 130303739125925)) (node (lf 712787) (lf 8781623050071129653290) (lf 712787) (lf 712787)) (lf 3178765)) (node (node (lf 84023517438318590189256710) (lf 6715425585324827770924) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1098977826827436180) (lf 1130525565012131902) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 778327) (lf 3211591)) (node (node (lf 720662262378037388) (lf 8633913996089433210934) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5033730115) (lf 7010438369321756573716) (lf 5033730115) (lf 5033730115)) (lf 1630363545429098538) (lf 1116976279532273688))) (node (node (node (lf 10268844169) (lf 8486322012608304431128) (lf 10268844169) (lf 10268844169)) (node (lf 127005875364007) (lf 1130496974085505032) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306155323533) (lf 8781623041275036631066) (lf 130306155323533) (lf 130306155323533)) (lf 7986798679)) (node (node (lf 10805715085) (lf 1053936877918584872) (lf 10805715085) (lf 10805715085)) (node (lf 7449468971) (lf 1130500274231050272) (lf 7449468971) (lf 7449468971)) (node (lf 52232775720983) (lf 7969876249829001691198) (lf 52232775720983) (lf 52232775720983)) (lf 3211543)) (node (node (lf 18143619768341) (lf 1053958872580833324) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653868811560468630) (lf 1130525566220091472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1153045214564909264) (lf 3359067)) (node (node (lf 10805829787) (lf 8634040096878999814198) (lf 10805829787) (lf 10805829787)) (node (lf 14295802051) (lf 6493974572352735019030) (lf 14295802051) (lf 14295802051)) (lf 15906676941) (lf 126452897726504))))) (node (node (node (node (node (lf 548869) (lf 136348502523944) (lf 548869) (lf 548869)) (node (lf 12819095707) (lf 1117015865104990262) (lf 12819095707) (lf 12819095707)) (node (lf 15369609413) (lf 8781370837496880168982) (lf 15369609413) (lf 15369609413)) (lf 62129856929895)) (node (node (lf 614411) (lf 116561923997720) (lf 614411) (lf 614411)) (node (lf 8486322024707295297670) (lf 1130517864806744072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062963875027648652) (lf 7674638256163890004000) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 16577781975)) (node (node (lf 14026940553) (lf 116560312565800) (lf 14026940553) (lf 14026940553)) (node (lf 11879702695) (lf 1130517866417356832) (lf 11879702695) (lf 11879702695)) (node (lf 122610110881991) (lf 7969903271426765963326) (lf 122610110881991) (lf 122610110881991)) (lf 3162395)) (node (node (lf 2214797335) (lf 1035951071141085228) (lf 2214797335) (lf 2214797335)) (node (lf 991287) (lf 7969624018563054534664) (lf 991287) (lf 991287)) (lf 6913040483) (lf 3514795))) (node (node (node (lf 1597575) (lf 1053944576715079738) (lf 1597575) (lf 1597575)) (node (lf 1008894837821505680) (lf 136353670594680) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13893165251) (lf 8191210135125922136086) (lf 13893165251) (lf 13893165251)) (lf 62129856716849)) (node (node (lf 6346382602072256233604) (lf 9150611964845915668504) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90067113590792198824411146) (lf 1130525561656688652) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198023) (lf 7969759141945038684196) (lf 13893198023) (lf 13893198023)) (lf 7449862207)) (node (node (lf 14161240211) (lf 123157785034792) (lf 14161240211) (lf 14161240211)) (node (lf 91882494582086001678942224) (lf 1130511269750145062) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709622509781) (lf 7969930297422576746566) (lf 123709622509781) (lf 123709622509781)) (lf 3195179)) (node (node (lf 119307280507029) (lf 8633895980591412068404) (lf 119307280507029) (lf 119307280507029)) (node (lf 1126004372998078618) (lf 7453277314084833198088) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 195719848296484) (lf 3441009))) (node (node (node (lf 2483200005) (lf 819738698689347608) (lf 2483200005) (lf 2483200005)) (node (lf 8338730055520019054755) (lf 1080990368634110054) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1712325) (lf 8781370839695903424538) (lf 1712325) (lf 1712325)) (lf 974899)) (node (node (lf 1187979) (lf 1116991674104348724) (lf 1187979) (lf 1187979)) (node (lf 26941055131685) (lf 1130493676490096662) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353743) (lf 7010555475006696325162) (lf 132506252353743) (lf 132506252353743)) (lf 3293443)) (node (node (lf 99516339626117) (lf 126458870415400) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282388643) (lf 1130507971886301232) (lf 12282388643) (lf 12282388643)) (lf 16711950553) (lf 3522875)) (node (node (lf 102815008792731) (lf 1053965470187470900) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015844192414) (lf 7305676342096147333132) (lf 105015844192414) (lf 105015844192414)) (lf 1892581) (lf 3408255))) (node (node (node (lf 581639) (lf 954862087250018328) (lf 581639) (lf 581639)) (node (lf 1026915284114751620) (lf 1117024664016584816) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129206375243971) (lf 7453376403172240179226) (lf 129206375243971) (lf 129206375243971)) (lf 1728691)) (node (node (lf 1140957193) (lf 136354475507832) (lf 1140957193) (lf 1140957193)) (node (lf 1062946280693907620) (lf 1130507970409906202) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430134419) (lf 8781532981377116962864) (lf 14430134419) (lf 14430134419)) (lf 3326221)) (node (node (lf 100615985504407) (lf 8633886968994110799916) (lf 100615985504407) (lf 100615985504407)) (node (lf 3691307031) (lf 1130534361507938372) (lf 3691307031) (lf 3691307031)) (lf 1008928926440472734) (lf 3195211)) (node (node (lf 1302559) (lf 123158994010166) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 8781505944386189901844) (lf 15235326147) (lf 15235326147)) (lf 9224444023324234498250) (lf 98965106622504)))) (node (node (node (node (lf 286739) (lf 1026919680415924276) (lf 286739) (lf 286739)) (node (lf 14966841503) (lf 9150639002936354357302) (lf 14966841503) (lf 14966841503)) (node (lf 15369543813) (lf 6494019608349008805910) (lf 15369543813) (lf 15369543813)) (lf 61030076833871)) (node (node (lf 1663115) (lf 123159530635288) (lf 1663115) (lf 1663115)) (node (lf 3288670247) (lf 1130484879725854732) (lf 3288670247) (lf 3288670247)) (node (lf 6376005711) (lf 7969849211738563002400) (lf 6376005711) (lf 6376005711)) (lf 2039929)) (node (node (lf 1204243) (lf 1053941275965161512) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 1130494776941264932) (lf 12819226795) (lf 12819226795)) (node (lf 122609976631447) (lf 8781650082664010203198) (lf 122609976631447) (lf 122609976631447)) (lf 3244321)) (node (node (lf 5972893719) (lf 8634103141776224976940) (lf 5972893719) (lf 5972893719)) (node (lf 991285) (lf 5903633718300100444168) (lf 991285) (lf 991285)) (lf 15369789635) (lf 3539301))) (node (node (node (lf 1335443) (lf 1035945568885194763) (lf 1335443) (lf 1335443)) (node (lf 2617548835) (lf 136354475901048) (lf 2617548835) (lf 2617548835)) (node (lf 15503843527) (lf 8781532967083465801750) (lf 15503843527) (lf 15503843527)) (lf 202317723467824)) (node (node (lf 139275) (lf 98966515908648) (lf 139275) (lf 139275)) (node (lf 96218878664867) (lf 1130491477332590612) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040714439) (lf 7969849213937586257956) (lf 16040714439) (lf 16040714439)) (lf 210014103650366)) (node (node (lf 1243022085866012676) (lf 14228750376) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1080961229026328720) (lf 1130522264866586662) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15101272279) (lf 8781623065464292442182) (lf 15101272279) (lf 15101272279)) (lf 3326251)) (node (node (lf 88520954912905) (lf 1053954475071193140) (lf 88520954912905) (lf 88520954912905)) (node (lf 4228341815) (lf 7969876220142187741192) (lf 4228341815) (lf 4228341815)) (lf 1892455) (lf 3424627))) (node (node (node (lf 10000343173) (lf 123155503185944) (lf 10000343173) (lf 10000343173)) (node (lf 55528894308389) (lf 1026943874704900182) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613961) (lf 7305676349792728727578) (lf 1613961) (lf 1613961)) (lf 2056437)) (node (node (lf 1695889) (lf 1080963976596946998) (lf 1695889) (lf 1695889)) (node (lf 1351106279510458404) (lf 1130507970141470742) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 132506252353741) (lf 8781505956480817807402) (lf 132506252353741) (lf 132506252353741)) (lf 3482023)) (node (node (lf 6641530511650192507012) (lf 1117018059967332392) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482805) (lf 1130525564072607792) (lf 1482805) (lf 1482805)) (lf 9150593986187843240088) (lf 3440961)) (node (node (lf 837756402579759242) (lf 8855473082258443518004) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 516145) (lf 7969786150348663422988) (lf 516145) (lf 516145)) (lf 16712081637) (lf 3539327))) (node (node (node (lf 1630343) (lf 8633886957998994522136) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 1130480481410842632) (lf 1368103) (lf 1368103)) (node (lf 1053954476615417994) (lf 7674755346455666966554) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 2007253)) (node (node (lf 2214731785) (lf 1080992563899269226) (lf 2214731785) (lf 2214731785)) (node (lf 1433647) (lf 1130517866014703642) (lf 1433647) (lf 1433647)) (node (lf 1098997070630109380) (lf 8781541988576371720240) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3260687)) (node (node (lf 118209782210711) (lf 1008906383632285740) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642742935) (lf 1130525565549002822) (lf 105015642742935) (lf 105015642742935)) (lf 122609909481630) (lf 3211601)) (node (node (lf 6375612447) (lf 123159530881078) (lf 6375612447) (lf 6375612447)) (node (lf 8338874188302428700867) (lf 8781623037976501747732) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16175177963) (lf 13691346984)))) (node (node (node (node (lf 1106053) (lf 963870384875814966) (lf 1106053) (lf 1106053)) (node (lf 123705863954589) (lf 1117009268303659066) (lf 123705863954589) (lf 123705863954589)) (node (lf 125908377182341) (lf 7674638250666331865110) (lf 125908377182341) (lf 125908377182341)) (lf 132507192090799)) (node (node (lf 9887652990688889487364) (lf 1117009266021957656) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26940786647049) (lf 1130493675819008012) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731147) (lf 7969885240535582031904) (lf 7449731147) (lf 7449731147)) (lf 2056427)) (node (node (lf 10134659219) (lf 112162400288808) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 1130512369127571492) (lf 16040583343) (lf 16040583343)) (node (lf 8191327264458147414166) (lf 7969930296323065118788) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162407)) (node (node (lf 48929945329673) (lf 9150620983040286703660) (lf 48929945329673) (lf 48929945329673)) (node (lf 8120508441) (lf 7010483398720960593928) (lf 8120508441) (lf 8120508441)) (lf 15504007331) (lf 3391851))) (node (node (node (lf 1089541) (lf 1117018061242564708) (lf 1089541) (lf 1089541)) (node (lf 11476967587) (lf 1080981572541087830) (lf 11476967587) (lf 11476967587)) (node (lf 14027382981) (lf 8191291199919214952470) (lf 14027382981) (lf 14027382981)) (lf 132507191877809)) (node (node (lf 253963) (lf 125354795368488) (lf 253963) (lf 253963)) (node (lf 102816082649251) (lf 1130507970007253012) (lf 102816082649251) (lf 102816082649251)) (node (lf 184723389923344) (lf 6494019617145101828134) (lf 184723389923344) (lf 184723389923344)) (lf 141303889133792)) (node (node (lf 99516339626131) (lf 15034122280) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421747) (lf 1130507971483648042) (lf 3691421747) (lf 3691421747)) (node (lf 14564384921) (lf 8191327257303536304202) (lf 14564384921) (lf 14564384921)) (lf 3522861)) (node (node (lf 972865490711134356) (lf 123159530864692) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 516151) (lf 6493929530858903093260) (lf 516151) (lf 516151)) (lf 16040911047) (lf 3424633))) (node (node (node (lf 11074117765) (lf 1080947480969150488) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565667) (lf 1117015867252473942) (lf 125905692565667) (lf 125905692565667)) (node (lf 1777801) (lf 8781415875692177211418) (lf 1777801) (lf 1777801)) (lf 2023651)) (node (node (lf 1302663) (lf 14228750492) (lf 1302663) (lf 1302663)) (node (lf 97318390292645) (lf 1130522263792844822) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206673) (lf 7969885246033140170794) (lf 15101206673) (lf 15101206673)) (lf 3227913)) (node (node (lf 1237015) (lf 1080992560946429992) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 1130514569895690302) (lf 99517816152213) (lf 99517816152213)) (lf 6375956507) (lf 3227973)) (node (node (lf 88521223397517) (lf 1008908583326662710) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926021586976) (lf 8191264172823892541452) (lf 175926021586976) (lf 175926021586976)) (lf 136355549855972) (lf 83572212170776))) (node (node (node (lf 9740061023700435124228) (lf 954863186761662488) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 88859811120685952419553286) (lf 1130491476527284232) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 112713566560397) (lf 8191291202118238208026) (lf 112713566560397) (lf 112713566560397)) (lf 974951)) (node (node (lf 5436088337) (lf 116559775629352) (lf 5436088337) (lf 5436088337)) (node (lf 7449485359) (lf 1130493677161185312) (lf 7449485359) (lf 7449485359)) (node (lf 1098997070629994644) (lf 8191327243009885143088) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3195157)) (node (node (lf 7896026205551489900678) (lf 1117004869317623852) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1107989974220161174) (lf 1130525565817438282) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 141302345490593) (lf 3342673)) (node (node (lf 4228112407) (lf 1080980471016194102) (lf 4228112407) (lf 4228112407)) (node (lf 1459221259480481796) (lf 7010456384819777716246) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16175177957) (lf 15033491496)))) (node (node (node (node (lf 1597573) (lf 1116992772206690358) (lf 1597573) (lf 1597573)) (node (lf 123705863938193) (lf 8855473085556978401338) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736546106338197510) (lf 7231979443291280621590) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1080995317913600174)) (node (node (lf 95118293049477) (lf 1035951069798907928) (lf 95118293049477) (lf 95118293049477)) (node (lf 1400875) (lf 1130507969470382092) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 8781587015776552484896) (lf 14027448523) (lf 14027448523)) (lf 2105589)) (node (node (lf 10403111059) (lf 1035927976698888232) (lf 10403111059) (lf 10403111059)) (node (lf 62125695672361) (lf 1130534359360454692) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798001593970114710) (lf 8781623064364780814404) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3309863)) (node (node (lf 5972959257) (lf 954863188640710708) (lf 5972959257) (lf 5972959257)) (node (lf 1414164371814629418) (lf 7453232278088559411208) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1876069) (lf 3539307))) (node (node (node (lf 4630585349) (lf 85772107841560) (lf 4630585349) (lf 4630585349)) (node (lf 12013854883) (lf 128657894572138) (lf 12013854883) (lf 12013854883)) (node (lf 1712327) (lf 6493974574551758274586) (lf 1712327) (lf 1712327)) (lf 16174948529)) (node (node (lf 385055) (lf 1026915283510263852) (lf 385055) (lf 385055)) (node (lf 8633913991695816810634) (lf 1130525562193559572) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027448525) (lf 7969849215037097885734) (lf 14027448525) (lf 14027448525)) (lf 3219847)) (node (node (lf 117108525703317) (lf 136353669906472) (lf 117108525703317) (lf 117108525703317)) (node (lf 12550840499) (lf 1130517867088445482) (lf 12550840499) (lf 12550840499)) (node (lf 123709622493337) (lf 8781623070961850581072) (lf 123709622493337) (lf 123709622493337)) (lf 3424565)) (node (node (lf 1269787) (lf 1008923976355463220) (lf 1269787) (lf 1269787)) (node (lf 4228341791) (lf 7305604284502109274124) (lf 4228341791) (lf 4228341791)) (lf 131407143297191) (lf 3219847))) (node (node (node (lf 13221798021) (lf 1008900884731887640) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565637) (lf 1080990369439416422) (lf 125905692565637) (lf 125905692565637)) (node (lf 7181262915) (lf 7969849208440028119066) (lf 7181262915) (lf 7181262915)) (lf 2056403)) (node (node (lf 1695903) (lf 15034122396) (lf 1695903) (lf 1695903)) (node (lf 97318390243469) (lf 1130493676758532122) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430150867) (lf 7674701315354766327856) (lf 14430150867) (lf 14430150867)) (lf 3195149)) (node (node (lf 84023517546404981246148614) (lf 6862999537914772619308) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134152566636692) (lf 1130534361105285182) (lf 134152566636692) (lf 134152566636692)) (lf 778271) (lf 3227975)) (node (node (lf 87971467575444) (lf 8855274924974350483510) (lf 87971467575444) (lf 87971467575444)) (node (lf 5033746499) (lf 7969669061156398088212) (lf 5033746499) (lf 5033746499)) (lf 1630363545428901930) (lf 1116976279800709144))) (node (node (node (lf 684626317392527492) (lf 8633895965198249279512) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 819750800901554310) (lf 1130500272620437512) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1062963875027697860) (lf 8781650062872800903194) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 7986667575)) (node (node (lf 11879456909) (lf 1080958476085461032) (lf 11879456909) (lf 11879456909)) (node (lf 4228243495) (lf 1130507970812559392) (lf 4228243495) (lf 4228243495)) (node (lf 48934106488855) (lf 8781532989073698357310) (lf 48934106488855) (lf 48934106488855)) (lf 3227927)) (node (node (lf 13745439023113) (lf 1080980470345105452) (lf 13745439023113) (lf 13745439023113)) (node (lf 450613) (lf 1130534362313244752) (lf 450613) (lf 450613)) (lf 1013431976446263456) (lf 3391835)) (node (node (lf 10805829783) (lf 1026943872557416502) (lf 10805829783) (lf 10805829783)) (node (lf 15369543875) (lf 7010483406417541988374) (lf 15369543875) (lf 15369543875)) (lf 15906676909) (lf 126450682626059))))) (node (node (node (node (node (lf 155659) (lf 136348770959400) (lf 155659) (lf 155659)) (node (lf 14966579355) (lf 9150611981338590085174) (lf 14966579355) (lf 14966579355)) (node (lf 13758931077) (lf 8191093041535610290198) (lf 13758931077) (lf 13758931077)) (lf 7584211051)) (node (node (lf 1155211) (lf 123158993764376) (lf 1155211) (lf 1155211)) (node (lf 26940786663461) (lf 1130522262853320712) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695823) (lf 7969786161343779700768) (lf 1695823) (lf 1695823)) (lf 16577781943)) (node (node (lf 11879587985) (lf 123157382332456) (lf 11879587985) (lf 11879587985)) (node (lf 12819243183) (lf 1130522264463933472) (lf 12819243183) (lf 12819243183)) (node (lf 122610110881943) (lf 7969930293024530235454) (lf 122610110881943) (lf 122610110881943)) (lf 3195163)) (node (node (lf 48930482233367) (lf 1053965469650599980) (lf 48930482233367) (lf 48930482233367)) (node (lf 8120623129) (lf 5534689829625983565832) (lf 8120623129) (lf 8120623129)) (lf 7181475939) (lf 3375461))) (node (node (node (lf 1204363) (lf 1116994971498381370) (lf 1204363) (lf 1204363)) (node (lf 1008894837821472912) (lf 123159665279062) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14430036163) (lf 8781505945485701529622) (lf 14430036163) (lf 14430036163)) (lf 202317723713616)) (node (node (lf 7526974222789667537028) (lf 9150638986443679940632) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90068884478223274941366282) (lf 1130534357749841932) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 7453277329477995986980) (lf 14966972619) (lf 14966972619)) (lf 210014640652382)) (node (node (lf 1220629) (lf 1035930175722176552) (lf 1220629) (lf 1220629)) (node (lf 132503030833297) (lf 1130512369261789222) (lf 132503030833297) (lf 132503030833297)) (node (lf 14564384981) (lf 8191291226307494019142) (lf 14564384981) (lf 14564384981)) (lf 3244331)) (node (node (lf 88520954929289) (lf 8855256909476329340980) (lf 88520954929289) (lf 88520954929289)) (node (lf 1126004372998013082) (lf 7969786148149640167432) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 15906676901) (lf 3457393))) (node (node (node (lf 4630683653) (lf 837753097467265048) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 1080992567657365610) (lf 1351717) (lf 1351717)) (node (lf 14027366537) (lf 6272631660065350516762) (lf 14027366537) (lf 14027366537)) (lf 811059)) (node (node (lf 1187975) (lf 112162401124406) (lf 1187975) (lf 1187975)) (node (lf 26941055131661) (lf 1130494776001740822) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206733) (lf 7305703380186586021930) (lf 15101206733) (lf 15101206733)) (lf 3318163)) (node (node (lf 117108525670533) (lf 128657893703720) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388627) (lf 1130512369932877872) (lf 12282388627) (lf 12282388627)) (lf 15101272217) (lf 3350935)) (node (node (lf 102814874558611) (lf 1080987067951743028) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015844126878) (lf 7453250294686092181516) (lf 105015844126878) (lf 105015844126878)) (lf 16712081639) (lf 3441023))) (node (node (node (lf 1122439) (lf 1008905282778464280) (lf 1122439) (lf 1122439)) (node (lf 1026919682161262724) (lf 9150639029324633423974) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 927853687049044106) (lf 7674737332057157451802) (lf 927853687049044106) (lf 927853687049044106)) (lf 9224480056518695862450)) (node (node (lf 2214731789) (lf 1117018062383415396) (lf 2214731789) (lf 2214731789)) (node (lf 1062946280693907596) (lf 1130511268944838682) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 963886882651390098) (lf 7674737344151785357360) (lf 963886882651390098) (lf 963886882651390098)) (lf 3162383)) (node (node (lf 118208171548823) (lf 8855247897879028072492) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638307581975) (lf 1130514570432561222) (lf 34638307581975) (lf 34638307581975)) (lf 123160269340830) (lf 3244363)) (node (node (lf 2214846491) (lf 1035940076695896118) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 8781541973183208931348) (lf 13624729795) (lf 13624729795)) (lf 9224444023324234498218) (lf 98965375057960)))) (node (node (node (node (lf 548883) (lf 1116991672695062580) (lf 548883) (lf 548883)) (node (lf 8191210140627843104918) (lf 9150666024534118629430) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377247941) (lf 7010555464011580047382) (lf 125908377247941) (lf 125908377247941)) (lf 7449960527)) (node (node (lf 1155085) (lf 1026937273474383896) (lf 1155085) (lf 1155085)) (node (lf 26940786663433) (lf 1130485979237498892) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449747535) (lf 8191210140623480274976) (lf 7449747535) (lf 7449747535)) (lf 206716307161176)) (node (node (lf 1543675923) (lf 1080962874132037672) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 1130496975964553252) (lf 16040452267) (lf 16040452267)) (node (lf 118211661586583) (lf 7674737355146901635140) (lf 118211661586583) (lf 118211661586583)) (lf 3277089)) (node (node (lf 18143619751945) (lf 8855464070661142249516) (lf 18143619751945) (lf 18143619751945)) (node (lf 335897) (lf 7010438362724686807048) (lf 335897) (lf 335897)) (lf 15369789603) (lf 3359079))) (node (node (node (lf 1597587) (lf 1117010364392734806) (lf 1597587) (lf 1597587)) (node (lf 2885984291) (lf 1117021364139524202) (lf 2885984291) (lf 2885984291)) (node (lf 15503909063) (lf 7674737329858134196246) (lf 15503909063) (lf 15503909063)) (lf 16175194349)) (node (node (lf 139271) (lf 100066027552808) (lf 139271) (lf 139271)) (node (lf 102815948431523) (lf 1130494775867523092) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040845519) (lf 7969876235535350530084) (lf 16040845519) (lf 16040845519)) (lf 17249018097)) (node (node (lf 86321931657363) (lf 15034056744) (lf 86321931657363) (lf 86321931657363)) (node (lf 1080961229026328720) (lf 1130525563401519142) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 136904298930391) (lf 8781650087062056714310) (lf 136904298930391) (lf 136904298930391)) (lf 3375405)) (node (node (lf 119307280490633) (lf 1080976072835465268) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228341807) (lf 7969930263337716285448) (lf 4228341807) (lf 4228341807)) (lf 61029808136231) (lf 3252619))) (node (node (node (lf 11074084997) (lf 1026904284635398168) (lf 11074084997) (lf 11074084997)) (node (lf 55528894341157) (lf 1035951073959657558) (lf 55528894341157) (lf 55528894341157)) (node (lf 1777873) (lf 7674611231267590848538) (lf 1777873) (lf 1777873)) (lf 2007251)) (node (node (lf 1302667) (lf 1116992773615976502) (lf 1302667) (lf 1302667)) (node (lf 1351106279510458380) (lf 1130512368188047382) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 123709085556881) (lf 7305793452179133595690) (lf 123709085556881) (lf 123709085556881)) (lf 3383707)) (node (node (lf 7822122132367603810436) (lf 1053968763756265512) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3557187621) (lf 1130534360165761072) (lf 3557187621) (lf 3557187621)) (lf 778315) (lf 3547567)) (node (node (lf 837755303000948874) (lf 9150639001836842729524) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 516129) (lf 7969849200743446724620) (lf 516129) (lf 516129)) (lf 1974501) (lf 102263909990407))) (node (node (node (lf 1122313) (lf 8855247886883911794712) (lf 1122313) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 1130484879457419272) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1053955576127045770) (lf 7969903251635556663322) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 2007221)) (node (node (lf 3288473609) (lf 810742494416699432) (lf 3288473609) (lf 3288473609)) (node (lf 3288719403) (lf 1130522264061280282) (lf 3288719403) (lf 3288719403)) (node (lf 1098997070630109332) (lf 7969903263730184568880) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3293455)) (node (node (lf 6715326495144419672198) (lf 9150404810258172526636) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505322663) (lf 1130534361642156102) (lf 135802505322663) (lf 135802505322663)) (lf 123710025179345) (lf 3244369)) (node (node (lf 2080595991) (lf 1026937275487649846) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 8781650059574266019860) (lf 1613893) (lf 1613893)) (lf 15906726117) (lf 14228185128)))) (node (node (node (node (lf 1138821) (lf 123157517230134) (lf 1138821) (lf 1138821)) (node (lf 123705863954585) (lf 1008923976758116410) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412670172895966150788) (lf 7969786155846221561878) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 132507192058031)) (node (node (lf 1206988890464952330) (lf 1008923974476415000) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 2751766537) (lf 1130494775330652172) (lf 2751766537) (lf 2751766537)) (node (lf 6375989319) (lf 8781541979780278698016) (lf 6375989319) (lf 6375989319)) (lf 2056379)) (node (node (lf 10403094675) (lf 116560446799912) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 1130514568150859812) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571222) (lf 8191291225207982391364) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211559)) (node (node (lf 5972893717) (lf 8855491092258906521644) (lf 5972893717) (lf 5972893717)) (node (lf 11511308763640348606488) (lf 7969714090555602108424) (lf 11511308763640348606488) (lf 11511308763640348606488)) (lf 15772442819) (lf 3441003))) (node (node (node (lf 872488965) (lf 1117019160485757030) (lf 872488965) (lf 872488965)) (node (lf 12013838499) (lf 1117010369560117334) (lf 12013838499) (lf 12013838499)) (node (lf 14564253893) (lf 8781587010278994346006) (lf 14564253893) (lf 14564253893)) (lf 16175177937)) (node (node (lf 385035) (lf 131951865233448) (lf 385035) (lf 385035)) (node (lf 129205167022243) (lf 1130512368053829652) (lf 129205167022243) (lf 129205167022243)) (node (lf 1513271052884099088) (lf 7453277330577507614758) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 3162371)) (node (node (lf 117108525670547) (lf 125358553464872) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959857203) (lf 1130511270018580522) (lf 3959857203) (lf 3959857203)) (node (lf 136903762043033) (lf 8781623067663315697738) (lf 136903762043033) (lf 136903762043033)) (lf 3178801)) (node (node (lf 972861642219094152) (lf 1053958873117704244) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516127) (lf 7305586270103599759372) (lf 516127) (lf 516127)) (lf 16040911015) (lf 3449251))) (node (node (node (lf 13221601413) (lf 1116976278524985368) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436579) (lf 1053967672163516516) (lf 125906229436579) (lf 125906229436579)) (node (lf 972891882010476680) (lf 7305703371390492999706) (lf 972891882010476680) (lf 972891882010476680)) (lf 2023635)) (node (node (lf 1433735) (lf 15034056860) (lf 1433735) (lf 1433735)) (node (lf 97318390292621) (lf 1130525562327777302) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353681) (lf 8781541985277836836906) (lf 132506252353681) (lf 132506252353681)) (lf 3260681)) (node (node (lf 47832447000599) (lf 1117021358502264872) (lf 47832447000599) (lf 47832447000599)) (node (lf 134152566751396) (lf 1130517868430622782) (lf 134152566751396) (lf 134152566751396)) (lf 1558297153620230170) (lf 3260741)) (node (node (lf 86322065875085) (lf 8412553067204515938358) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 8781623033578455236620) (lf 1597507) (lf 1597507)) (lf 61030076604459) (lf 123155503996952))) (node (node (node (lf 9740061028098951421958) (lf 1008906382290108440) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 88859811120685952352403462) (lf 1130493675550572552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306155323589) (lf 8781587012478017601562) (lf 130306155323589) (lf 130306155323589)) (lf 974935)) (node (node (lf 5436219409) (lf 123156845396008) (lf 5436219409) (lf 5436219409)) (node (lf 3154468903) (lf 1130494776672829472) (lf 3154468903) (lf 3154468903)) (node (lf 1761367) (lf 8781623053369664536624) (lf 1761367) (lf 1761367)) (lf 3227925)) (node (node (lf 7896026205551422750854) (lf 123159530799148) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1107986125593821334) (lf 1130534361910591562) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 123709622460577) (lf 3490135)) (node (node (lf 6375596055) (lf 1117009268035223606) (lf 6375596055) (lf 6375596055)) (node (lf 178127595151364) (lf 7674539171474529533974) (lf 178127595151364) (lf 178127595151364)) (lf 16175177933) (lf 15033524264)))) (node (node (node (node (lf 1138823) (lf 112162669420602) (lf 1138823) (lf 1138823)) (node (lf 123705863905425) (lf 8855491099955487916090) (lf 123705863905425) (lf 123705863905425)) (node (lf 12027736550504384708614) (lf 7305766419586253045782) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1080995317645164718)) (node (node (lf 112710479093893) (lf 1053965468308422680) (lf 112710479093893) (lf 112710479093893)) (node (lf 32438747504683) (lf 1130512367516958732) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027448519) (lf 8781623044573571514400) (lf 14027448519) (lf 14027448519)) (lf 2105581)) (node (node (lf 12013723795) (lf 1053942375476805672) (lf 12013723795) (lf 12013723795)) (node (lf 7583703085) (lf 1130496976098770982) (lf 7583703085) (lf 7583703085)) (node (lf 1777753) (lf 7674755370644922777670) (lf 1777753) (lf 1777753)) (lf 3375401)) (node (node (lf 5972893705) (lf 1008906384169156660) (lf 5972893705) (lf 5972893705)) (node (lf 1414164371814629402) (lf 7969741112153366380552) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 195719848542276) (lf 3285391))) (node (node (node (lf 1409392645) (lf 810733705034629144) (lf 1409392645) (lf 1409392645)) (node (lf 15235080355) (lf 131956429455472) (lf 15235080355) (lf 15235080355)) (node (lf 1777863) (lf 7010483408616565243930) (lf 1777863) (lf 1777863)) (lf 9445818464107209818288)) (node (node (lf 647199) (lf 112162266906676) (lf 647199) (lf 647199)) (node (lf 8633913990596238000266) (lf 1130534358286712852) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 123709085573325) (lf 8191210143922015158310) (lf 123709085573325) (lf 123709085573325)) (lf 3227907)) (node (node (lf 99516071190661) (lf 1053959967663112232) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148170915) (lf 1130522265135022122) (lf 12148170915) (lf 12148170915)) (node (lf 16711885013) (lf 8781650096957661364312) (lf 16711885013) (lf 16711885013)) (lf 3277113)) (node (node (lf 3959676955) (lf 8634040095779488186420) (lf 3959676955) (lf 3959676955)) (node (lf 105015911309487) (lf 8781343810401557757964) (lf 105015911309487) (lf 105015911309487)) (lf 9076870067985174806694) (lf 3416479))) (node (node (node (lf 73735) (lf 8412490000317058220056) (lf 73735) (lf 73735)) (node (lf 125906229436549) (lf 1117019166458445926) (lf 125906229436549) (lf 125906229436549)) (node (lf 12175328513094792527882) (lf 7305793443383040573466) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2056371)) (node (node (lf 1695919) (lf 131955623690352) (lf 1695919) (lf 1695919)) (node (lf 130304007577765) (lf 1130494776270176282) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916739) (lf 7969849220534656024624) (lf 14295916739) (lf 14295916739)) (lf 3244301)) (node (node (lf 84023517546408279848181766) (lf 954862088592195628) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1499191) (lf 1130512371275055172) (lf 1499191) (lf 1499191)) (lf 123710025162959) (lf 3260743)) (node (node (lf 87971467575436) (lf 9150422830154240180278) (lf 87971467575436) (lf 87971467575436)) (node (lf 13356277955) (lf 7010483405318030360596) (lf 13356277955) (lf 13356277955)) (lf 1630361895557480490) (lf 98966516588596))) (node (node (node (lf 106507) (lf 8855256894083166552088) (lf 106507) (lf 106507)) (node (lf 1035923583015338118) (lf 1130507969201946632) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 936861435992506508) (lf 7969741125347505913888) (lf 936861435992506508) (lf 936861435992506508)) (lf 16712130791)) (node (node (lf 14026940557) (lf 1116987273641295912) (lf 14026940557) (lf 14026940557)) (node (lf 7449468967) (lf 1130511269347491872) (lf 7449468967) (lf 7449468967)) (node (lf 52232641372183) (lf 7969885257028256448574) (lf 52232641372183) (lf 52232641372183)) (lf 3277079)) (node (node (lf 1677910037) (lf 1117009267364134956) (lf 1677910037) (lf 1677910037)) (node (lf 8120623157) (lf 1130525566756962392) (lf 8120623157) (lf 8120623157)) (lf 1153045214564909216) (lf 3490139)) (node (node (lf 12819112095) (lf 1035951071812173878) (lf 12819112095) (lf 12819112095)) (node (lf 117111747289283) (lf 7674566193072293806102) (lf 117111747289283) (lf 117111747289283)) (lf 15906480301) (lf 128651921014824))))))
set_option maxRecDepth 524288 in
private def p32019 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bac0618e0d1b7a2ddc5c184891bad374e6fd80bb025a2d0c6f98e01169e0b1c5538087058a2c7402a80a905de07fc041869b1c1a2ddc2aa8b831aae2df423e8dd309ee383c2888b6e9c1f12241ee806508361d6435c86d10ed612dc18e8077089a2a2a6e9c1ff0d2e374c2b64e0d8d2a35fc23a847316de2d945be806509160f647048b83094e15b427b8d609c171eec3ac4e09891601940f98e078186381637386b90ed612d2701c7bd0dd137ee6f98dfb1c0307fc6ffc6971bfb0c1c1e34dfb969e03dc0778b7d08a62a2a6fccdf303fe1a5c1af836507960c445984df3817604b45a18b0b1b8e37cc06480cf041a08241028b8315b22bcc6de8185053e039c07680f5154e2a2c5be804b015211cc6fbc55516ed0a7e08980610106378c061829f1beb070c382cde10e09376e6ed86ee9be72c2c1e98df1060e2d3a6f8c697078d37be32f86531ba137b618883c69bd713240544de98d2e379e04481cc9b73197c329806900d60ddc6dc4de58186378e3738de18d721c2c1094ddf840a26426eec11502dd37360ac826f1b631bfc45dc79f0e35217e0ac80710df21eec36840bb91761a5c1e380bb06220c1c598828d169d1b2e6d883c2825b1a5c34a808b025909ae239846a817709ac45d80bb0d96217c34b869507560f0c1e3835f06da034406f82ed060e0c3459886f7169e2d0c031823104de2bcc04187170e321af436087250dd60a9c2c38dcd170636f42aa80c316ee03dc074846b16fa11cc5534dcd9662018c1e98dcd1616030c6ab80f716f909ae45d80bb0d2e2b641358b83078e037c186856d168613dc6ee8995821a044c4ca4dd79aae2df26b6c08d1ad909ae56c88bb01761a5c2ad8dd70aaa2bcc04481d104d604345a18ddd80c21a5c1e183c706be0bb4188816116621c041188ddb84de3766363871c9baf22ec34b869516ee02342a88af31bab0744017846f1ba7037c1e348bb8d321a5432e8653019e03741068209040a07fc5c18af30ab615545bb8d7f08d6147445d898103be11cc2c04dd1878e373e18883769b9b36f422d86ad1b9717646e4c7c50f2b1efc3ca4dc58e3a030c36386ee92bb0f4c5a746f78d2e3712135c6970d2a04b618682bc817702ec6e38b0b025a2bcc0f78ad900d20794365885f12ba09ac0d0816f06da2cc41448291163a2a2c02c8dae84d7197c32686f706b2098e131801b04d51bde34b865f0c9a1bda4aec1ef15b21a5c32f864d003200b408a82650def2c741ad824d037e2572096cdc71616079405a80b10d96217c34b8089039a07440e981d5003200b40868abf154e00fc04886df0d821bdc05d8265163a093409640bb83ca1a5c05d83c69b8f079434b81e703d22bcc56c86c3811237120c0c23104dd02ee0f280bd017602d434b80d101be0c441868dc716622d0c5c182310ada15a427b83c306be09bc38b871b0d7a1b0c39286ff054a06fc57981d1021a047408b8ad9157e07a40ae8b0b030215c45c04dc78d2e07dc0f98ad915e6371608e81d09b87030c39b8dc18f761b9a6dfc053014936f634a8497092636ee5b78d7f16ed36e634b80d501ae0f2a6dbc06b062236d6119827c8d97174436546cf80d60c44119827e8d971a541d586cf0d9626623d3c7c90c521b3636687a68d9f1b3c28f83ab1a9136ce06583c69a9319c435488f59a921a3a367c8f50d9d36b600e803104c126564c88af28d9f36b42e8897e8d97173c2e2899b132a23fc33a85890d521f043e386cf0d961e843c88629051a16c247acdad072223d26d6c65d0c9a36b26d7c10100f936b620484ec93231a5c4bcc08903a122f6255856c90bf36b44c883ab0ce21aa43e086cf0f6236bc5c0865d0c9a22f442f819f12f22a2c22684ec9b63197c3298376917b36b44c883ab0ce21aa43e086cf0f6236bc32e864d12f213bc09e88bc9b5f19c428f868e9b5b260c6d6853b12f136b634c86530c9a1a4a1e2c69707870f1406d83c29b5703741e34da98cda100c2764da78cda14a4349423f847a08fc3334da582d20dda6d1c6710d55368609d8d9f8cde0cec1ac4d9d8d0636326cdcd710065366602a82649b2b19a426e85291b29365e33c86aa9b2704ec6c94d95829213ba6c9c669067a0d626c8c219027a07726c7c66d09ba14ac09e84ee9b1b19a434947ad8f5a19223bdc7c30ef5362e34b83a5074e0d2415d473d8f6e1cf26c4c30b0575361e2fd840f08f9361635386270f821f0c3d04237846e08d41d44d83874a0ea40458235061a0aea6c0c067020601f228dc3e70a3535fe04684a507ce11ba1d4c697075135f606480cd0ad135ee255820b0a2215926bcc75f1aef1e7c37f4d75867a0d5a6b9c0d301b200ca6b8c2370472199a6b7c08d0d2a2a246b6c4a708dd35ae08081fd034e08826b4c4890971359e0d08d65822a053a114c0c701aa0892111c2290192088a6b1c0db0449358620d84b51abf1d646aec7bb0ed5356e09882530065146e04684a508cd145628d86570a29356634c85828af315e435045679506155454445638ace03742b14d57840215cc6aac4a10ad1354e12f8257006535463d987898f7e1e226a7c65d0c9e17fc3504d4d8cca195c101820506e9352e26184d501c135263d88d478f861f026a2c1250395340626f84e1006532fe6868d010b5e32fa6a1c385072224626a0c38507222482166c31f0599) (ReplayFast.packedGroup 6 0x44c07781891b7f387c06149418f5e1bf205dce21010e02ec119806b04fe36fc2dd85c90cba194c28e89411c5a38bc27f8e249c5f0f4c5804e2d87a62c224a0c695127e181c4a04e2b8c0e2152714c6fd1c471ebc3754e21810e02ec02a806b1b7e388403e845302f2388c713c3d315b5388e7118e2587a62b0a711c0610226056437c86b90ed60f4c5848b05093603dc25a4e2185320f4c53a4e1f8dda38766bb81589b7f263457d8ae316662b2c5a682fb00c2044c0c2849b02b21bf436086eb018603b407a8a7d08a62d2a39dc6c70e7536ae14c8a72949b001420e498f8bae2b424c6c08101062b824b2c0f701de2a12057c3110d2e02bc1e3492595c607bc565429f810e07646df40af924a1a6c188808701760b9403580490cbe197432d864d019207941068209040a07fc6d5808305f63874057827f06ae2934025807d015202940bc81dd025e00cc1fc84290b560fb423985c91c3e2594162829f15f603d45a549658d2a263412689650c0e259a14fc2c515f62b2c5a6849b053d263634a898d0c0e263a70fc29315c538765888ac515ea2c6c0798e17893606146f240af80920c4404380bb1b560bec04181ff040a082410681e501921a6c17280af15f62b8c5658b4d0936385c53e804b015206146f280f5169611cc6f54de580c2379270bc061007603b40c180711b9b030c6e0cdc10da102be0248311010e02ec6d5822f03fe0814104820d03ca037416280af0d2e0f0c1af8dcc815f021c34a80af01e603dc35e8b0504d62c0a6e6c2fb01061a541e98adb15862c24089806109361af40618b030dd635fc3608b010dfa13fc0b04dab83fe0814104820d03ca1a5c5998ae115922d0457c82f50102044c030849b01e6030c37586c10dfa37341e14925810e1a5401889251c1e0374106846f005a377c6d5829315c62d346f5c55516911af617d8083092a175c15387250d7a1ba406180f315b615545844dab95ba2c6c2aa8b16949b0a4c14b8a7c92bb2b442aa8ad6924b1a6c188808701760b940248697078a09e421a895d124a371c6d58a4c9b8f1a5c06483c6949b021c018869508de00b46ef8311017601ac070820d02f5257600d80870d361a6434a894f0c12255431f80ff1bd5249634b82a10c16249a21ac69511f6182c47c417b95c22d042aa8b3a81771a5c34a843480931a6c34b8695017605ec043895d132a0c4402482e5086b08ec16040498d2e0f0c05d817b12ba2c7416b8b43045e26541af836d15b201847008b0b1b8e061470b81590df61af435d8083010e24945be8a4d086a012401d8b65088e2a2a21ac69500260f5c2368b7707b60f745b2843516dd2936117808308f211cc5b28b7700920f6c009492586be26541b68ad900c238045858dc7030a385c0ac86fd0d821bac52680bb02f60b5c5a1808306221a6434b8695096603d41e3820d170616046de80c3128e0a8c4924e1b8b5a108a70bc10d0226377c5794a4d8cbe19344ae899506ae380458e869b0cba196c32982971516114c226844308aa35642d58b6f17020f141b68ad90a3213f44de824d149926564ae8b1d16620a244ae80bb0d361a5c4ca81e51b8e2c2c70082e51bff0c341e34995932a2d3c34b8dff04121b2a4cac95d163a2cc4116817b010e375c05d869b0d2e1a5432f865d0ca60c5c17882e5061a0b04011802d1bbe2bcc0408e171c2203cc07b80ef16162df454581ff1aae11441e580e106ee127c4ca8e198a2605c270bc697061a1a540bd80870582008c6eb84871b7a03841068b829c230bc4031869701861bac36083c30e320d7c1374df786be0f0a6e6c35f030a05624aecdf703fe25724cac06302f2069c56c899506ca07bc6e6495d92ba2c2a707c6971bd937de0bd80bb05ba2d3c6fb8a8b053238440bc817b12ba2c2c7098af3078a0d7c6fb8a8b00be02ec16e8b4f05b22d0c1778e0f0d721be438a818116620db456c89951c2b07bc0ac4e0f9c220f140bd80bb05ba2d3c6fb8a8b01de257458586970cbe194c3688e0f1ba138461e2835f02f602ec16e8b4f1bee2a2c02f895d16160b645a182ef1bae1a5c1e3831116620a3c0c087150d723842709c1d51bd1384614c80ef00be1b4411081d9157e00e40c980709c1f017c0bc81a100e200e455f4df78d2e0f0c0bd805512ba2c2c6fb80671bae197c32983771bf3069c03e4df782f601540338dd70cbe1934188823300fa09fc0d683590b8a099a4aec17b01760b744ae4de380ce01f20bdc17b019e38420bdcaa7017637cc7008b0b01ce0c1c03f869b1bf22d0c1748df71c2203541068209040a2e0c56c8af31bc605e40c1817b1c1d378e08980611b7a371c6f180c305ee2cc413e835f02b237866f086f89c2302ec6ff8df29c1f2afc54580591b0137de05d8df3060e37c40168ddf15e600c434a8df69bf71ef43834df9817637cc18386970d2a0b0401680311bbe2bcc1e38df781ba08342378df7170537ce34d86970d2a0b9c175808b061a374a6ebc6971b6703246d94dd3846a0b0205dc12d168602ec6f98e01169e0b1c55380fb025a2d0c6f98e01169e02ec1638aa7010e0b1458e8055014a076455f81d515e6374c0cb8193170211545454dd3817604b45a18df31c022d3c1638aa7010e0b1458e8055014a076455f80a905de07fc04181111bf6374c56c806103de37e40ac86fd0d82)) (q (ReplayFast.packedGroup 6 0x1d14486493f9db21a5434c87cb0dee05a4555893f034a156c57889470ada12842c14edb9ba20ce434a87ff02f206440cc87cb0dee2aac539804d1bae01f23e5cac11d522aa23bbc7770f0a1f2a6e8c6951ba206144294dd186721a5c1e181550cbe194c6e88ed98d2a1a64102820d1db22bc23e6c6950d321f344ab8da30ab23b662ad8947127e14c42bf47cd8d2a193432986990d2615244a3433986722bf23a2c337073d0ce657286f70d2a1a5c494865f0ca61d1419c8375123d1d1634a8acd0c9a197c32986990e8a1d3c3e6818506ea214c48f8d97070a156c4ab893f0a6e1a4a76bcafd07a62d1276ac2c116693b4e1ba8ecf8d2a1a5c1d88ece8e2f018c570898d04621c5c0c04ed180c61a5434b818104de39145704ecf876a276a766ca8d15c93b2e1da81809d932d5424a8b5c9d8b022434a86971d893b1e10283ca9d8b0afc15e802d01b62642761c11703a13b0601e8074951b0f34571493183f6384a37bc2030ded1bd604486970de91e060448697006e00e454e8ab50deb045c0eb81ce8d470c541e3433986720ee41cf429f81f60a7a321c18302fa2ab47098a8c8abb15747608049086a0eac32186450cee19e433886a3073e1d143a787810aae021424a8931063e1bd2498c2f5086a04b41508ebf14f62d041028ddf0dee03bc6ab810d15923a3474146f58d2a3b0c4aa455d886a0c7c21a812d07561a542ae86f5066e0e7c3a2874f0f9a1aac7628955128e13344984ec58542153c59d455d9d821572761c5d312ad1576024812d0c9a197c1ac8ea9131a2bac24a855c9d831a5418a84a31d7718c430e455d886a04b418b864d0cbe1a5402480af06ae0d6402c8ea91d7e2b7c5708a7312aa200416380ef1522384407f81e50aba02a425084cd0ad11f063e187c11b451bd621a812d062e1a54487890d0c620a840578b1f14f62b8407782051bbe3aa437b810d15622b240be8039025239d435ec6f50f7a1b4a21ac6951d76012435e88fb086a181c2e488fc9d7f2b842eb8aea8d7b0c5c75d80af0092196c32986990d360a3414c8a7908a618fc59584430c4a16fc35e4df9820237e275dc697062a3aec1e345678ace29ca75ec28d165d15760df855d15e13aee18a869501ba082431085b70d953ae60898e829d6f197c329869706ee08241e34eb589460382759c2ef05e22c7a758c00300e93abe1ee80129d4f01347534e85892e124c7424ead852a2c32755c0f91cb93aa608b8dde9d4f019c34a807d019a3a9631085c90c393a8e58181e915a139e673c8ac103ce2b0a746c1e515f2079c0f48ae10dee2b2270ece1d0c23018c376871b0186184413b4e038186380c3924e779d1a39dc54c4ea181f201f274fc695167635fc59c4e118462384274ec08b061a1a5c34a82c10456384274dc4731d3300dc0494e97846216bc13b4e9580c6060413a85af16713a4e5648ab114f63a460be81589d1f03bc0748a6c9d1b0b2c1638b0e9d171ebc36a4e7580c60a3c73a4e898bae2ca2743c695092a1264742cb291afe2c9a741c061018638a40b04e8189ee13fc2b68b2e9cff03dc06145778aee089a73ec3e1090928261b28a0888e71a540468d7f08d62a7c2398b689cf703cc0778a749cf307a40f78ada9cef0b1454a4e75807201c2739c6970cbe194c0ff8377079539c659485af16cd1ce639c80949cdf1ef436e4dc39b860c92736c35f030139ae34a8adf15d616bc6bf8ae88e471b9c39180c3037e0aaa734cd470f0d399e5b48e1f16f5399654f8e1f1549398e02a80a48e2f0a9c38b87bd0e49388e71187189c3f12ac70f4e6183ce030c0498e5f8dce1eec36d4e5d810e012c0524e5b8d2e1a543038a1a9cb3012c02681e08d7300dc526807504e21b4400886b90eb21072135c49d04d5395e24a849916cd1b1e72b8e430e3a29343638a830ec2390272bc6970d2a2b7c59485d707ba286c20e81bf1cab1d8c364c0c30d921bc2526c7150e3a1ae436386d10ec22932360c6c11ca71bac061496592ca0bd434b898d15c22ce459e8a7b0932189450e81bf1ca3030c37386eb0d721b04368875d149b293403a4e4f818610743758e4d8f5e1d72725c2d9057939260318065164d391e253856c9c8b08ac1604e43846209c2720c3dd083938fe1ee842284d7021c34a826a8d971a5c3654e3d87ba13fc2114e398b5e107271ac02d058138b618682c09c4b384c57d4e1f8a2215b24cbc695092a12644c9cb491afe2d1a37bc0890ded1af634a89930c16265a05dcd7f16d902be0578df3025a0c44024869701762a6471886bc9c2f1bf40ac46bd966603a403f82f506221a5c57c83c3078e0db40f2820d1592385c5a040bb809202bc188806b0d2e020c17d80bb1c6a0f0c1e3835f06da03240f2820d040a38e4716849b01d20b1c712806105f6020c06186eb0d821bf470f81590d7a044c5784e1f82f205fc0c28aad1b8e387a35ec0610d2a05640af800d022613fc35e8e3b95d235fc5754e3995262a3c5528a9101e601840c2849b1c6f044c6df4e3586221a5c7184e3380e200040ac47398dba1ef439c40bb809202bc1888697153602ec718c1ff078d371e026807c81770bec04183110d2e2bec1e183c701ce0db40f2820d1596385c5a640af815e0c4402486971b8e383c0f2820d041208140ff83c306be02ea710ce290185387e0308adb14ea) (ReplayFast.packedGroup 6 0x7ec1458f030aba06f40d4820703ca037402f8f131df61e7c78f8f1b0d4a3c866f78b1a9e3f07ec78b8f1d8c662c2a78dc28b037a06a406d80dd040e03241988f13019e1a6c34a85d70d4a2dd4235846f0c7a39f278ccb031afe2c0278bc70f03ca3c560c182129e273c547708f1316813c5658d86330d4a2c72789c6331e231a945a14f0f95f23b8457a4f038192036c07680e501e22bd45498b0505ba18f4196455d837a06a4102855d06ce3c0c147828b168a3c365898ee1166a037406480db019e1a6c34a83311bde18cc31e8b5d0bae2d54785c46b1cfa11ba2aec1fb040a1bdc5618acd0aba0f4477e455d8dee15745478037040e2b5c7828205159a0bf40fd8ac301da079402f80db1e0e030c37387bb0db603240488f0985860ca22aec6f7040e2b5c7828205159a0bf40fd8ac301da079402f80db1e0e030c37387bb0da21bd45548039031e01c41458ac50aba371a783c08300fe2b2416b8a8e9e0b1a54249849715a235fc5674f0383f6081406d805f06ce1e0457e80ed030601c436886d30f761ef437386f90dba3bfc05b82f105ee2d1459a8ec505ae0b0c0488a9c9dff08140fd8afd030603b41038b5b03ca017c34a8eff156a043c0ad84ff16a635fc5aa80851e03124c0614eff840a07ec57e80ed040e2d6c0f280dd00be1bd454e807f0186124c24684971d362d5277ecb4506ce2b2a2aec6f70aba2b1277dc2f70462020c34a86ed0e36030c13b85ad0c1a18846de8b829d8f1a5c1838ec69df3044c0f7808307360d9c0e18e2712821c226e9c6330c352c4634a869716222ccc0458dd29deb3bd45794ee1846a3b8277bc75d08353bd61cd8b428eab1ebc3aa47638e8e1d8a779c63306610b5e04386950d2e0b5c15e4ef18d2a121c7438b311ddf0c24776c6330c393bae72f80c29dd3030c773c4bb1aba1b9a35ec6bd025124c607680e515ee24c454b4ee596660e6c5a24ee381161f32770c6950d2e022c16a82be8e5705f439547ff90021ffa76fc0590466098276ec39b03853b6e02f80e5012201cc753ce8b0dbd389e08981589b6b0e6c1524daf80d61c5a0e6c0890d2e0c1419480c901fa07344c8811703c536ae0ca818b155123b6182832891070c0c16047cd8d2a1a5c6da46e38dde1b8c061848d0926125c74d8b028c87022434b81cd1322045c0f1808f0dee190c554872b831e2b0a0d4c1a90dee0cdc32f86530d2e0dd41bb82051bd906a60d487cd15c636ac4418e270f9a2b8c3958aab0d321a6c34a8067009a01f475080cb020a077c7538aed15e618fc31288ec9107389c3958aab110629cc033804d1b5d389e3e68ae30e562aac0d48e27035a36aa713c7cd1c4e2b8a441c1a90f9a0a6457147cd8e562aac19b865f0ca6220c033804d020601f40d781a30f9a0dd2261c4c30b05220e4418a729db31bfc3cf875f084137463d78a198eba1072441ca191ba2220c1c781a88dcb1dd43a386e49ba3017c19b835f0d2e38041838adb078e3b6407681e5041208345608af1030601cc36887bb0df2156c0af48838e562aac19b865f0ca62b9444181a506e9220e34a86971105286650c87cd95de194c34c86950d2e19747008307078e08241068ac115e2145c2bf87cc94332bbc19b865f0ca62b9450c837300be0c1476c8dd11db6067c0394a198d321a5434b810b020e160c1d88a189db71b543d7876f060a0cc4311863d0c662bb4579848f0975374607180f11ba20cc276cc03700762a44731cadd1bdf03f416e83289ba318f4576472b83520e243954dc7810e03f416e8e62937f3804571472b824e197c32683590e5606a434a89bf0722273a6e0c5470a6a158a4dfc6950c9a194c34c86930a6e15244df85630ab62bc2395c1270c9a197c6e083590e551b2636487749b830e240d448838762220a6dac23b06160b02395c69510da064c0cb8a7308aa2bba362c72b00261e0c3624b078d4a2b624fdc30504f924fe06189299b8201ca43ec0190096078c0e7480190022b0c0cd8a709003062c0c38a748fff2b545838183150d1f3627d8a508f97032406a8dc68f6b1d743bec3dd08350cde76783368e8b18d430e47418c0616fa38bc3051b69157606d80c903f60ca416e81e2878b1efc3be433783521a5c1e1864d0ca61a6434a839107020e3c506887d0d2614dc2a489fb0ac6156c5ad41a98c9a197c34a869710020cdc1e281fb03a2045c0d4891f06fa0d6448641a98352055432f865306ea1a5c19b83c503f606a40aa8dee878b1a5434b892907620cdc34c869b15ca38040ff83c3078e2b8c1af82ed061a0c4418a8ae115be1c5c161831f058e2554548863f08a609ac2ae439f8f6e1ed20d4c6950352243432f864d06b2049c19b869712520ec419c8e0103fe1f2c1e183c71d5206841b6835f01960bb41868ae315be0884570871703b20b1c548433995ca1bdc56641a9869a0cdc34a8697125220040d48ac103f6384c0e8802d0032045c5548351158a09841d88acd1c0237ca0d4c69503520e2c42941a9866e193434a865d035206842778938866f1a5434b892907621a5434b89291002193432f8339078a2b6c37b8ea9040a377c0e68ac3155a00640f187450f9a0d643e2890d0f7e0cdc3a0839e8e8b1a543ff88531d4205f453a43c586721a5476d88531ba21a5c494864d0cbe1f341e287c50f7e1d0449f812706b2))) (q (q (ReplayFast.packedGroup 6 0xb040488a988c2302040f2871b01ba036c34a82770b5a1884308860d96863b8458e42a780be060c0f28e270dfe1e7c394871b0dda020407680dd0192036c34a823105ee030c13b85ad0652188416182a7054a3bec306839b041a2d722dec18301da079406480db00be16f40408e270df21bfc3dd879f0da21bb438d87290dc20a3c14583bb05ae0ca41988def05862c3c11882f70c660a9c06182770c1a2c721ddc1e501ba036c34a8b1104620bdc0618277132e16b43108b4e875f084405c81df075e16f404082110172077c02f818303ca16f471386f90f761b4437f879f0e361b84145828f0dfa1ebc384811301b60eec0e185550e562c445a6829d041a3b92395c0db05ae37bc58d8b0f041a3be458946e1830603b40f280dd01b6017c34a885f00e20bc417b82ff000600ec588827305ae16b43108b428b7b060c07680b903ca036c2de885f05e20bdc57182d715c116f605c80db051e0a2c2de43bb830603b40f283bb0f3e1c3c10943bb830603b436b83bb0ab916f67318ae287771c6c37682110172077c07681e501ba036c067805f0d2a1a5c01e83bb1afe11ac135847501462d7c5b082bd09162cdc17b80c2877700ec00180db162e16f414783ba8b7b060c07681e501ba036c02f869510be09cc17e82ff0b5a2d5431089948abb017c03943bb9bde2d221d7c2110172077c0c180ed02aa079406e80cf00be1a5456f80810226389c37c86ff0dfa1eec3cf87af0da21bb438481c3075e2ca423584751dfe2c921d7c08103ca197c3298555165e08341bd8b231d9e0ebc22d80c28173037406d80cf0d2a1a5c102820703f6157478380b912622c8c5978af71e563cbc58f8ec505820b0c018846f165202141e88b211e2e0b5c3cf8a970dc2024205ccf0703f6081c37b80dd01b6033c34a8ee31e720a8c05c84930936123424b8dbd0c4218742de8b691e4a2d9a151c6530d321a5432e808300fe021454c8b3b1d3e35fc13584ff0a3a160441540b99e723b8c05c8f0703f6081c10286f703ca017c1518b3515f203b40c183bb01861bac39587af0002385a1ddcee301ba036c32986990d2a1a5c32e830105e62d0c59986210c3a18d42de85810a3a2ce427f83bb142d1cae78381fb1dc62be40c180ed040a2cd406480db0dce1eec36d83d116660ca455682c301210a8e78381890e5602e4783820503ca017c15180010f02056417c8e208e5707ec03780ed1cf603947948afa854707ec03782a30e5608141518f3b03f6079402f80c30dce2ab43dd8edb0e160b1c1098afa9e770be41778b4485473ce478381bd035207ec10382050dee079406e80db00be194c34c86950d2e197479d8f29155a030c17c82fb05462d74310861d0c6a16f42c0851d16a613fc50b4aad81723c1c0fd81e500be1b9c37587bb0f5e1c2c37e8159021e084c54986f515593ca60de81a903f6037406d869501da03c45828a9304d63ca45814f3b83f63b6c16181cc9e7307ec103820516b63cde1e78b0881733c1c103820501720d8c5ad4f3581ba036c34a8491092a2db45c18f338b7a18821d9c5d716e902e62ae81fb040a079406e80db019e017c34a8697017224c45918af71d0a3cac7978b1f1d8a0b04161803108de2ca404283b30f7a1b740488a9705ae3cc61e88b2087671ba41d980c29e5f15747958e851e0e07ec57b8183040a2c8c49881e500be020c17c893e9e5700dc01c8a970dea2aba77fc03d00e53a1634a8e8481733c1c0fd80dd01b61a547718eff0172124c24d848d092e36f474f86210c3a16f45b38b0116d211cc0c18635006e2d1c789c2c71db53bfe7718f07040a3c4c3ac875d0ebe1eec3d7879f0db61bac37f8f2b166a3bfc17d8b0716b93cb61808b429e570d8c7834f298bae1d145854f2786c62d52792c4c908d53c4e1af8f07040a017c78983631c37037406d80d5019e1a545aa8d7f08de2d4c01883d709fe386c1424f139dc63c1c0de81a9040a3c4c2eb8f1b86c62cd2789c35f1e0e036c06a805f050616b471e8b070b762dba783c6f7040a2b340fd8e45879e2b0a6d8c5ad04fd2c1e06e80db0d2a1b8e2db86208abb07ec10382050dee079406e80db00be1a542ae86e315862b3456b80ed05fa3c146d88f0701861bac3d787191c8a0a2c5628ee1159208c413b85ad0c422c1a722c0db019e1a5434b818104de39145644db18dee08143718acd03f62b0c1e88aca8dc707ec0378db10dc61cae0768e7b15f51b8e6d8855d037a06a40fd820703ca037406d805f0dc60a3c1458afb16223bec3cf8f168dc715740fd82070dee079406e805f1e260bf442f872b03062ab458486f5152601fc781871d0f061b8a781c0db019e1a5434b818104de391457c485f80be38cc3c1871d04de0034001885e9b6315740fd820703ca036c067805f0d2a1a5c7818f1305fa36c478d8b09030638cc3c1871d030209bc7228b409c67017c36c87011c6536c67818f1305fa15740fd81e501b6017c07680e515261bd416b8aad15f205f408781811b62056278dcf031e260bf42ae81e501ba036c02f86951e361e7c376871b04de09d400485ad01861884791c49b1b793c6e7818f131e2e3c6a78fce2304e93c6e0fd80dd01b61a543528eed16153c4e10281fb03ca017c3c08afd01da060c0388f0d8daa1ebc38682129e0706f40d4820505163c3406d80c90662) (ReplayFast.packedGroup 6 0x285e59882fd16b9265650b86ef03fa08243d580b903ca036c067805f0d2a1a5c4ca8b3115e62c2c5ae8b831b7a020406186e70f761b446e68b43058208d458e81990631373605c8af30102079402f8dbd01861ba43de87070d2a0e6c0e180010aaa2ddc6bf8b6f1cc22a9c1358e0916f9265650b86ef04121eac05c8695132a2cbc5ad8af11b9a2d041cd8dd1092a126405dc0bb16e937466e68b41046202e4578808103ca0374067805f0d2a030c37486eb0f7a1ebc392875d0556175c5ba8d7f08de2db41eb8e389b9b02e4578808103ca037406d80cf00be1a5434b82c1006208d42378b1b16ea0a2c01d84951b892ab61e88af8932b1bbc10481fd132a02e45568ae515b60f4457149958936285c05c81e501ba033c02f8695155a06a456f8dcd131a2b8475f80c30bae35fc23786eb1cd626545744dcd8172079406d805f05ae3b845488add00fe00dc1458dc581862d4637387bb0da201d2588c6a516692ab624d8a1703ca017c04080c30dd61ebc3ae86e70f761b6c377820901ba033c34a8aad08de0f5c58883e1096609ac6e28b511d3537160408b25152e00f40494b5180be38e2588c6ef0412126c0f2805f0102030c37387bb0ed61a9425a8b56955b1a9445d4a178dde07f43d580b901da03940788adb16122a4c582826b0ffd10fe219843f0a2d1bbe13980b915821eac56b80cf01ba1a5434b80db0dde2b24160803108de2ab238dcdc504e11bbe13987ab15ae3c14563871b01722b0404081e501ba036c02f869505ee285c56c86210c3a16b458882710e3a1e0c37780c301de03c4565863515a52c46147882b1595285e1398ac705ee1eac56b8f0501722b0450b8aad8aaa2b4250bc71b01ba033c02f86951afe11bc56783d70b5e10743b087830e3a0a44138499587ae3742415c0dd01b61a5477647ab84e6082c1068acd0402391238dc0db019e1a5434b822b04620b0456444378d2a125424c8f18875f0b0457c427384e6055405c80db086e18cc1d78ae51ce62b6a319c201041a2bf21d7c3af0522036c0aa8273086e18cc1d7865f0ca61c6c1bd8365105519263df87ab0c9120ae2de811303ca017c34a882b04de1c743c1870102c213fc5a989139afe22ee2aa8b549057037406d80cf0d361a5434b82f105ee0bfc5a28b3516ba0b0416b861d006218d4237848112291c6e08983af04e6055406d805f0d2e39cc1e1835f0e361ffe2aa8b028e37079406e80db019e1a5434b8d7f08de2c0401884ff0582058457c86ff05ee22ec0c0463396b639cc5844437875e09cc0aa80b90cbe194c1d5837b1d9e10dc36a871b0c660d9c17e81e501ba036c02f86950ffe1e0c38e82750b5a182c3108b828fff017c38081891c4d1cae1d889128c67020417e81e50192036c02f828f05162d3458d832906623b846f78633058618f45a08aa517062dec118839b01ca123c70182a48e3702041b382fd02aa079406480db00be01bc100872b0ffe389c37f879f0e361ca4781828f05162bec787832904620e6c16182a48e570804089808103ca032406d805f0e562c044158b050ade158c27b81610dfe1e7c38d8f03051e2bec498c63d066120ae10081e50192036c02f80f10916030c37386eb0f761ebc3b587191e0612ec147862306622bea395c2010102079402f86951afe1414581856308b615bc58280f11c0d1b56578820115b510de1b383b10ab2055432986970cba156c4ea89d30a5a145a1d7c27302aa02e406e80db019e197c32986950d2e197456f8af71ce608041bd8b23165e15545948d7f08de2c9c28e803109fe0b0458f839b076a274a18cc05f051600ec03842a7822602046fa4273830603b40aa80b903ca0324067805f0d2e09cc1af83c3054e0d9c5728081063216f41d78b57086e00d401b803b007a2a745898b51014e371c23a8efd16aa0a3c17884890d6f373403b443781722b94089808104220554107818301da079406e80cf00be1a6434a80730da21eec35b86f90026056c1eb84f708de158c5aa858307b60f745a8843716a50ebe0c186d50192033c01a8037007a2a741d78b508dab03b40f2805f1e1a01ca2dec0db019e1a5434b822b04623b521d7c479014d0c660c180ed03ca084c38687af0daa084405c81df0d2e0d7c1e1836715ca05541078559030603b402f807300ee00ec147872b1df90a9e34b827306be0f0c1b18b2284e7060c07680b903ca017c1d7827315be020471386f90dfe1eec3cf86db0da21bb415380c306322c3401d829700e10c6607680c9019e017c18c8071006a00dc54b8dc7014a2c8416c8eb2863302e456f808101da032406d83191642371c1948a9705860eee01b8090854f3a14597820d16460f447788b2084e702e40f280dd0192036c067869b0d2a16f430882a715c606a41398add1dc20cc431e863315e63c2c75f4273830603b405c81e501ba036c02f8695051608b442f8e3305fe1e0c579871d04e50a9e0f286110b7a060c076805f0102389c37c86ff0f761e7c36886ed0e360a9c54d83bb006e0a2c0384611830603b414782f110bd0a9e02f818303ca389c37f879f0e361be43dd86d10db616f407680dd01b61a54153861110be01c417f800300761834139c2730dc316b4310461181da032406d805f05160ca419882c30dc2184417f86330c191b8604080db019e1a5434b822b0006)) (q (ReplayFast.packedGroup 6 0x3bb43118635096e2da20c1c63304e6079406e80db0d2a083c106820b0e160a9c4c781831afe3bb4764839b0e0a3bec73d470595b2125456841838416083431980b904e63b8c4c681e516022b3c76e81830e09263e7718b391dda37da385c70b05f20bec5a98eed16b91c2e7718b3516723bb478242a7841e082c1068633017209cc771898d03ca037406d805f0d2a030c37487bd0e0e1c9476e8d7f1dda0a9c38581c3001a044c155898f15b11c2e10782a70dce1eec385820d0ab207941cd8f0d15f90a9e37587af0dfa08341398ee3166a0a9c57c4edd959e2ce45a981131db939ee73d8b0a8d7f1ebc35f4df79d3e12545a14de59e0a3d02107c6331c3602e41398ee3131a079402f86971db2395c77a820f160e012417d80c30dd61ebc37e8de515ae37dc5844de584e63b8c3198ed901723bd41078b0700920bec70d8e57131a079434a85551dfe35fc5818de515a13bfe31980b904e63b8c4c681e516022b3c6f2c1831bc93bd61398e1b0c66395c7718ed9017226340f2805f0412244c1cd82f901861ba43de87070e4a3ca272bc0dd01b61a5477a8f2316da3cd472b4ef58d2a1874776863516da12345b44dbb8d2a36ea489c69516a6244c5ad4ed99d3e22ee2aa8b408c6702e41398ee3131a079402f8b071dfe18cc5798ae11e7a0bec061463391763d147858ef503ca3b6410686331df62b3276cc8bb1e163bfc58380b904e63b8c4c681e500be083c0248ed901860bec78a811315913b6645d8ed902263c0a45dcef5042207fc45d8eb29e8b3c2c77a8eff160e02e41398ee3131a079402f81c11db2030c78a820d1e832cd417d8b5c9e2b09cc77180b903ca0374067805f0d2a083c02482fb15f22b245a084ff0aaa3cc459d86ff08de1e7c1eb875f08353b6677a81e50dce1eec3858ed90ab208343198f0d9e2a20aa76cc6eb0f5e1bf47858ef50172079402f8697041e3b647818df7830637dc7134f039e163bfc13980dd01b60354067869515ae15547818ad09e173bd40aa8209105622ee45d80b904e63b8c4c68eff03ca017c77a8b0716ba2cd417d80c301ba036c06a80cf0d2a3c0a76cc1e500be3acc56184ff1db13bd677f8b071c3602e41398ee3131a079406a805f07563c1406186e90f7a1c1c3928f3d1e1a07f41008ef503863c1c006811102260a9455482c31e820a7c56282c9151d3bd61398ee301723bd41cd8f0a9e870ba41944f079e0e2d0a7a0c65f0ca63cfe1ba87169e7b3bfc583827301ba036c06a80cf0d2a3c74781cf0308dd3c3605c82731dc6263477f81e500be2c1c78280c30dd61ebc37e8f3d16863c3457c4f3d817209cc771898d1dfe079402f8b071e0a030c37487bd0e4a1c1c1cd8f29838600347944f3982fa01ca799c17d02b53cc602f818302b53cbe2aa8aa49e5b17241984f29854a0b0c70d8f258192036c1944f1d84e63b8c05c8f1983523afc5794f178aaa3c3e3528b769e1b3c1c153c0b904e63b8c57081e500be082c56481831c4e0eb41534f0b84023c1e3528b409e0b0be47964f038dd61ebc3ae83d70062017c6d8841c9dff2c1c1398ee30172079424c849715e62d0c0248b8316ba0804105839b16162b6477dc183054d2c1e58382729df31a543b787750f5e1d1c3ae86f1083a030c1eb83dd05f23bc62378b3a9db306240ad4eb38c662d6c0ff8b089c3709cc05c81e501ba036c02f86951c362b8c7598b4503fe082410680af15f62b2c5a686211dda060c08985ad168e125c27f8ed902b53bb634a8f329dcb0be41cd801108ba0aaa759ce1b04e62c1c5a78eb31db70f3c57d4ed582260d8c0ac4eb384023a163528b4c9c3709cc5838e1a9ca3017c7284e7b892a39ea70dc05f017209cc1e980af1dc60ebc1e68e1a9cf71a5421b849b0932080405d4e579afe2dd270dcee3131a18cc57e8ae516b607f456681130aaa07946e880c30dd61ebc3ae869516aa386c6bf835f16a6385e27f8e829b9b1ebc70b4dbd8306389a4cace5716de12445bb482b96b6082c56647ab858a2cd2377c26b16a90ebe79d82f3166909ce377820903fa09cc57b8b231e621bbc0fe827315ee03b405c8adf010236f40f2805f0f562cbc74280c30dce1eec3b580dd0d2a036c4ca861d0c4618d425d8b2a84e7265437781fd0f5609cc1d78b0910560f445a643af9b7a037406d8695132a18842d686ef03fa02e40f280cf00be1a5c6e683af15b603b43648e3b058200c4115846f0e3602145754e3b931a2b84118871a8d931a5424984971c750ebe6e68dbd01ba036c34a89950c4216b430e86ef03fa079402f80810d920ebc739871b0926125c78c4e7381de03c457d863516090ebe06d80cf0d2a1a5c1158231075d398e1e88b488d9303b413989951056398c1e886c89cc7037406d86950c42125c1e88df58b6a2d1a6e6c0dd0d2a036c4ca861d0c061bbc0fe828f1bea20ac07686310d9212345a546c98172265470180811b7a079402f86c91b99380e4158ae29beb3c7457d4dcd81ba1a5406d89950c3a188c415863109762d2a139cdbd01ba036c34a89950c4216b437781fd04121eac13981e500be0ce457e85bd16b602040768dd10e360a3c6e64dd18d2a124c24b8b551afe2d4a6dec9950dde08246de82fd05e237364158b449b7b2654377820916460bcc4158b20932b1bbc1048995142f285c17f83011645) (ReplayFast.packedGroup 6 0x7c7884e0d84e6007c7578e0d1dc63c42787c3310c4612da757c08d01721a5434b80e301de03940788deb0582008c070849d16960b5c5514e0d803e0eac50b82731e4607cc040805f01861b9c3dd86db0d4a3832745ca97153e2a542d7828b1ca13836046808101721a5434b8b43057a0b041618031046a11b458e8e0d0076025455342738aaa007c79181f3010209cc7578b3b1e1e2d5418883071d163d12787c01f1e2d3abe139801f0aaa3cfa745c0ed01de3abc5814273803e15545bb827316760bec79181f30102017c74580c301da03bc5818b491c023cf2745c01f0aaa2ddc1398b3b05f607cc05c805f0d2e1bac3d786fd0e323c3c5aa83cb06be3a2c5948f35015d3d1e1e68b4884e7007c2aa8b771e4607cc040827301de03945a482d715413d165948b491e830a3c7084f3f96ee0c3479ec6a516a93cd61b68e0112ba36f4581427380be1a5434b808b0f9a0b04594823505fe09ca745c05f052206026e2c3611651007e04080b900be1a5400f85511e6a02346bf84a9162e11bc5b68b4107ae0f845b1803d1b8a2dec1358aa501ca1344176830906262d3459782c704620a3c15280751d161c9a268c08d09521a54237802509a218726e2c08100be03c42458f3d05da0c241898315169a2cbc5ad828f03e2371279ec48b01e21a5430e86210c4616b425b8d5f1e413cd62a88f298aa62dd2720c48900be3902790c05f0839060e02f86950d2e1f341608b2f046a0bf40c18b1a9e3b18c430c4f1580be125c3608a189e1b03bc0728a9a9433017c50c4f0b8aaa07cc040805f1bd62ccc74f8b1f01ca00dc24b828f1b893c0e3dd8eff8ed612da75dc28f0e35374634a8dd09d5f38045a44ddb878e2cd26e8c08d08de00942684db189461a5475d4b5187a22c0a268c695011a134423541c1883601cc27b817902e1042602f822b002208c420e8db11651007e0df81c10212007c06b831516a22d6a00fc0b90d2e007c1e38b5a803f1a5434b839b16a22d04011801f058104260df808100be04246ed84b31d5e0bb41848315061e1bbc59a8dd1168a039401b82c71dd73bac0484efb804a0382778c6971c130f1c5aa4ddb8212020434d86951bb60234254846b08de0f84242808f1d5e0bb418a86ef1c12244a757c6951bb612a47524ddb8212155405c86970d462d52084c5550d2a1a5c1cd81090046007c01280d701b20b047784b51810202e434d86950d2e0e6c5a0808b0f9a0c3c15e8b1705822cbc5ba822b046a0bf458d828b0076376c5bd84a316a1376e02f869501e2122438d80c30b5a1ba431087bd095a1aec7578b6c95ff08c41488ddb0185134626880e0821315540df808101721a6c34a86970736042476c808b0f9a0c3c15e82c1045608d458b8b6715fe127c5a8c61d01c218d407f82ea962f1a5c0458695061e0b0401884a908dd2bfe02f869516ce2dc45948b17095a03c424682fd051618842d6871a82130e6c2aa81bf010202e402f849715fe2d44259810909463bd459d8deb011a039401b80e101260bb47754b51892e155404080b90d361a54362808d095211ac237803107c212145a880fb1da603841878b3c8d8b017c34a869716762dc404587cd061e03c43624aff892e020402f869515fe12cc2518ef515f237ac07680371cc20bb417987ff0c393bd62518695061e3aea57fc4970aaa020405c869b0d2a1a5c57f808d095211ac237803107c212140478b511da637ac18782c09da70204704c0f11c112d4634a869705da0bcc07082c101fa2cca57fc05f0d2a1a5c5818b3b01da022c3e6830f0d8b0b04594823505fa09ce58b818381860a2c01d8b5081731a5406d80dd0172060c07780e501e209cc5718a9115da09ac3a28f1c8c671a5430e8eed168e18d45b442738306039407880dd0d8a11cc319820103fe03bc13980db12262bfc4c78e7b0d8a18cc10080db01ba09cc0c180ef01ca03c457f898f1dc63b640ff891303fa197c32985d71da52bfe34a861d1dda2bfc5b44b07970613fc56c46c5960e18cc10081ff030603c407280ef0dde3bd470d85550d8a2d3277ace570d4a39ce552826b16f5395e553826b16f9386e73d8b768d8b09cc771818301ca03c431982011bd607fc377839b03fa386c0898b07016602e44c680db07ba15545c18aa50bae1b1479046ef96b62d5c54e85550ddd386e4ae8a8f04d62b4a6f5cb4115322cf42aa826b16752bfe31a8a9b169a09ac6f547ff966618d459e4633830603c407280ed15262c141358b031c36060c07680e5152603c4582826b160609cc7718af90c662c2c2eb86950d2e2bf43ff839b07b62bfc23c8a129c370eac2aa8eb28fff060c07680e5152603c4582826b160609cc7718af90c662c2c2eb80ef15f602cc05c898d01aa197c3298afd0ffe0e6c584820b1586044c3628f3f15e91b1602f803b045e1b141554633830603b406e80db0d2a39cc30e418384e602e406e80db0d2a18cc0c18ae91afe3bb478e43b38d4a0eca153cf071669083e37880c2830718cc70d80b904e63b8c4c681e501ba036c02f8695030607f40ff820112261c2c76c8e570736030c37487bd0e0e083c1538d7f1dbb257408981c29cf71a945ba498f970615546dd42a796de1a945b6420f817209cc771898d01b60374319818303fe1c2c0f2805f1c36080472b80c30dce1eec3b586950c3a)))) (q (q (q (ReplayFast.packedGroup 6 0x1ffc5b78e1f09562b6458ec56d02260d9c27b8e828fff0f7404580b900be1a5434b841b00ea13dc01b803b0ada2a9c58e80df1c951bbe37587af0e321b9c3dd86d11686022c3e68b310756285c05c805f0d2a1a5c3068303051608b418c82c104de05e4011802d06be0d9c0b78ad88d8b07c4040805f0d2a12bc3778ee306263bb430e8b39164a188c36287590eba1eec3d7876b0dd612ec06182f30ffd1bbe05c84af0ada07c415588eb0dde2c9470f85050efa2c7c59f8b331592062c147836710bd2c965928b671672122477a8b68964b12442458b3b1dea2dc2475c2f305fa2c82377c0b9055612bc0f8808100be1a5406186eb0f5e1d7438c86c510422ce4377830f0dc12086257856d09ee07c40408e1f0efa2c7c0c18ac88efb1a5418785b50c411bbe02f86950d2e2c9c59c8b4701160c3c160828f045609c2362c0b9095e15b427b805f0efa2cec77a86c4855712bc139c6951ddd060e08983671d05007e32d86530d2a1a5c00f8273170623ac6bf8b6d030620841558b5b0dde079c0df8b091c022d340578ebd165e16fc2d789268ddf2e0c17d8499010202e402f869701861bac3d786fd0dde2cbc18880af079638041af836d161236f456b46ef85f61264040805f04621bbc2d78f170e350aae410808103e20e6c155482181ca03c473942ab97060bec34a8d7f16da126402f80c30dce1bac3dd87af0db61b443ae871910420aac5a68b631ca22dec1358b251549394634c869b0d2a1a5c25986250c7e182c50f4b6380be030c37587af0eba1ba43de87251ca2107414a801107b22c6c1528b63046616a402e82c304c90aae34a8d7f17062db424c82fb00be030c37387bb0da21bac3d7875d0e32208403586e90f7a1c943b580b9060a1b045bd8eaf1e4216b413f822b0c160aaa757c305011a1a541eb846f019a3c3a410cb8305f62db424c80b900be196c3298697165e16fc11885af04ee208420e842106be0d9c00284f715ae01cc25cc17902e9060e00f827317061a544758d7f16da1264046808116821f3459782ff0b5e3abc25c8b5b03e2060a757c273168223ac0778eaf06062d320c1c08d0f9a2cbc34a8d7f16da060c7288f17851e2d320c1c08d0606060a78acb2f1706196c32986950d2e2db457fc5bf143316bc50d42d786060b5a475c2731e511bbe04080b900be1a5c1838e0107962c241af81e715fd12e605c86971bfd09ce00f80b904e612e44758a191e2a03b407280f10dde0c446e880ae9e2b12e400f827311d628645ae82fb1e4607cc040805f01861b9c3dd86db0ed63c540578b45096a2c943774f15803e3c8c04081f3097209cc4758a1916ba0bec02f80c30dd61ebc37e86e70f761dac05c8697060a1b0425a8b57079637441af836d0332389c5694e8b878e2d5a50cc1f3010228641828f1494333a2c17c8a191e2b1a9471c4f0b8996038271cc3cd169d2c9616383ba94331a9405c86c11e46017c06186e70f761dac25a8b7c91d709cc00f88eb14322c9407780e501e21bbc1838f3c964b007c13984b911d628645ae808d0d2a037c23783e107ae0bb46bf8f2303e6020402f80c30dce1bac3dd87af0da21d7471c83071e2e3c542d78b21164a00f414c80749c73007c5ae805f122638e45914a19811a1a5406f846f07ae0bb46bf8f2303e6020402f8a1901863a2e07280f10d4a395a50cc6a50dd61ebc3ae8f2300be2dbc2ad841a91d709cc05c88eb143203b407780e501e21bbc79e8dd18d8238045824a198972007c4758b5d05f61a541398d7f1e4607cc040805f01861b9c37587bb0f5e1dac7858f170e32023405c8695096a3a2c24e8dd108d611bc01283d701c22864267860b0c12298278bcb53164e3d045a34f0b803e3c8c04081f3097223ac5ae82fb00be030c37587af0e321b9c3dd876b0d2a09cc6bf80b90d8212d47458b689df702e434b8ed9878e2c8a769c35f07951b0604686950d813a2e17d80b900be1a5c5958b57046216bc1e5835f04ed23ae00f8273097207cc040839b0d4a23aa6e8c49d1ba138361f08b3781fa1212475c8eb01ca03c472b48eb966208c417c8695011a3c8c02f80c30dce1ba43dd87bd0da21dac39282a511d62d3c76082c707c22a9c23a846c91d71a540468f23017212d45be86c1893a042c77d846e897302e434b8b3709723b8c6f68b348973007c59b8b5d1e4607cc04086c109720bb4186830312262c8c5a285af01de0a3c72844b98d82007c59b8b5d04e602e434b8eaf09720f1c50b44b98d2a023434b82c1006211b4237849d046a0af416186531afe196c2df8f2303e6020402f86990d36030c37387bb0db61dac1dd8e8b05ae028c31f8deb11d612e459585af16d137ae34a86070c1223a25aec04916b91b0659b869504e635fc00f8f2303e6020402f8b43163e2cd417f8e0d1d5e1b046f54e0d803e2d0c58f82ff166e2cd476c83071da63c2a6f5c71905fe02e434b83cb06be0a4474a4b3784e6023400f8f2303e6020402f869b0d2a383406f82ed08de00c400e83d707c23c5c77183051db22cdc5998ed3007a03bc6f580c3011e1b9c17387bb0db61d4404a83f31cee16741324f1784e6383406f82ed1e2e0c0c79a80ef01e23cf6786826b16953cd600f869504e6023423783e11e4607cc040805f01861b9c3dd86d10d4a3b0602f8b31169e2d941478ec09e2f) (ReplayFast.packedGroup 6 0x234c1cd80e3017201bc34a84190c2215a4586810904d611ac58284750ae2115a586c06b060a0382308c01f094e184257fcaa31aae2a4a084c4190cb6194c34a869704e616fc0848d5716062c2c57b85d7143104265b88b7d0bae042250fcafb1aae2d2a469c8251aae2be416b8a92904b2a8c16b8b3c90472d0c16b8aa68c230044078801f0942154c5b841098832196c32986950d2e2bfc5954011803e02e434a80110736042422c8d7f094e184441188250d8a2e04371c695091e1b8c6dd4825811a1a5400f84a708de0f846bf8b5f017215a41eb8b27104a09cc5a3828f007a017c03a86d30f7a1d4c1f848258d2a0234253846b1afe11640de865b0ca61a5c6dd85bf091e11cc5b4808f1aae13340ef8deb11a5208e308801f0212129c00886950932122c41186e3011a1a54253846f07c202e42b4846b04e6131c17c805f16562d2c5b0828f007a01d436887bb0e2a3b2a411c08d0d2a007c25380b90ad211ac2638b7c8d8b023434a846f07c20094235869b060a1b0459b80e08c2304240468695003e129c23780b907ae15b427b801105f202040f8805f01861b9c3dd876b0dd61ebc3ae86110db612d474d410980220e6c0f8801f010202e402f8109090e15b427b8b3f0d8a2d9c70f850515a22dcc089818b02b61ffe37e87af0e12070a394c3131dd91b1600f801102122cfc05c84870ad20e6c17c81f101021a5434b84950912116c5098823104a1b143ff8b0d16fa1bfc26684cf0f3e287c0708729060a0aa418f8b4e8fff0c4c5b246c58d2a1a5c05c84870756197c32987ff04e626543628b311c3e0d9c1bd89da8fff0eac05c865f0ca61ffc5c0cb69168e355c1e88b0096cb1a5430e8621099a16d45b44b3f88321244245899516e2355c6d88b030612398a084c01105f207c400f80810172017c06186eb0f5e1bf4084855316ce387c2558ad10ada044c27b850502b6062c5b94b158d2a1b8a586c0b909a215b427b805f16de1b14282811302b6062c5c047cd9cce2b4a39cc05f0b5a1c6c1478df48d8b2dbc70f8ad8830707c4040818289a312ac2578b6e8213004417c808103e2017c06186eb0f5e1d7437487bd0736007c05c81090ada13dc20d87070102003c0e1410980220be404081f100be030c37487bd0e4a13442a986c500d61bac3d7875d0dce1eec3b5839b003e037c2508b7102120a941618739165a2d2239cc0cd01be0ca2362c4d10832004417c808103e2017c2a98b291ce208c4148871a89a3007c34a86c509a22ddc25786e386261b8a362c6c500220be404081f100be030c37587af0e3213445948b490e0b0a3c76546c5803e1a542688b77095e3bba268c01105f202040f8805f01861bac3d7875d0dd21ef439286e70f761dac00f8ee5096a02e402f8e73097312842578b7c802307c400f80810d2a1a5c0088459011a35fc253846f00620f8426886c50f9a2c5c16082bf06060b0c3828dbb164e2d1c5af848f051e00f4239873909711c1624c848b16ca395c760803d0ddf3a9c04a46c5811a1a5425380b90ad211ac22c8e9f0916131c59e44d18172129c2b684f7011a1a5423783e107ae00940188d7f0756017c34b84d10f9a2c5c1608a170606030c37386eb0f761ebc368875d1d8218445868b268c23017c20d44d18172129c046869508de0f5c22c805f1d3e2c743ac875d0f761ebc3b586eb096a030c59e82ed09a23c12008c1f1003e02e436286ef002212644ca848f092a37dc0368e1f16e2022c3e687051aae3a1c1b38b030c222d241818a9e80231bbc18081f1003e020405c805f01861b9c37587bb0f5e1dac3ae86fd00223b8c59d8b151672387c2558ac90ada044c27b850502b6062c59f4b159dc60f7458e84a1162a2cf45998b2d8c4a12ea58ec0b900be39ca58ac3051dc603342508f0f167900463778301010207c402f80c30dd61ebc37e801f017236f41dd8011162a154c5b38e1f09562c745684b158172017c5938e1f09562b1c2b6811309ee14140ad818b16592c3604586eb0f5e1c6437387bb0e6e1b4418080b900be1a5434b8b47051e12e416182bf005a08ac11a826f162a0d7c1b38319159e05e40b744b986020c941e886251602355c5b4401181160c0404081f100be030c37587af0e321d7437387bb0da202e434a869708322a545948e7116920a3c138827504560044001835f06ce0b04211807115a2035c27b84b8952b020402f80c30dd61ebc3ae80b907ba2a545908b0d01be39ce2b684f708352c3604586e70f761b4402f86950d2e0b0411a8b0d00760a5403a4a9587ba022c02f80c30dd61ebc3ae80b90d2a1a5c2d78e41084613dc2b680df09420b045a5822b1d750eee045808100be030c00f80b90d2a1a5c1818ee105ae0af416082c3004608ac54a83bb153f1a64255856d0ad20384282810b020e160a1ddc6e70f761b6c04083bb153d2a56040805f01861b9c3dd86db152a00ec7258091152d392e02f85af05161c6a54ac6e70f761b6c04083bb152936f6180808103e2017c06186eb0f5e1d7405c8b3b163e2d8c59c8e1f09562c745644b638172017c1ee85af0846390427b8b3d094215b2377c01f0d8a0eac05c865f0ca62d0c5bb808b0f9a1bbc4ca845b0fff387c1bd8ece8ddf2d0c04587cd16620eac50b81f1010202e402f80c30dce1bac3dd87af0da21d743778b4f051e)) (q (ReplayFast.packedGroup 6 0x30c0f381bf143e1dd46ab8af70b5e0a3c49347758ca6106432d85bf0d321a6c595863f0b5e2872318c2a902120eec4b287750922007c05c856900221a5431880d1062a2d5c5aa84c708d518c605c86950d2e18743188e8a92cb1a54176861d0c622cac1788b4a92ab2d5c2b78b588eeb0eec084801f01720aa42b684f70102017c3ba80c30dce1bac3dd87af0da21d7420d83d7000a0f745b0807516920a3c59447758022007c0f386f1062a1c8e5ab8d5715f91bc634a8ea48777042400f80b9055215b427b80110102017c24587231dc60eec5ae80af166a2d1417d862509761dbc3ba87af0e8e1d743788421018606fc72843bb86260eea391c48b0212007c05c82a90ada13dc008808100be25545ae8b3712ca06fc39180c292cb194c20c865b0b7e2d7c4b249558916017c1dd82ed062a0c3c59a8b23168a08c4147863508360f5c1ee8b6116a918d634a87590ec21eec3c1876b0e3a12ec13886230b5a1862084c419003e02e415485690ada0044040805f0ca61a5c32e81090d8a0c144aa88d30c6a2d744ca8b7305f6357c0618b8116aa2d945b84d5f837a1a5c0f38e7915fa0db41e54b8187ba13dc02f86eb0f5e3bda5b9cee30ad215b432986970cba2cf459a8b658ade0f2c1b685188c6b0c1434c86950c3a18d454ac52d0b05255608483050172007c15486c51dc615b427b80110102017c34b848b07762d744aa8b55167638041e582fb16060d7c1b681e71d722b424aac05f0552007c05c856d09ee122c1ee8d608777122c34a861d0c42188c2d6895482130aa4008801f010202e402f827316ba12641dd8a950c221d743d786eb0186079c08488d316062bf45b1c3071ba1234e6ab8e0116ad042600882a904e62d7424c808101720eec54a805f003e18443ae87af0dd6030c0df81e70eb21eec36d845902123a6446946118932106405c856d09ee017c30883d707ba2d84738842096c31a5458ec08d08dd2a5617682fb05fe285c58f8b2b0116042c509cdb901c1184624c8b1c87770044154827316ba1264040805f07761c8c30885af14262c8c17d8e010186079c57b461180be0aa400f80b90ada13dc008841904e62d7439184990ca6196c2df80810c222592509c4190d2a1a5c73885af011a11bc58f80311105259624c8e5b12ab10844a8cd5f09751c8e24c8e048777004420c82a904e62d7424c86530cb616fc00f80b90ada13dc040805f07ba106c3ac875d0f761ebc3b586eb09760eec308c1bf01860bb417f8efa8777188c3048a1c8553004400f865b0ca61a6434d8695094212ac2578b5d05522d4c30883bb168e18fc0578625164e16fc14786c792a2182c4aa43bb8172037c34b8011003e12ac1548b5307960d7c2578b5d090e020402f8e011602079c0cc83bb1dc60db459c8723159d0eee00f84ab055200445a98e011602079c34b80df01720f2c1af84af16ba121c040805f164e0bfc14883bb0186388c74a42a98022007c2578b5d0956128432d86530d321a6c34a82a916ae1b1c5a5863f015e2cac2df85af051e253c30389508d8f02e406f86970022007c25082a916ae0f2c1af84af16ba121c040805f1c022c140f381990d8e3b8c1b68b3d15a61c8e17d8e368d8f0aa400f84a100222d5c7008b0503ce12bc5ae84870102017c59582ff0b5e0a441dd871b04622cf2154c011003e12bc25382a90d8e02bc2a98b548553004400f84af16ba259417d84a7090e037c04081bd0172017c34b86c705522d541e58e0106da0d7c73c8ad1031238da154ca130d8e004400f84af16ba259417d8487019a037c06c808100be1a5434b85d70552286c304827f04563c0c39142a98b5a39042e4875b065a1ef416187250551284e00f84a701be004405c86971c12121c0408011003e12bc5ae896505f6017c0df80c30dd61ebc3ae86e70f761dac720860909751b1e008801f095e2d744b282fb094e12ac2438081037a017c037865b0ca616fc5098a95165239c414886c6952b007c25786530956196c2df801116ba037c05c86950d2e175c50d85af1db1284e008801f095e2d744b282fb094e121c06f80810172017c34b81bf01861bac3d7875d0e323bec11885af1c8209dc7698b5492cb007c25780111426259477180af1669259600f84af09421a6434d8a130c7e00445ae84a70956121c06f80d3037a196c32986950d2e16fc4b282bd05862a540df8a1d16bf16bc7288b20943b1a5c72d8a1c952b2cdc040805f152a2d24594828f0c4a370a59bc2f505fe2c824b2c05f00de2ccc58f828f0b5e2592509c0df002202e434b8a131dc6376a509c011003e12bc5ae84a70956128424380df010202e402f865b0ca616fc5af8ef11422284c16b8b35163e380417f8b631d1a3952509c011153a2cdc70081e71525284634d808f09021a5434b8a130c1628425afc011090e037c04080b9037e11cc59b82d71be22cd259bc011003e12bc5ae848715322a5c17f83ba88e700dc049826b8dba1ef43b684b48023007c05c865f0ca61a5434b83ab0022038c07680ef01ca03c450f88d307362bfc043826b0c222c342398b371aae2c0c5808af71c3e09cc1bd8ac316162cfe1b385d713b52cde30883ab0ab2197c32986950d2e2dc473387cd16560dec1b3827313b6175c5be4611894212ac5b4426b803e004407680e501e22bfc04380ef143e) (ReplayFast.packedGroup 6 0x175c5644a139e0a03c424380050352017c59b8deb0106030c37587af0dfa284c02f85af15b22afc6f8c3671d212cde078848701be034c02f8b3716ee2ca45b58ad11be22ae26f0c6f70d2e037c34a80d30172074401682c1022e04340788487000a07e46f08df6954f2c2c7098aa69bef00140fc8f0500be2e0c5a08b2f15ae2af46f8c08304620d9c0be8e1c9bd72d0c2d78b1e9bc33c14078805f1e22020c7034ddb81e2121c06680df000a06a402f8af30602376c771898d1d7e129c0fc80c30dce1eec3b58f0e9bb70014579830101e2121c0d48adf0b5e1ae475f8dd3894e36e235cc00500be3b8416b8add15220a2c35c4dd1800a36f65798db98d4a2bc25b9c4ff1e65200632f865306ea0a1222ec2fd163d01ce35b86c50612001405c869708ba2b940448de903a2008408b8801000a0ce45728697011202e40e88117156a05f43c081a900be121c25484af095a2d545ad807316a52d7e0448de903a2008408b88019b7a038222ec6b70d8a117413946c5800a02e407680e501e22c145518e1315d9117600284af03f212b4254848701b2034c36282f901061adc18480b900be1a5c06186eb0f5e1bf422e8b7316be2bb440086f703a22b4c08681171abf13fc7998aba96e7001405c805f0d2e2ba437b81d1159e00b40868117156e05f40ac835f13f52d7e00280b900be1a5c5af8aeb16ea1bdc0e88ad1021a045c27f8f3315711176362808305f2001425781f9090e017c06186e90f7a1aec25684a901a61adc184845d104a357c5b8445d810600140d480b900be1a5c5748b2716ce0744118845d021a045c0098039156d209600284af03f212a424380d301721a5c5af8aeb16ea2ca437b81d115a204341b38e168d8b1adc184800501721a5c4128b731dc62cf457086c5011237a40e881171b722c346dec0fd020e078a6dcc00515c21bdc5648697011202e40e88117156205f401c81a900be12a425784ad16d62d045c0807388ba13fc0398db18836358670586d08d6f128c35b4b65800a02e434a869715ca2cd40448b6496e709cc4128309000a034c25484af095a2dcc5c08b6b03f20bf46af482581ca03c44124d5f810a121c184800500be030c37587af0eba2d7c576880100221bdc71e8ad29703001405c86950d2e2ba45b28b3896e7001405c86950d2e2b7c5b28b1e96d7001405c86950d2e2bac59d8b659c6a07420fcc1f503f22b5c37b8af096bf021402f8695166e030c2d686e70c361eec3118efe966f017c0428e551c812bfe5a48493169902ee34a80ba95ef2d745c18a1f9aae0f445854997932e2d3a509ce891661264e15f82c31b851c1602f80c30dd61ebc38c870492cb1a544c949559d0a2d3a495cb4d09fe2b2a362c4870916123c2448dbb0e521b145b348d391a62df424f8b6e924f2cf424f8b3891a7128c2568b68900312bc2518b7a8fa315b449285688f9b2d042558b388eeb07c40f98b5a8ecb0c1434a85b71ba51d1634b830701720f1a365cf1f01851ade34a83090e8918c65bd86a516f9004634a80108adf1ef43b243bb811a11aa193c05f01861b9c3dd86d100ea000c38d42a98d2a1a5c04582bd064e0382084ca9d05ae2cd200fc65f0ca60dcc0ba40118b5a374a002c0b9003e004400280e301da03bc07280f10e46287c57f83071c02021c58284a11425001605c8697000a37b431840058212001400f80b90ab20eec3ba82a90ade355c35b8e1f0d951ade7178b468adf020405c869516562d2c5b487cd051e35fc0f78b71092a384474e8b3c85531dd40848005003e02e415485690ada00440de865f0ca61a5c46986b7060e15bc08583cb1b720ddc070851102d2021c5808b6b03be066c3e847758776180c00280110d2a2d4c3ba8d7f1d910eee0088b5d077618c2385c3bb16b918c600f8011055202e42b685690212001427b806f16a62d5c4aa87231c3e355c40081e7159a044c6f08f308213001400f80b9055215a42b680110212249c5ae848f0e1602bc5a282f50c611c2e00882a9003e02e42b68569000a04244938b5d091e3b8c25984f701021a6434b83050e160f2c700835f06da357c2c1850516722b3c17d8eb88e170044154801f017215b42b480050212249c5ae848f0e1618c2493c0b90ca61a5c32e83130e522d4c1e5836d124b14b428c41098966001400f80b9055215b427b80110d321a6c34b810916ba123c3ba86b70c7e2cdc4938e1f124a18944b281ef037e2b1c147892a92cb1894247808100be3ba2492c081037a2c844928acb02260d94741492789661a6434d863f0cb6194c34a8b27168e16fc14786250d8d1dd650b86308d6f15a42b6865f0ca61a6434b83071c020f2c2c1850706ed18c6002801f01720aa42b684f70022020402f8b531c3e14145668b59022607bc0c58611818638a40ad4109800a0aa434a827302120bb431085b51bea0bc4593410980220aa413980050d2a0eec5a981091afe12245aa43bb81721a5c3514109800a007c05c82a90ada0044040805f16462d4c5a2828f1c3e14145668b5903de062c35b4005803e02e4154856d09ee15a4008808100be04241dd8611162a2d740578499168a255439182f503ce066c06186e70dd61eec3d786d10eba01cc002841a8c230eec08484190552004400f808100be196c32986970c622d742df84990c222cdc3ae87af0dd6))) (q (q (ReplayFast.packedGroup 6 0x194c32e843e8e0b08c4041805f0b5a1ce472184930e3a2b5c55e878306ce05f4719451180e62d245a38efd15962bfc0428e830a2213dc21946f191d61a5431085b51bea2c9c4698acf151a2ada364cab1127e2b22288cb3315fe08c439c418b91d6001405c8ae315d62ba456f80ef051e1b242b685110a0a2b0457781f506ce062c42f46c9800a2ba43be8ae1010a2b8c07781f915e21b24382419b82562c54095841903361bdc46980730d8a1a5c04480b903a2045c47586f1061e0fc45a48abb96522b4455c8a8d851e24fe1b3817d10bd234e00280b90ca619740fa81eb03f22b0c2b685690ae21462362c0b901da03bc7128f0c87e30f74248808511d61a5c04480b903a2045c08686f700be030c37386e90dd61eec3de87af0da21aec37e871907660fc4251cac7155e3a0479943f18d2e022405c81d1022e043437b805f0462004c01c8ab315520a3c1b3818087671a5c04480b903a2045c37b8b3315622b241f88b1e833704ac0028aeb162a0f742488073000a2b8c17980ef01722b7c14786f1061e2b8411883b30ada15a40cd852d15dd066e05c856d09ee001402f841b0eb218d43dd8aed0da2355c03b819b15b50ece0028adf051e1bc41878ae10462124404282f301de017c0fc80c30dd61ebc38c83b504dd04ae03980050172017c34a869701a6036406f8487094612bc25686c503f204ac37b81d1005a043408b82c1075e0ecc5a38b67159e2adc042817d01861b9c37587bb0f5e1b4437e8e7502b22c9c412c35f04f90ece039869701be034c05c812b03a200b437b80d9076616dc40043af9e760ebc59946c18d8a017c5588ac908d700e479c43b38d2e037c34a80d3017201cc09581d1005a0b0408b810d0dee001425781f909461b14243805f11d62dac04180c30dce1eec36883b30d8a2cac5698abb16960fc60be8e74876701cc4758005095e07e425186c50d2e037c34a80d3017204ac0e8802d05821bdc086811716d6020c412412b800a2a32039c005035202e402f86950d2e01cc0958ae506722d7404481d10f0200bc08b8ab502fa0ecc04182fb0bae2d542378487093a129c3628b5b03ee24fa1d9c12b16ca0c0c59a412b80e602e434d869511a604ac771830516be1b0449384b3011a11ac2378e0d161904ae469800501721a5434b83b3025602346bf846f15d200bc0e8412b876601cc50b88d3000a06a405c805f0d2e0fc404486f703a22d7c086811706062e042b684f71b7236f42eb8b2915a22ae41b3803902fa04ac0ae4dbd8dee2cec56481f5153d36e656c8abf03ea00e40be8e1d02571be43dd86f302552e06181800503f2249454f80bb8d4a02ea54fc697011202e40e88117021a1bdc00281a900be021424a85d7163e2ac4564817d06ce056437f879f0dda030c07680e515f2384c54c4925800a07e434b80890172074408b810d0dee017c5a18b831c3a020c79186ff0f3e1bb45c080c287e3001405c8ae915e6249c036808b06062a7c6dc43b380e6234c00280b900be1a541d9856d09ee249422c808d08de00bc1eb83e113222b9c5798e6b007a126421187590f761d441f8492591a602e41d9856d09ee15a420c8073142e194c32e8dbd0dee24926dec419132a001402f8af315be2bac49385af07ba3b842118add0ec208b414587830e3a09c21d9c07311a6001405c869507660234237802f132236f21d9c0730832285c4698005035202e44ca8dd116be0c0c78380830766373634b80890172074408686f7000a07e456c8b0716620d9c7418b8181da03945534b5f8d2e2d7a493c0051e31234e5c088d301be03640398ee30d821bdc34b80d301720744016865f0ca63782360c005035202e45768af30d823afa469c005170212e40fc80df01a601cc0d480b90d2a1a5c50b8dcd11a6376c37b81d1005a043408b82c1124e175c70b8d7f0d822da270bce230d8a127c5b34ddb95da127c57444b981be034c00281a901721a5434b84a10972129c5768b7103a2175c01682c1167937360398b8101be02e46e686c10c61373600281f900e6285c06f80d3035202e434a86971b9a1bdc0e8802d021a045c1608e2301da03947838aa70bae2c0c7098aa09b9b121c06f80d3000a06a434a869715e62b7c5758ebf010a3b8416b82c115ba2a4411580e51c952e0624380df01b2034c03980050172017c34a869701e2376c5c081f91c523b8c7828e170dee0744016810d022e200471784591afe3a7c5678ab7010605f406189fb0dd60d7c6e64e2f896610b42584e29800a376c5c081f900e6285c7144b8181be03640698005035202e42688a9f094e2e042eb8b669c5303c424380df01a602e402f86950d2e385c37b81d1005a043408b82c11c4611646bf8e9f164e2b3c55b808306ce05f46df4e23890e00140d4805f16d6020c06186eb0f5e1bf470e85d716522b446f88ab89c3b017c56c8abf1be22cc25b5c48701be034c02f806f16d62c7c564808506ce030c7148e929c2f03c424380df01a600140d4805f0d2a1a5c5748af31afe3afc5758ee105ae0af40428add15220b0c061803b1cbe0252708cad115723826041803902fa24fa6edc65f0ca601cc6ed86f71426036434b80d3017238160e8802d1bc30dd44fd4a138d2e037c34a80d30172074401682c1022e043437b8005035237842538a131bef07d456c8ad1166f) (ReplayFast.packedGroup 6 0x1fc5648b411532384c151419b80be1b9c37587bb0f5e1dac37e8b2d15a6357c5bd419580be2d0c56c8e09157d04ae00280b900be2b8c560898d15e603bc24c80c30dd61ebc3ae812b16c20f5c20d84f709fe15b4578418f800a02e402f86f715c6263457980ef0932030c37386eb0f761ebc368875d02562d8401783d707c22b9c01e81c0825700146e98af280eb12a458a40098d2a00d46bf8073000a02e402f8009016202fc0fc84a70ada2d8446984f707ae0f8437b8ae715c62ba456f803d051e36c403a400980e623ac34a80351afe023422c800501721a5c004896515d22c9c07786f703a20a3c08b877c801301cc01a88eb016a1a5404680b90d2e00240e8802f08de284c24e84a70c61002647580b508b2001402f8af315c62b7c735849901de0a3c1938a4d001209c205ac6951afe001405c805f09522c5c5b0802f07c226445738ae315d22b7c4c68ae1007a03bc14780750da21eec37387150186390c24585ad1e3a2bb201ac005035202d401a8ee3124e1bdc6fb80b5006a3b8c4938697011202e40e8811700e61b1437b80050352062c782812b00be063c6dd8ad115722cec01c817d0106065406184870dc63c8c5b88b751aae0f4421b419580be24a20c7c0b5006a3b8c4938697011202e40e8811700e61b1437b80050352062c782805f010a063c0618493092a12245c18a1f16f9063e00281a91dc60eb402f86e70f761b440c785d708d62ac20c7c6e70f761b4402f846b157d00d609580b500e6001405c86990d361a5c50b803501121bdc6f481d1022e063c0fa81eb03f22b2c56c8acf158612ac2b685691aae384c282821b0c7e2b4c2408ad50c4a36ac444418f80e602d40958a17006a1a5c04480b903a2045c36286f7031e2aec4b2418f816a285c039812b006a063c0ca8997092612542448af716f9065676282c3010a1a5c04480b903a2045c08686c50dee017c06186e70dd61eec3d786db0da21bf470e819503363cac5638aaf012205f454b807105b23ab20cdc08500be030c37587af0e321b9c3dd87370db60b0c00281a9051e0c94302871b04ea000c1168367012a2b1416c8a8e832b017c5658ab31be22c820c7c697011202e40e88117021a1bdc54f8db8806b001405c8af3124e2b8c5758ae915be021424a803503ea07e470f8ac0806b0a3c077808b000a06a402f86950d2e030c37386eb0f761ebc36887370e3200d456083670d9609bc302822b132500d614780ef0116001405c86950d2e00d40168115057e0b0455582c3019639d41928179031e06543128adb15de15dc576403580da022c002805f03360c640388add006a00f411a803307be2b9a0cdc0b900da017c0bc816f06be3ac4137412b816a01cc00281a902563b8c49386f70d8a062c6fb89270d2e022405c81d1022e1bdc7828419132a017c0cd83bd1c222cea1dec697011202e40e8810d0dee3c1420c80050352017c329865d010a0eb406186eb0f5e1bf41de856d0ad213dc28c85710c86056a1decf0500be021406186e70f761b4400281a90dee1a5c04480b903a2045c25084b90d8211cc2eb83d1154d066e4938697011202e40e88117021a1bdc20c8995000a06a402f819b010a030c37587af0dfa0eb41de85d7160e3ccc55f43bd80be2ac45b98b40875b2cdc56c419b80be2cec5688ab916ea020c0be84ff0c21062e5a48b330bae2d3a095c419016a01cc0028a1702561bdc0c581f911a6284c25c418b80e602d450b812b0d2e022405c81d1022e043401686530dee1b1420c865d03161f4405a8a1700e604ac04486f70d8a1a5c05c81d1005a043408b818b0832265402f83f101861bac3d786fd094602d40398a1702561bdc1f88697011202e40e8810d0d8a10644ca819b077a3b1416183ac87e3197432984190a3a196c2df808516ee2b445ba8e7109fe20b21d6c28f0832194c32d85bf00be37346e185af1cb60eb436543bd96923bf4565892b010a3a0a0cdc12b01121bdc362869701720744016810d022e062c20c899500be0fc478389251692020c1188e711d75062e34a869701be0b04711412b8832194c32d85bf132a001434c869b15e62bac56f85af025607ac0fc8adb1aae18fc1de8a1c825716bc042800515c60a3c077805f06c21b2a05ac12b162a066c0958073000a02e434b818b01121bdc0e886c5022e1bc4187843f016a07d40f581f911a62b2c5548ac9158615b428280391c262b545478dab1e2510fe039812b0336062c04486f701721b1434b81d1022e1bc4187810d11d6017c21f856d09ee144458f8ac7155e2ca4041817d02b61bfc3cf86ed0e0a030a288c12b017210fc2b684f70ad201cc0cd818b01121bdc362869703a2045c378830f021a006401688eb0d321a6c34a85110c321b24147877d0a0a134c2c185cf1c260b9c1328e77076223ca364cb491dfa2b2c0428e8309a612245a54511825602e421f856d09ee01cc0cd818b01121bdc362869703a2045c378830f021a23ac02f85ad0a220a3c3648e43010608c438e87390f061c043828ad106ce0582382c00508b606a2288c0731be910fe039812b0336062c04486f701721a5c0e88021005e144459385b5087d1446039812b0336062c04486f701721b1434b81d10042045c378830f021a00bc4758511051e1b243be843f0e0a2b4449f8ab88efb2b3c49f8ab6887f)) (q (ReplayFast.packedGroup 6 0x2d4c5ae8acd0b5e175c50440bf8ca600d432d85bf016e3c6432f801f06f61a5c1cd80bf16522b445bb8e7106ce276205fc0b7006a3c6432f8653003e0dec05f819b0942063a0cdc6530cba1f420c7c39b031e066c329865b0b7e069c0d4c363158d069e34a869706ce2b3c56c83ad1431066e34d869713a20656226847c831f001434a869714f229c459f8a8a816f00d478c8553167500d601a8aeb0556153c57840358612007c34a8035016e01b420c84ad0c42063c217856c831f1adc184869b00e6040c07080870902244c34b839b103d02de32f865306f60aac03980b702572d5405dc55516b502de32e86530556147435b86970736257405b8b2916ce2dd41b384ff13a502de32e86530a3a1a6c34b895d0aaa2cbc5b6836713a613f44e88b7f089611f2039c0050acd00d659d82ab1175007e03980351e32007c05b8e1f0832244c70f84191e3204ac2a980ba8257387c20c898e816f02dc034812b02fb35ac72c8df88257194c32d85bf016e040c034869502562d545918b5316ba16bc2eb88e91cb202d40ee412b8ca6196c2df8699073604ac5948b6716ee16bc3528a1d16ea15a42b6850702f7134c2c1412b8d3202fc2b4856d0a0e114c2c140bf873602fc2eb86a51e2902fe2aa8b82803f00d403980b7017e007c21580b7003e069c06680b90abe089a05fc073006a121c01c898d017e387c2508e490aa62d545948b6701622ddc06186eb0f5e1c646e28e96817f154c70d8b548173114c25840b7800a196c32986950d2e29e453f8a8315160e6c2eb85671c3e16fc50c8a80803f069c034801e806b00d413940b196e203d4581407796ae03d457e4075800a29d407a8a8480e701a401c898d000a29ec59d8b1f00c601cc5a1849500ee069c03a80b1018602dc0bd40b181622cea03ac00514f6069c59d8b43092a2c7c0318069007201d406182a7016f355c59e80eb1532012c7504077967601cc5a18495163e018c0028a7b0072263457c80770162030c07a8453167902d60d1807c81632d0c24a8b1f00c61bac3d7875d054e387c2b68b3909ee0f746f5842280ef2be459d8b43092a2c7c031803900ea030c07a8b3d09422c445a040759686125458f80630dd61ebc3ae8b110f9a0f746f5841c80e709cc59d8ae1095e22ea01cc03905f20bdc591403988ba2cd201ac0cd00130c2477940058d2e02e40048ded001202e434a8697007202346ea8009000a02e434b80351bfe2b8201ac075000a2b8c56f828f0d2a00e46bf8ae908b200d405f80b1017a002402f8073009239ac5268e428073002405c86950d2e01dc04481d1005a38b434b8077011202e40e88019005a1bdc03a8009000a06a40398049031602d47098df3086a39dc130834d0072175c1638aa080731a5c04480b903a204340048ea90dee01d401a80b115620ecc564803902fa1af205ac035000a06a474685d71d4501de00480b90d2e37fc00480b90d2e1a8c4934075806a02fc05880bd0012001405c865f0ca61a5c1838e0100ee0f2c1bb86f715be2b6c0f68af11c3e2ba41558049124e16bc35c4035801200d405a80750172383a05ac009017203b407880b716c61b1203ac035011a02e434a8697016a0744017846f01be01d205ac03500ee1a546bf8009000a017c32d865315be2ba4571828f05e202d402485bf093216bc71d87fd1d3901de0468009000a02e402f865f0ca61a5c1838e0107960d7c1bb86f715be2b6c148819900ee1b443dd87151da20bdc17f8ae1162e2bca01ac00901721a5c6f680090cbe194c01a80b70dee1b141bb8ec6816f03bc0768009000a26fc56d4035801202e432f86530d2e00d417683cb016e1bdc1bb40b7801202dc0028adf05e20bdc5718ae11c023b8416b812d15b62b7454882c3033200ec3778318806b00d40048005035201cc307804880e71a5c05c86a3001100d60048075061a00d40418085167500d600281a9006a00240398075061a0c540c5804900be030c37387bb0da20ecc2eb8f41165101d634b80b9078e0022039c03500120eac0028ae315d62b7c03984950e1501ce147800515d6021400480b900be1a5c0618e9d0dd6249c57087af062a1c6473683ca806b1d14004c0050172017c34a869700e600245728b450672022437b81d10d8a00b4017810d022e00d45aa8d7f08de2d4c06f8487095212742538b65058237945ae8b5b010607dc0cd80c2806b0014004833915ca1a5c04480b903a2045c55a817d021a008401680730d8a06a4042803516463b8c59a83af0bae2d74189809300ea07dc5ad84af162901d602f80750185024e24384910e522d4a03ac05f0dd61ebc37e882502b100d6042800500120ce45728697011202e40e88117156a05f403986c50f022d1473a86d30f7a1b7401a81e915fa384c0498a9c806b01cc0048b45000a0ce45728697011202e40e88117156a05f43628e750da21eec37c86e705e20214086805f0186056c243849309ee15b45ad400980e6001405c805f0d2a00d46bf800900d63b8c1d78075025602c405f81eb03f2129c2b6856916c2234c27b83d70dee2b8c5748af315b615cc20d8aed0eb23574596412b8d2a35fc0468459000a02e434b812b1b762ba40e8802f08de129c05d412b8d2a023405c805f0d2e063c09581d10d8a00bc086811708de121c24e84a712aa06540cd80c30106) (ReplayFast.packedGroup 6 0xc3c0ca401f8d36004c34a804101160c3c34b82bd058208d4175801f01f6008c07084af034f0f340d3401f8026060c009869500820c3c00f819581ba3a9200fc69b0d2a022c1878697057a0b0411a82eb0046001408484af01c203e400f418396a22d22020c6950082037406d8ea48083004c7a380130082060c1e68d57034d060e1e680131db5060622384828213069c2aa83d1161102de002801f803e29f2020c01300820f3459040418026010403180b7021212bc2b48571030606ac0c081948383122473f41958096021c080869b032a02a20c0c2310736018c47580810c9a197c32986990d2e0b0c152872706e61a4c3d783610e3206041c889de835712bc2b684f711d607c40408b33167a03dc0d54183895e15b427b855900c623ac34d869705ce12040e0839b03062d2c55182c712e1060e03181f1010212240f68a9b01ee030c0c186eb151e1ebc3da8e6483db122403181f1010203ac70341c1895e15b427b88eb03e202045998a99167a03a40d5c489018620843758b390f5e1ed2084c06311d607c40d588bb073608c42aa8b7b091202045a680f701861ba43de87070e4a0a94161829f02122af20d5c69b05ce120445d839b1e5e1a5c4b882c7034f15545a640b7802601044758699016e069c25781a98ad22a542b641a780c607c40408111073608c40d486e90f7a1c1c39282a50586069c76e41a983522d2c5828b7b01e63c020d4c489018603dc07a8afa834f012c07c808700ce194c34d865d1cba02a40ee847d022a068c225843b1c3102de009869b0902077c05b8111955a2cca020c8eb03e202040028a79150a29ec53e806301ee12241cd823101861ba43de87070e4a0a9416182c714da010414f8a6f021304440e14041800a007e1e88a7480271a5434b801f019e036c0f2801315ca2bac56f808500c60bf40848f1915e63b8416b82bd092a2b7454882c300823bac07386a50da9042618b8e028027004c002855308862a0a05fc0e71cc102e62eb8ece816f0e6c34b88d0806b1a5c4e840138102007c0f280dd1c9209cc4ca8a17006a2d545918b5d16a616f41ee85af016e2b3408980b90bae2cd40848ee11626010400986bb0f7a1ba43ad80c31c7a039c75940b9816e2b3432f865306f62c8c06e827316ba2d4c2d7865b0b7e1a5450440b782aa155441540358ca6007c06e82730cb616fc32f86970aa62ca45bb8e71006a0dec5688367012b0ec44ec4035841639ea00fc005012a29cc221801f01161a5c34a83030582008c002809514e6040c070803515e62b7c57282d70cbe196c329869b0b7e2ba42d780b706f62b041b389e709021a942508af0816f194c01a865b0b7e02545798adf15ca1a5c00f869501160c0c160802305ae197c34d81ab03820dcc2408361034d0256002809514fe110c00f829d012a04247708b1300822c8c03180351d922d745aa8081142e1a5c34a808b06060b041158b5307ba16bc05b8acd022607bc00986bb0f7a1ba43ad80c31c7a03ac073872316b502de591803516ba2d4c2d786530cb616fc0028a7f003e1a5c34a808b06060b04016802305ae197c34d80bf06e607040b784810346078446c4095810200d434b801f0d2a022c18182c100460af416182d71dc207c404a80b90886001405b8a828173042c24f80e0816f0014545849514f2018c05b409583e2020401a8697003e1a5404583030582008c16b865f0cb6194c34d85bf03da0dec05c81c1090202545948ad116ee39c41b389e6812b1a6c16b848101160c0c34a8697057a0b0c16086530cb616fc724822b053a02540d381a906ce2a3c1dc8a10834f1a544f3860b13d102560408ad916fa208c3068b6f0226025205cc697003e1a5404583030582008c77082d7057a0b0c01a808103e2069c08180b901c1069e4ca8e49016e07040d341ed8ca600d44ca8e490d2e007c34a808b06060b040168023057a0b0c16b8ee10cbe1a6c0d581c1090202dc08180e106e605bc0bb81a30abe078446b41c18216128407041ab806a1a5c00f869501160c0c16080bf034f0014545818f8d4a2a2201ac697003e1a54045830305820b5c002865f0ca61a6c32e86b70902063c25784ad006a2bc45748ae514e62b7c05f837b158214741b384ff13c500d600f818f095a12bc01a812a831f1a5c34a808b06060b0401182a90c3900d604080350d6e1a5400f808b06061a5c15e82c305820b5c770829d1c920aac59280b7017e063c5948ad116ce2dc45508b7505fa0d9c08984ff01d63a0a0c7c2ab1c92020416b86b70d2e1a540458303058208ac15e82c31dc22574089855516f62db458d8aa5012b0f7402080eb012a004c35f86de817f00b4011865f0ca619741b9816f02ee06ac28940b7800a29e45428a7714da0bf402080eb1dd5007e32d86530d2a1a5c00f80351e3207c40f7877516aa2c8c59a8b5d159a387c2eb85bf16a616bc0df8a1a806b00d457282ab03f100d61558774803f263400f80351e3202dc05f818f000a110c53f418f8cbe194c1bd80390d2a1a5c1cd818f16522b445bb80630462044c1b389db0d4a182c5ba8277095615b438e84f70f061c040b0418f8cbe194c1bd8419031e066e1b081a8831f0e6c34a86971026276c2aa83ad0bae044c5c184d10ada13dc3ff8160817f02dc01a865f0ca6007c1bd865b0d2a16fc05f8b551646))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29fc05d810300ce2c8c0de83390dee197c329837b0112193434c86950d2e01f400682d706060b040168991039e081c0f181af0d2615fc1b28d43140900360028a7f0176019c081807d02f2021457e81bd067207a459186f70082197c329837b066e00e459a85d716ba0c2435b8b5700ee122406186eb0f5e1bf438c8365001a0562000c0030dee197c329837b002202ec0098a170206019c0de833700fa05e405b8ec505ae0c0c161833108a6188c00081a6816f000c37b865f0ca60dec0088013016e196c32f824500ce040c05d807d0dee022432d865d0886115422681b507da045c01940b78022040c0de83370dee02dc08884c9021102ee02680ba822300440de83370dee1a6c226847d021301d40d340b781121a5c19880b701b63b0a05dc0890d2e21f203ac3ad00ea00d205bc3310666036c16e81e31bd101d61b38b1f0bae2cc2022c36300690006042800080270c2400186f70cbe194c1bd80bb002100060df804108b639140fa80c300261b9c00087bb1dd61dac25b8aa2808301840318ac68027030c37386eb0f761ebc3b586fd096e05641b38b2a801b018c34a810d001a264413b80dd0dc100460de83370dee022400286950d2e29e45418a7514e20bf40f5836700222a2c2eb8a7b06060b040168991040e063a008c08500c6001434a869706121adc54280750912030c37587af0e32004413b822b04620b0453d401186120042001c0031d9a000c0098ee30eca3c62001c0450026000c05b8b451dc62cd45aa800514fe01ac32f86530d361a540be837501722d742eb804116260b94162829311f501065ae8699168a001453f810100d619343298695009e08cc03e82810b9201040d88b570d2618946a08a6a817301ac1898108816f001453f81011dc601ac32f86530d360c1405b812905d2012c6fc805186ea3cb41414045808a000c0098ee300d6197c32980b902fa0dd4028831300d6197c3298375021316dc14140b9808a00141e68a7c808b07c400180131dc62634035865f0ca61a6c08381091bca011408880b702520b0c174804b1bf201f40bc837513f608ac6da87270f5e1bf409580b915a23c9c0308e26825707c456c80611da904a608388ec822300142a98a82808b000c08380131dc601ac0028a7b016e2c3c088804b1bf201f45648179035a01840898f1b1c4e2ac437c804506a21eec37981288223004c00180051dc629ec05b8107060a1a6c7a141098eca004a05bc06b0cbe194c02787171bf20dd2020c00508a629fa001c04100063b5a020c0030306000c05b8453008102c6119826480a30f340c540418026000c34c80b71dc60104088839b00a20424035865f0ca604ac03e80b11b8212ac2c185630ad235ec21780db06ea0a0a095c699019203340d440b19dc61a64088810900d6194c32e807d1b82160c2b1851902d2062c05c83d31615014634d869700963964028848311a101060098003162a12bc0844003802600140208a7f04de01045aa80131dc62cd40018b5d0bae001453f86990d361a5422a844d0b0611f45144041802600142a98a8304de04ac2a98041000a2a0c009800316ee3b8c59d81f11bca0c144c681ab16e202c424780c303f209c2020c06100ca2b440208b6684e3040c18286e90f7a1c9413841f980d607e2138cf091b6909be31e81aa83f308ac2e4827e83db10bc28c41ab82060c1419840038256004c18286950d6e12bc00f861d0c42188c2d6800316aa024c5ab807703da2d4a001c013060a1a5409584af0c3a188c00f86b71dc626340f8800316762dc40588b6705f201942458ee8800707c400983050d2a04ac25786210b5a1874311801f0d6e3b8c4c68195020606ac19482c303f20be41cd826f000609c45828b0101d60f74549841d1bde1d6c57a87bd045e1c946da427185f20b0c35b801f03560c1434a86210b5a0c5c07a80e70c6609c41ee822f1b6a1cb43b1841c80070be416181ab03e2188c06186e70dd21eec3de876b0e4a36d4001822f1dd612dc138cb1905ba2a8a137c01f095e1a5c03080650f9e2b3c1058b0c83f306ac7718af9167a2ce407a81ed80ca0f744a8841c837f06fc58280eb152506fe07a80e7154506ae248848916d106560028a7b00ea2a1454082f9091201941ee8e4e8257065409541a7879e2c0a0cac1951e6e1a941e78b0a832b004c18280730177040c779401f895a1ca2009c01f00263b32020c20b1c3d007e00986990d36020400f8b5516462d1403182f1032a08440208b5d1d9202ec1008d570e4618fc07b8625034e3b9c0e041a796ba2c8c32d865303de2b3470f85bf16a616bc0df8a1c808308445918b4505e2018c0028a7f00ce020405d82010e46069c589804f008207bc6fc8acc8083084439180f70912070437386eb0f761ebc3b5875d008212ea0d3c4af0ada13dc07b848905e2018c040822d050e069c0f78acd1c3e2d4c1ee86350835069e143822d01ee122417880630d2a070438d86e70b5a1eec30c86210e6e188c18787ab0649065600f80131dad010624484af0d2a188c30e861901b616b42da856d16a613dc71f401f803e004c02081a71c720f3434c869b1aae18fc32f86530d2e2c841b983611d9e0ec40ca4035876200d20d3c0131e8e004c0d341958c0e27720c5c18b1d9d010600985530305007e0098041003e3d1a020c6950082) (ReplayFast.packedGroup 6 0x1bc6045830d01c1146e6bf851b0be20a8a308c0610c211bbe02e80328ddb164c34386668dd7080c08e81768dd3176c199c3ab053a06a2195c33301960caa373c34303511b8e05181e28dc30d8c60546df8b0a168219cc5b106721e1a36ec5490afd1b6e1da8d968dab04ec0e046d18c0e1aa2365c40303c91b2618683c88d8b17b435046c18cae363235fc59f0d7b0e8c3cb46bb8d5e1a8235cc3670f451ade3408d8c8d271ac46c6464d867a0ea2321c55b0aad18de12d82a88c6b0cf40e04633881e0732318c1690c471a2428e45e586761792310c68906e9184e20481e482f71acc0bd460d89ba09ba2f5c5591b4517a629c81ce8bcf103c0fc45e58d1205a41ba45dd85660ea22dec6070bb916ae35986a08aef1a240b4852b0a2d15ce338868e8ae3051c0e645678b1e1634019455d8c961a82288c21d042a0382283c13d04dd141629c857a89eb0acc15144f3856606a2278c23504e50e7e1cf879689df161c2ef44ed829209ba268c01904c112ee02b80a689730eec73e8b1c895b39bc3ad44698b220722074c0e908d10f7e074804307bd00f601e83b31ac21572251c04b014d124e2ff848288f3151c2be44738cce35c4019858d04d111be08b81fb03a60652236c26304ca0cfc0e0446b81d611a60218090886717bc21940758b3201d2233c33b0361042e085893088bf082c0b7445d8032378a22dc3c708a30f241a183a88897070413344478b2208aa220c52709ba36a221fc3d9075910ee30980e0886f04540bb407d841201a403e44338b1608aa211c63b0c6e1a82170c2e10d4110866b88264883f0c5430f441d87b20eca20dc209083304540b743e581fe11e4054404581f6029c022822487c70f941f1866687e304040d6804d1bc50de60b8868906e50dc61b8865906f10f7e03f8eea879704fc6ad43bd8d2e360a038c05f00e1070e04081c28773019420f43b380ca1072048c07f01210ebe042845e875b019420d427780ca1082031c06304ed0586030816082b701840ad415d80c205720afc06102bd05660308158812f01fc04b400380d2000a1d3c7b70f590e963db879087471edc3c543678f7e1cc21aec74f0e690d6e3c2877e86b31ea43cc43578f861e4a19cc7c30f1d0cde3c18712864f1e7c3bc43198f3e1cfa184c79f0e1d0be63de875285e71ef438842d78226018470a42c181f2012c6f142bf80d627ea15ec0671bf10aee3408da68573022c6c442ab811a119a055c087015502a604380a8855319bc1ad427d80d609f2153c08d08d10a96046846c85471a542f3428580d60a12140c06b050109fe035827e850701ac141428f81160b0213ac08b057109ce04582ba84e31a5c1d2426f8cda13ba115c6950bd505be034816e82eb01a40ba417780d205da053c087014d029604380a482e701a40b9417180d205c20fcc66b0b55079633684f483a319b427841cf8cda13b20e6c66d09e5072e34a85e883931a542f241c18cde0d620dfc66f06b906c63378356835f1a5c1d341a98d2e0e8a0d3c0891a89066e04481ca832b02240e4418f8112073a009c4590025062e3378d74830700145454181800a2a220bec005150d04ae0028a84825300145414111800a2a02086c00514f904260028a7a8187001453c40bb800a29d205bc00514e102d60028a6c8127001453f407d862a3ad203bc1fd00d206846ee40758b2e00ca028c6b50d41011623d8578808317fc172403f8bfe11f201cc06d0865007e146801e806b07bc1b2885e803f0a445d2401380021a5c1e18001060e3ada008c7470ed100360278d808007013405a40018002000c7a38b548007000c0de865f0ca61bdc1ba8337000202240028697010a004c0fd8e131bd207440e9802d0042003419c8a7f168a2a7455a8061020203a401f80111dc62cd42eb82c716ba0244189801f01261b7c070828516a61ebc25785ad0eba38f45ad4011801a2c8c0068001168a0a3400181bd06720d940028a7f002607ec709865f0ca61bdc1ba80111229003600186f70002004c0fd8e130cbe194c1ba8035001a00440224035879a2b2a009c0011dae00041e68eda80231a6c0c08480801b02140fd8de903a6384c37b800514fa29c47478a6d14de0bcc03081f5007e003404886dd0f7a1ba40e080c3150a124c6ab8a88801b001416182c71d8a29ea000c00100d6000c37b80890cbe194c34b800d03f63812006c001060a01ac00186f7000a197c329800d14fe040c028400d80020c14771806b00061bdc0de80890cbe194c34d869706ea073419b871713f60a0c174800d003600b42d686f501fa3a844c881cf036a0cc406e81e5014611442208623034e06f419b808508b600d41b186f701122b4c5618acf01ea12ec0328ef8801b00047718003000a2a0c53d800d0bae2a2a006c00514ea07ac04283051dc601ac37b80890d2a1a5c00f86b7032a16b4310880101ba00b40e840018006022434b800103f60744016800d0d2a1a5c441400d8006000408381bd0dee197c329837b066e00e40068b55166a175c0048b5c801b1a5c04481fb03a2043400c8021020e384c0de83370dee003403e81790336004422980410d36120403a8b3b16ee2b445b88aa1010607d40ac848f01d63882008c69b0d6e120401a400d800a1a6c53c8a8314e229ec1b385d7006a2a2c35b84808003000c0008b55000a)) (q (ReplayFast.packedGroup 6 0x238410d838b11292b7e1e481a895bb0e3456a4adb95aa0e345204ad986fa27b256bc08d01be0374230803307920d2c0d44ad5951626ea339c67315712b4e55c8dc915912b4610883d494e329c44e44acf84fa16fa4cbc58f132d25564ee8954959b1acc54d4ac5893a2b12565c3a30e992b2630586750d4d2b1e22d8d8a958b13341dd4451833611440d74ac389a611e235fc6bf15710e7e1cf85d895831a1c1bb4abf899a15ea55ec3ab0351244e15c891281570154055479987d21e6255ac031003a2ad255dc38512b52ae62c4860b0bb12ade6e586a8956b0fac1f08ab384c207e2558c055014d2a8e55189ba94fb0e3453e4aaf876a27b2550c37d14092846508838d15412ab654f88c4955703fc053459f8b3e35442b94aa9871a2592499c3891265240e1c88902954f134c2bd4aa58d2e0d0c3764aa386fa27da550c389129524464888381135111460cd8450953f0e2445c4a9d862a18fa238c471093a073c26f8b1c95371a5c3504a9988061f3a54bc44f0f9d2a560468d01039e09bc1f08137006513ae04683e109d600cc0e381e095272c7424e848492570234019814d12552a4600e841101422c742608484951f03741e4482b8c0e156c4154571882215c2546c0df16392a2e1c88904951300b44bc4a7b880a1f3a012c02514f52a1e33486b10d412a162718032950705a44764a818cf20ed43544a7f937629f61c2899c94f7036458e4a79872621b253bc6810a2516c614485b0931f1394019435986b20eac4c74a758406047608e819a94e70e144d14a71870a267a537c385134d29b6254861c8f3f1e7c58e4a438c12172c5214a4d8f2a287e3d18626943b19d430486a6850f1b7c31482870b61286e1c4837d12412866303860b14b92736303860b1399279e2ad89e6942f139433345df8bbe167a509c11506ed284648383911391188e272816b0c452826211848493f7132424249e986fa27ca4f3c3b5197d278e07b8ee893bb0e241c6895693b70e4448446bb8cd21aea4ecc01d04cd274e359858092ab25544e749d1917606e235ec37d1039177e35e85de937f181c4154997846a07e24cac4c70a8a15ea4c9c6071a9126461ac898f8f921aa2209c41304bb09740fc498d8c121c42339c39f0ce525c611d830b051d25961c289a492bb21c41c2886292ab0e444864035852200d23fec4970ff9254629581288f270e4c3c947858cda1e1236ec21b0db908b601d822c8c87136c3214821840e2082002c0051add24fe34b818f005e1a546f380dd163a08140004931867a06a2411c20710451f0e29487c28a5f1ac429741a7840e069a495c3e1039924a634f8504924f129c1dd4925849e0b42489c34306e514ee29d8d8c91f719dc35348f58a4e073a479c6070c5123b629a851491d7092c36f48e9860a0a0a390c7890e412366119828091a719941bb48d1867a09c245ec3d9077122ee0ba8437037508c6106856880c708c40314197832e2e1a379c103066100de01b86f28a17142c45e48898eba18a2251c0f90945220e11a826490fb199c1f1882d8b2a00ca415c67111ea1a9a412c21b0a22157c0b842b984760ae2379c0e50de601c2411c12512f103b60cc80ed00e120862538568903f17c42cb84650391186e10483c88c33186406f861a8673161436f86090671204e182827e90032e2c0c48bdc8fff148452047fd8102019427c81f31caa10fa3f5c1d5014d1f8e29e82208fc307dc27f815a848719840e641298d12090a009c0130251001e3af8e4d1aee394c003815a8fa3198432a8518817f0bd404080be8c67137431947cf8bfe028c242454b8a960e043e947cd8d061ee201ec3d900791f0e34087be8f830c8440d47bf80da01a426e85188f7b06345c647bb85aa0ca23dcc06b00d20cec1bb47b785222ea23dac28f068609c23d7c01d004a00ac0188d0103a11eb623a83e105551eae11f827c82c307bc08981608f5303ec0ea80a48f3f138c3ccc3eb0ccd018e17b80628f270e3c1c589108def14b42bd86f71a951e460ef81e3022e25e21bdc17106f51e3e0348171004e03823c5c06b04fe00a407046738ce61a3a3c2c4dd0f071a2433347818a7e36a23bfc5870b3d1df60ff86f08ef31a2428947758c0e161c35f85d88ed7181c2d185870f0e0d5c2ec47698c0a16242ec476587fa10340194447811a022c223475d87461e923acc087011617f412d82e88ea7150c6c6474f8bae32ea3a3c54b1b191d1629986b68e8715146c6452f8a5e1ada39fc4c70b051ce634281ec8e6f149430647358e6a092412787f88e6b1f9c125880c8b43161c2d0472d810e022c0448bbb188e0b1c6244727806e01c229bc72d0e4e009c067816f02ee1f8c29b86b70d621f82398c3590e851cb61c283910fd51ca633786a08e4f021c044872500ee0782392c0870112077a391c0870112078238ec30b047609fa38dc30505151c6602b80a8848705a426e81cf08721462120c2410486199a38bc69d0d320d2438ac66704860ea2145c23304fd08b6145822d04a11c4e10283a103291c4633a86a88e1f0c0c16a823504e91c2e01786ed1a02053a383c1010e0b013c6f147018f821ec237fc42700651bde03486f689db149426e84ec8b47161c2d146fd8de2038404483a88df318a436687b88def01b428a46f58bae0eba0e1c1ef0226070a379cea70121) (ReplayFast.packedGroup 6 0x23ea1adc607145a0d4c513855b144e19dc35387c90d9a0d6c4b945519b0e17ec24186470966049c2e086070aa2075c31985570b8619dc52a46478b8a18622e1c63308a236122a8c5c31a72154463845c38a9e154c63e45c194ca0d4c2e18a530c32286452e855b15a6154c63e81d70aaf1a440f242cf86a20094530838d14c610244c382cf14510d4e26e8529039d0b3e18f85fb1b0e120c2e184b3011e296c304862b0f461e841b38d47059e2634540829d07561b9c5004351804a0d441a944d9871a2a821a9c6970bea1aec2ab43518cd61a5c2118d86804b023401284a7104215a4134c0db041a362a012c34d0049049e33585fb1535014633586970bf60142012c269004a35fc34b8459024e25cc33585fb0d421ad426085c313022b744c241279afe1a5c22c84d90b821304093835115720df41a94351876a191a093c1271afe130422c83eb07560efc53683510716170c3038ab9149e22742ad813d17dd1aa630386770d51049e09386bf027a1c5e1be838b10ed1afe22c837d13ca18cc323c5c313f22b744ff43538b8627fa093c3430d06049c3ce834308b20eac2e186bf0e7a0d4c32386450c0e2ada277c54309dd1afe3cb85df0ed204f41c5889c824f1a0c1a1879d063e11641d585c3024e0f543a587490f2a351c339c6070bb219043544127824e0c7c10881dd03c606f404782d30e5e1dec1ab87690322190c44e8d8f149d177e18f87330e9a0b34169829d011e06a40f183ab15a1170633586b50d4217ec2abc38d145913663358a2b0bf62a6c35a85c314ba2b4c2ad84c114a509a61348a3c87d70d0c341879c86b70c7c31442858d2e00cc1a4887c84d328a420188e3004a0e341428a5714c617046bf835b14a2156c0e68987049e15c409b813d113e155c58e803107d609a456d8a0102e613622abc0df019a12a42ab45c1804a0e3453184df09ba2c7452880df019a12a42ad8557930e2984197831f19f218242e58a5a898313741ad42858ba2298a06ec053014900960468ad50cda009414286b3158a2bd427589d30af60eec152853d01be0374018802f003a0fa41f0892b04e607340e98ac6850b0d644e284c1054a0fac1f48031077612a46bf835915aa0e3406e80df14c60d6c2e38adb14a2296c1e48a01050a279a260c359138a2b541ac84c113b913be09e81e489d717e454d44d982ae301a260c66d0bee2b921acc5d306b10936127824d11ed0d6e2948a7686b32b543368697011a00941ac86b3158a274c2bd853d15ea0eec15280df01ba00c4017801d07d20f8457b892a86b30d64516835913922b542e0835b09b2137c58e84c1153113662e0835b014617dc56a8a9106b2009426487cf07c213ac58e8349055e037c06e81a90792028c2fb8a91004a19b434b8459068613243e784eb055e18ec339435b8b822b542fb8359004a023422c85df09b2199426f84dd163a037c06e84c115f6340438b86bf0792362c0d481bd053a13bc3cd835b08a2155a35fc4df163a12a433286571afe116430b879d07561afa3cec91303511c5e1ac85cf14b119ce55e86be8bbf2a842fb866d0d2e0d0c56b84c90bbe18ec52c84590ce60fbc35f83ab03520a7427787970746168c127898a8d7f2ae452f467388b20734242808f03ae0ea414e84ef0f3a0d74492898a8c771a1c2ca86668bbf17dc2078a8d039a12140eb83a88b830d64472449d80a603f405244518ab629521acc359054a0f841f480310776127406e80df15aa19b434b808d0fc60e341ac82a507c20fa400e8031004a2b5422c88c3152a073428f813d0ce617242284475870a0e4c4314451872621aa1accad506b200b40188b1d01be03742608475055e2a64228447586b22b541c68af515f200c458e84a90982037406f8349003617dc0128d7f0cda023422c8475138217041f7863b13862bac2c3829d0bbd18ee2c386be8b8319b454d8031163a12a406e80df069235fc24285c10cae198431d89c30b7e185c15c8ade8c77023422c86731572147c1d581e503ae362a30bc6610cae2bca2e0c031163a037406f808d08b2073c0e6851f03ae19cc6c5871707921a1c4e14475869217dc22c840f0b822a340d483ab1572270a1accad50bee00941ac8a9115f2028c27589fa86b32b541c68af515f218ec2fb8025011a27042648afd15ae13243388587004a11642b88a950a3e19cc539835908ea13aa1acc5710bee00946bf808d08b212140e6813703ae00cc1f58acf0c06185c2ec83591b152b3e55a86590b7e2b3c15c8311035d2b5e2fb8025011a0d0c2648ab5038e2b5c57ecd0115f7027c208848495af02342b8803307c212140eb81cc956b0ea4138830d04e518ee2fb8025081e18ec55a8a8d15f6121458e8343013e2b5a57dc5f7081e18ec55a8a8d090a2c741d4809f038e35ca57ccad5071a2bd44614a8f81be2a3a3f1c6b313a61f8c57bc1cd03a61a842fc8273158d2bd62fb866d15992a3655a8a8d132d2bae2ca8aeb0352195c1e48af384f216fa275c4eb15292bae34b802d069221f40d4868707911f8e06e87e295d31a1433347e38d66033424e89d30fc615ea573c68710f92b963578a9a95c717d455a4ae1871a26da55cc60b157237243884ad58ba62b5256ec55b15a52b6e334869706861a0c3334997932e09ca31dc5f50cd618ec54d4ad595b62b1456a8add13a6))) (q (q (ReplayFast.packedGroup 6 0x1ac42a286a70436224c0ab8d9d13e90cce30386410a9e0cca197c6070d2e23d410ec6b10a8a131c4ca86a7043a08042b684a7095e121c69b8d3d0aa603dc63d84b503aa1db45eb831f1cde025a10ec6b10a8a26543538201043a15b406f84af065e33da354c56d097e160a353c6b10a8a1cfa348c0cd0ad91a3e35885491b191a0634185018d621d0a1d3c0250d2e0e9c54344d9899e12fc0704051846a3662012c0510686009426c805106860cf40128a7080a3140402846798d0a199c294c59310590146012852900a228b41c5887d11450dee2ab81a904e20ae40e2837a86cf181c18f83670d4d14a62948501871a014602886790a020e4c433887d135519f631d803280a3014433cc79d0a0119ce1ff81cc8a03009433989c882af19dc0ab86db0eee1402339c0510a51192614e879511c918ce12583c488eb363c23a45a78c66169a321c39310b518ae3448da48c4f138c37645718c0e19e46e485da8a53009452044ef871a2aea273c38507261b5443a43358daa0cd21f5c38d12bd0f163478d510b410d462fb8a9a866b0e141c18894804b009419a8351068628e4028835793820e244a14351866a00944fe8335004a0d446c9838311350d461be89c0866b0cd41a889c50712251a1a8c33d00a228f419ac3eb078a0cd451089730a5213741378147026e0d4c1f78d8f0dce1f0c33486971356093c2d1871707161e1c1a18ae71a8e0d5c1a8889c87d70f1419a8d9514410f161f58335078a25844bb8d8f071621721e2c3eb0d2e23d419a83c5138e28fc6c78642878b0fac34b88f5066a1a042c38669078a363c26e852906a61f0c373857104de0fbc1ff8137113e075c14281c514321ba40b78d9d0d3e1dfc3c3878906ae1e8c2ec862708b212cc24043c58c0e26d412783c487d70cd46c9869711ea0fac450838f12910fae6ca833d0362091c30383c5926a0d3e19088890b410cd633e8335069e0fac1d589ab144225cc513824f0cee156c35587c50f12168c1f784ef0716221a1a7c67d066a262c4d543358cfa161c34b88f5078a0cd41a183eb075618ac27389810cee136c2ad86ab0f8a1e24324834f0b41139e12784e714a619dc2ad86ab0f8a1e242d183ef09de190e1c588a089cf093c18f860706ce1ab42a7855b09ce1daa315c961137a271c2ad831f0ce5155e016869089cf0fbc2778796866b1a5c47a858709ce25844c0898912da181c26d8a81066a1f1a273c987063e181c273824f06ce2a042ab89f886cf161c3e287c90f120d9c3ca86cd0b460b4c2ec888f0c55139e4cf87a715010f1633e8977078a0d0c4ae43c58cfa1a5c47a866912ba1a0c1f584e7075606f451989b5147e1aa42ad824f063e181c3e286410f120d9c1e2862b0b460b4c447864292271f143c485a08d5328cc3548a3e8f2f0e2c44b467d867a0144510833d00a21e5c33e89768f2f0cf46c98669004a1a0c1f583c109ce06c40e081c700b224da33ec69711ea1e5c0e2891312620a745578a330ab619f2489c69711ea158c1e48315060e28cc51f855b1225262e1be89e4930f280c1be89c692bb2b644da467d947e181c4ae43a78ba6180219ac3350cfa0e9a4c2c609196525764728dc90d5924de0b880b106ed227e340866909ba0d4c3e18147113e1c52447c08f07de1164447492b827a24962a1826e9227181c18f8cf891f7264447248f787160df41c4884491eb17dc35d48e58b0e176a168c24f05a2238c2d047158d2e1c5455a48e386ba1e3244fc3ff0c8d1d763ae862c911f12cc23f487d88060b3a43bc86507062672415c4a70ac912f625e8f0a8f43091c0c5479b926e0e3c44744e78d2e2ad41d4802d0062139c12046e98a2e146425585688847138c6a9412787062462012c5cf004a049c211868d0d69108e3748423138a298c6c9889f071e251a211c5c50ba2108c4c58a5f067a182c2e7894b14ca0c7431487a30f361e82410c4e30ccd1f8e0eb82a88f3b0e4449a479b8f2a351c1a84797867a0ef40c546e9869a1ba23bdcac914891b261d486c904e11ba62e884228ce7181c31486418f461e843ca8d470d4e1ab432086e88b7b101423e43338f461e843ca8d470b7a0ccc33946798c0e19e435342a7894e0a9a211c423004b00945104273846a09ca3b4c40103f11d361c2839112011d2e6bf85128d7f0d240d44423824e1ad420284228b130e2442b44a18c662572211c5fb0cd61a5c2508a090846021c04f847d15c61afc1d4866306921622250c5fb004a07143a585691042128423e474b8bf619ac34b8ad5084611f2134c0cf04d11d260118245056a038239ec06900ce06da399c08900522ad235fc99701ae0ad435f4025881200922d3c871070626a22a8c33d00a305240e040258ba215442d38025029201444d545a783ca0734332851f0b9e009433586970d6a169c350472f83fe07722d3c5a705521cba028c5cf00a11cbe4de89c5139220ac4e3472584e206bc04586468dcf031406782270e491afe32380330d23071c55a464786920d2c01942198432078c07c81b28c670e341be838b1101078609e81e1156a364400d80a88beb0e342e1c37d0712248a2e0ca93090509ce18182728b1317d45594025881200942b1855189ba23d21adc0611c6d0d462c4860b0dd21c42167c13d0a820792012c409059e0e341a880250aa20d6c51545578ab6) (ReplayFast.packedGroup 6 0x160c2be869f0389027e0a3851f004a027c35985f7099a0d442c1857b0ca2085436481d5038b120425c84611ad9027e0a381c5013e1544012851f0942086204fc1c5059a13bc16681c5028e2aa4012809f0436131c23c8559065e1a341bf8a7e813f136c012851f04d2131c16886650cb20d2c0f0855300da35fc2138647013e0a12168c557004a0b4443a837d10c90b46168835d0af90b4610a86c902de0754168835d8ab20e1c197c9f5133a093c338836685a315ec28a869f1afe1202166c1c5067a139a134c269071a26ca134c521071a21920e2c147038a09a428f8025066a2a8a134c1470a3e009434b8a870d6209a416686570cb209bc0e7871908ed0b36012851f0d2509a6134897b004a14bc2c380250d62140435389950cb208542ac856d01be0f240d4829d12fa15c44b54269828e147c23980250a5e071426d80250d6219a426385010d4e265432c867f043608542ac826903aa15b406f84a7079211fc0d483ef053a21dc12785a30f0e1e346a3835d059a1dea152c6eb036507162a8833d028e147c01284c7074e0712142c40708fd071619e8025050a160c2be869f065e1b242b680df094e07143f18480850b0cf401282150e321b2415481d5038a037c2b6857b0d3e12e424041c58792055e2788930828f055c0a381c50cca0d0c3bb826f027a0b420f0c51908be144a0e2c147071a055c336802506f61acc1a881470a9e1dac0f08285038a15cc3d987b10f12351c15281d303ca0fbc3bf89ac854b00940e282150d6609c455a83ab077e008c26b85eb0af50a1633680250e6e137415241e188ea19b401286b306a20a1410c802504360782142c28500490dee1bd838d028d12866c7813d04361f0c37581dc86f71ddc0a3854f02ae128423989ad0b0e0dec25f81e486f7161c09e837b09ba073c25fc3ef0b3d0dee23989af0ae61ecc3c4877f07de073c32b86db06f511ce01283358806131c6d481e509be0cd434f848508fa076423944a1828e153c4b281470a9e190453744739ada15f219ac5830af607646b6847e85a3153c10c42858a7a086634683930941051e2a78157004a1ddc0a386b30432199432c83430e2e09ba10cc1570cda00940a3877704321cdc26e8285054b1a2439f8714850b153c0ab81470432174c2d3421982ae19b401281470d660d443bb854f038a086c10c8797136108660128777028e055c359879d004a1acc0e28d9d0e31071601286b30afe160c19784c50ad9051e3bb854f02ae19b40128697097e08641a187330aae0cd439b84dd0d121e140a381cf0e2a1efc1f182850b3607140e981d708e6186412081a9077e0b4415284d91332273c5358a67049e261226cc6330d590b4626c82d0866b12fc19a8a2f02ae08641a18335097e153c3bb863309d207941f785a3074625d42ef8a3089d3153c25f833502ae26c409e8796866b055c43e81570eee1b2c3d3802502ae08643bb85c1038a075c19a84e91b5117061a1855704e20ea41e082b902e21d0a274c4df09d2170219ac69f0d520cd23d3c02502ae08641a185570eee08540b886cb0686074c1d482b90e870ddc32b8da88e3308540e986c88433055c2a78777097e1d0a0f0c13d03c207940f186eb04321c623a1c7430b4f363c2d347438f4e1d0c37585a70f8704f40da47438e8607723d3c0250436169a25fc777004a1ac437e80250d621ddc6ce84be8f3f00943588d9c8c030fc422b44bf804a1a5c54386010d621ddc0ab866d04d212fc39b835303a611de23b8582897f00940ab86b10d2e2a1c3bb86010cda09a419a81c50ada12fc2c181d30f3b1b0413747978716222a3cac79310e11dde0ab876b8a72009223dc0cb01920f22134c0250d2e1b24134821508f51d0e09e85a68e7f074c0bd4717827a36342d34335866a074c2bf46fd8cb23632356cca51962175c659463392ea093c4d844d7898a135c37e454f8aa2055a19ac1e508ee15ea0abc157066a0cf41a18a7c866b055c19a8ae1070a1ab219ac33502ae153c1f58157071a055c338863312091be61e086fc8a9f00942738da10d6619bc1a8839311090cd60ab83350c92055c19a854f15c11b6e1d589928c930e344dc4335866a055a2a7c5730f661e542c389bf0c0e153c2ec46418c0e35242b983ab0f6619240d44335866a1904356c9f3073f36841c98890866b161c19a897d137e181c2b9854f073d0cd619a8da10d3a0c7c30386f90ae50cd63468333066a27d2199c31f066623ca34ec39311251906346833488f711ec0ef43598a8e05ea0abc15706b20d0c19e8aa288f71a8423d85808aa7005c0a8872289b727a44db4359804a1964280415782ae136c1ac8a2489b7055c1d3c35904390c5e3c48a1e85a315f42c1855f0d3e1a743cf8480843b0094263897f1492009434b83a7062e292c35985f70b061ca44dd821d011e0754168431792fe2924303831712790e9e296802486b314bc012431784960d3a0abc157074e28920abc157062d0cbe0e28268862f29240128697065e1acc2fb8729043a1acc34b85f70e52133404786b312fe26ec12782d1038a07544e9856d095e18fc18b85a111c60b4a168c3a9053a0b42197ca3712fe292c33b855b06ce091c12781b1137508762fb84cd09020d6425384b882af1a5c01288f502ae291c521821c82af00941978697004a23d451a84db0ab6)) (q (ReplayFast.packedGroup 6 0x185e0c381e909fa001a20ec48b08390eb62c581f886030d1430b863a851f123c1808e52800f001c1d6424184820a3a038c0ef00e1225e381876304ed224e6bc815e911f13fc13b432d85aa0cb2443c62513c521de2468ee88ddf0f8c37747a78ec610fa253c4a70f4d026604c81e290eb06c46cf887380b2053a438c3b50762275a04ac3b501291ef63de8b97031230023dec19f0f79063e418818e90cb0efc310485d82da145e344851690b719ac337823304cd1db60f484fd02bd105e02e8416875f35a42eb876d0ade0eba308c05b02a5003e3088007001e0eb2418c3a9040a06a2416c2170af920961d883b513a9048e091819490431374574435984360d62391c1490e45205e1c687e6901717ec40548118a7205ea405c40f0b4d200629c86128feb005c01482668fc71a3416847cd82e20dd23bac0d1019e1dd23e3c807071220423e2cb9b0bae2e823bac4ef078d193604580890c99090e20782430bcd10ce242848107de11643ba441581160234219425d8bfa105412e47c385d203f405347bf8b1e09542f347b9831618d402c82b6885710ac28c415d821e0572126c6690cde051a125c9071382092c4b04249849a260c1248942823b047436446f78abe1bda3d9c38913951b4648986d08f6317cc2c882a2856f0acc15b82648f5716fc3d583690ccd1eae18887aa8f4f0fa458e479f849e00ca090c66d06e60ddc10481210f0a05c23cec33f03611d7620781ce88e711cc01945a58eba1692138c20704e107ce0f781e703e6300a3cbc4dd0d1205a428c461d8a7a079207cc04b01f115de26e8576895f1cdc292839b80b6073a1bdc4af0c390a76266847c837b195c1bd41af853a06f41cd81af142901c601d80708c3b0c5430e4295830a06640ce8b9083d707ac5fa4071852a01c21eec3dd09220eca3cac53904dd1e4e27e8d0a8f231ac42c1420b841635523c6c0f504250c2e11d830b04f91e0e08a87cb02dd1dee36d804f0196378a3bbc4a507ce00e2153c3e1054d1a762f7869c8ed704540b9474d841205d23a5c685085e16fa3a1c16903711cfe1f2803302620702282c4d30d661412288c33b0a221312399c1430a820742395c1491b3d04b6337812c8e4b182444486de8e3334040e74717875609b41b94715931a39a436f470b8a8e0d9a2ecca4d0bb11c266b6874a8e03017416446ed83f6065236ec0f716591b6e119827c8d5b125c21f46a9891613f421f451b87ce35fc28d859100711a9e045830b01c11a762c582a28d271d7c6bb815a8d2301b40358069184e30242d78c1e8cef054c0db464b80d601a4331865506ed190e32187f48c931a1c3dc42878b0a1f143e387c90f120e94366828689eb17cc27a464387220e241c0883110161f3440b46419b3e099a19cc6750671124e0518492882717fc20945e78bf6179a319c6b10db917ae341868e8bbf00c438545c380c236fa003c061000d170629e826e8ae71c042b945a7810e02342414473877e11ca0b0c1c309fe1c244a0816081f303e4054435d86ba337c1e98c8c8b470ec4439459f841a0f1a2cdc723027a1b9a2c4c34712f115c601981c70e49155e27183ec8aa70d0c315432f8d122082168c32f071a0b4223ac25f08e915460e9854f91a207fc3644521926626c228ec2610a2308cc315412d86761bb205ac10d025a02d2284c685142d13be044808b07510b2e5e08ca7058e328a13aca8904e90b2604684ee84e3083413842c5858a33245e682c919510b1628482c505962f22284cbc3058e329221ac3b5076225a2194c0c501a20ca2096c12d086a0b1c08445039002064c0bf8b9089e308144bc44d1805a1342277c3e1006513a6186828e89cf2d8400044db8cca070226cc37706e608240b844238cd612e433584730845135e0648690898b05a43158621097f0c4413f44b986761e0a01ac18900690de61bc837088eb354c1f2847489430ed4395447f871a2a2a23bccdf195a0b14665412186ee04843334475826a0702239c689142d118609a803287cb0cfc1a08032877f0d141df421d80d6035c10e405780ae0f9222fc20b03710fae28485030ccd0efe1a38032874f0c4c13f41d783aa075c0dd41379a0200cc09b826e873f028c240438782d20dc21bfc13b037d0dee332837286cf086c2be435d879a0f3c64343518ab628ca1a5c55b112d0cce19983cd07a6323a199cce1079e3222197c7950f261622168c7930722210a166c2cd07020e0c42b42cd91020e3c49142b987260e141c88844856b24f41c489ba850b0ed41d889de84d323dc48083831085093e08c811b0ccd076e11381da843b01a406a83c706e1086628880e101321e4210ac56102da14720a3c09f028d07861c089a6828f170c488409f871a1d32011c1470a3e009404f83430e66155c0f086b30bee13341a885830af6192c10a81c503aa0ea455a82b9056a008c412837683c3051c28f8025066a027c10c81e1073e2b8210cc09f03c208641f58da10c85086610e82190c9108766d0869d04330d0c19941e1828e027c0f086890a3e0d0c0128693043907860a3809f03c2093c10c8ae11491093e0a3809f03c20d0c12783eb06661922127c147013e093c4bf851f0f3d093e04f8147043229240f089bb149628dc12786770ab60d9a10cc1470a3e1e7c04f41e18686147c01284c7036207041de81d303ae) (ReplayFast.packedGroup 6 0x6bc11281b48b0307b4271898e8a6f159461a8c19132a30ea0d7c23304fa03446db804f0b8a099c1858daf023e16dc2d985cb012e172422a844308a6113403381b5135e086c39f866507da07b429b8589035e155e6108c0f132a309a0d7c3cd17e630346a181ae8a6f30941e68c18823f08cc02785c504ce02c42db85b30b96025c221844d00ce068c320844b061609f429b811f07ca1ec406d80df02ee155c1b5897d0775139e2738a070722246a273c385070225321b5c36b07020e44467436b915e0e1445c4097809e216c119800d0ef6378c16080c501960a2c343809706d617142d980b1089604944c486270f3d025e0278de301960a2c2e58096825b0fa409641258d363b8c1734099805e049427340978ef6013c6f180cb05161a1c08280e3019a032406282c1001a1c1c42d823300ce221422a84430b8a16cc2db80b104ce0b0c19d89b906ea045c75487ab006634042ed802b07d225f404c82e70d3e26fc2b68581012d22160278de301960a2c2db877b009e378c065828b0d0e0b04006870710b608cc03385c504ce0cec6cf8375015e26f40ef802a812f025c4428c33135a09aa442c7ff110926fe5d983d3176926f63bd804f1bc6032c1458687018a216c11985b30f3d26e62e2844a936f17fc41541f382aa07a40f981f7188526ce1e98c969317262c0ac42139906315c1098bca8f1b1c0c4a087630e1a0ecc3c68b0093630b5c0af8aef09f62bc24d7c04f07e2112a4d6c48b091e122469149a58c2e33b24cec56d08f1112e119844a933330541e68c20932f0e4441e431f92b20c7c47f49958c4a28fa4c9c48f1659264624c8896931713f444b4989834604543e5817081db0a5c076489b8d5e1ada2bdc583040215ea300c89b000105ee0bd84d30c01162e2c5822a8953140c25484f4930f17cc2cc82b1054507ae30b8c5a83cf079c0f781e903ea30fa0f3c1eb03ce07c45fe41eb83d62fc24c2c985180a079c5fc498583de07a46224983831205fc5c4490397b6064c5c747498e9212b6256846a8f3f019c026879e91eb18d46cf83c2910f123c44346478786191c36446cb8eba19842f344e58a821b2a179c51f0369046629a8169036a240c01684e5023207b4262425185e6094242ec56110b919de1e383071539008634488f4802b005401080670ced240e0b481b50e8601340a948f58a32223e479831111a521a606883bf10d121be62d862518f521a63448dcf10c91c9e0728726904313740e747119a8e1c423d9c38d13b51eb63d9894c8f2f1e5c42a838b121d1e5e1c4838f10dd1e0e1c689028edb297c5648a628ca31944484838b109d19461c7838910d1090632c86510cbe1994120413382660504019421383ce084a0f6c68503d9125e24b888e8c2f03d430b4187830e1db236ec66d1041146e24786dc894b129428d40238b3a008a19ac5390669135626a88f48203019c0804749891610fa028c2d900a102d66f980b4853b17dc14e46c383461e0a356c52b0f2d13e627c86ac8d4f01ac35345df83b21eb2257c4dd095d080e10186c2805700ac2ef44bb86921d2225cc66f097108563448214859b0ae416640fb81f612ea3f5c0fb0fd5260602c8d9a8427039c10944f1850209fc1af82ed0b8509d62c1869f08f902661d080c9019613c413a81170131234e32b88d28b7b17ec26385bc92ff1acc55f497d88a611343e7497b86220a0a309c13d0a82184a436c86d1389091613c8244850f18241438a1c92ab05c42f58176825314f4094490d827a06ea283c53d0a0d21b643686b112a921b643689cf121a29e2436c54510d9144e217868509ba144a436c90d10da0e4c4e783831b1a1a0c4d2490d921a0e044d285eb12a925d62ff8a9a92e719b42d54889911229a43058a6a9113181c3048a6686db08241b684188eff1cfc09f8d9e862f0c74444430f8c0e0c5c3bf422b84560724187861e844f041c113496d86ea0ddc188823e8dfb1bf40d844238676108a4b5c51108cd25a62f88a9a875b17bc1d6451d82d236b449983bf0a39259648887799b3e119c09f80b08d8324ac2a186c08dff13542c145178a2e1de40b586fe8deb125437a4961803600b40a74731828a04d4294410182021df22edc11b1509127e2af857d093e14521cec5db0e620e7233ec33b025a19f215dc6af0575159e2b3825b11c5257e08b819a92bb014c55547ad81f6029e02980a68c2b1acc30a44e78cde0f94273866683db14d40f642e984560ba425487ac91d700b400c82649113182444488ea920317dc2d546c5828a240230ac6950d8910ee30a843a92870f94154493788220732310c33b0362188412c816b00651c8639085a0922705a4298891104f2119c48984e308621462489c9131267016402781b6922700cc098864092230cec315490184b2227a47ac21f08f11ffe3ff8a329057131c2424589840e20aa1a1c3430b1123ce32b866506e9239606d827e91371a541bd80488f7b01ac44d4295852a1ef21a0c341026a18da471c5fd03f111661f784590925140e2f982b3045503fe07f80a4873f17fc1cf41978a0606340cf81968c7703cc31d45a3876a168a37ac3db0de9227e19e82a8913708cc377430386060cc2196c30306591eee18187ba8db30c2c6d782e8866f0cdc36c423f847e09fa31dc2f51ca5185e24581e9030e13f430b800b001d)))) (q (q (q (ReplayFast.packedGroup 6 0x25c41e086a7090e05641d9875f1aee0b5c6398187188105660ae8d0e802316b430187b10022063c0cd401184d605640f7801082b331cc6278c6718c22bb427e84990cce09dc253875b053631b2008c0610102044c0ad8cd31a1e324c5b48667094e347c24a86f50ece00444a0820f02b203cc1af8daf19cd056e24c815b09fa2de468a8cd90cce0f6425383b31a621d6c14dc56f0de9056e44b815a84d7349c69d8d1718ea07cc27e88bd02261a4a0b0c061110e05820fac0830102314a0d7c455008e236404b8155088608cc13f802101be036c25f881308a60fc40d7856d0af907ae030849909fa10fc31d8c9083a332141e78cdc8387315c0f58c3c835f15ac199416199d633d430b8c88820b1d8c27c40e3819e19341e3407f870a23c2032c77b009e378c065828b0d0e041407180cd018a0d7c02387cb0582003422a83f1012e0554226885b0466019c22185cb0b8a16cc2db83250162099c1aa8375024a1eac3cf8d0107d20f5c03284d70af9019616185b70b6616b42b2830902c20b6c03f81c300ca33d40e88c8680cb01946958d3f1a3618940d7406583ee0d2c0c28c9500ca327a0e1cc9b03a234ea0b0c2e7039225c41cc83a103e607d40b08085038634f4692806585ea01920b0cd211a6a058463741c380c2070c1ee8d2d05ea0a6a0e1c75b1c9a37ec3b781c30a3631ea0faccf519de155462d41d1830a0d2a0d7c41d0eb63934737876f08d635a45ea415d80c2339c5e88d1f19260bd424a81e907bd011e22a804704d6236402782330c82025c0aa844d0ba2173c6cf8233074e1c7446c86410d3a12fc47981d108fe2222023c323046609ac1d3871d11b2013c13f80cb1bc619042ce817905da0d7c25f8813012e1134229844302ba2f9c6818d11021e011c0fa81590df60be41fb415d89fa05740d78cfd19ca334468c81f501ee020c245800e82bb05740af81f517c906be1ec86fb0e060be43b181af0d522faa192c6890a321f4432e866506490c8e119826b074e1c7446c804f04fe032c6f186410d3a16740bc835f1026025c2268453088617442e783d511120c8c1b143d5874e12fc38e8d3d19ee342c5f68cdb1a5a122c07b81f5021e020c2784323897e1c741ea83f5093207d41f98be919e233640878083064613c21f9c62517c2338c087804707b2056437d82f907e50fd6683862519bd0f56692862519d10d8e1c886c681230c6c190899a8087010c24484b50dca024203fc08300fe02145e3432f8a720792193c3d900c90c96197847286131ffc44642e1934a322a04cc09912f109ae119804f0b8a099c225826b06761dea135c04f0b8a112c332823304ce02c42db8097089a091c13685cb08aa1724320830b0f621ccc135427584ea13f451f84fb19d6349c3128d2e84eb018414d84ff1a7631e469f827519e90a6e6928c691a5a33a413ac081110d09ae0aa81b5042201bc27381a704d6058c4918a0d141e0c842d08acb07a909ae1c283811279069e1b183cd02c6248c50687210535058e1c88916823f13f43a4406580ca126472740bf8d0e0cec1ba4097846602fc13f80df01b603441d3871d11b2025c22a8453089a013c123826d00de019c08f86410ba21a742e781a7057a058c0b480330f5e15b423c8a3f126a0c8414d871f1a8e0e44228876c834f025c05f88d9009e08cc08f86410b9e0e9c38e869d0b3a12fc13f881308aa110c2298179089a223c0e88999034e304c60b8bd91822306c02383d907ea1d443ab8e0b064e107429183911276181449c41a781ee069c3aa876f13260f3461341a7879a069a0d7c04707e9069e5ed8c1f183a011c1ec83f4823f08cc05f84bf1026025c1f881a3023e048e1e783d3181d047e5fd83cd17f902fe119804f012e17140588267024619040a18da1017e17fc46a40e9811a04b43bf40bf8466013c42d844d012e114c22184550b7217242e285b30b6e02c4133811f024609ec32083f1017e048c08f80e8832b25c417340e98b6e08cc02785c504ce16e419d837504f6172c2e4885b0de61ad405786a0817f0cec1ba8da100f611e46ac820d0cce069c37982c3017e022c04382e70d3e160a05fcd591b4216b40bc80670efe03841eb812d090e09d425180e917fe30dc60a8c2f18562fdc5dc8065008602fa074c0e901d603d45d940e984d612d43b787711c9a0c241d98213185203a45db4123823e013c2e280b1058608cc13385b70b96025c2e485ad08aa110c229844d00ce0c2c6d7827d1b6e24c406880db01be0bb42c082e102460fc4098813b079606541eb81af133a14da0d7c55908f2155c19285748247019c0278233089a025c2e2826704fa0344170811f05da036c05885b7061636dc6d785cb0b9216b422181af089624c4161845508a6013c03383e507ae06d4091821b104a155a091c123064a15d46104325864a303c3528c1a8aeb1a9461b432581ee0c946188c3917f21ff461641af80ce013c119844d012e1714133827d01a206bc170cd010e6506be033804f012e047c2e280b10b6e0c2c3d885b30b9616b422a844308a611340d7823304fa0bb406f80d11b6e099c18589311b5e02c4161885b036a112c39f86650cbe0f5c1f683bb136e0b842ba8c35183230ec192c0f7091e18944c9876f0ee6393439d83b3064a307c112c391050906be1198097023e09f406d807b08aa) (ReplayFast.packedGroup 6 0x212032c04700ca172441b4085903a0e04402406f901e0e244024065808e019403785cf106501be33d806d00de1e1c6a386ab0c8615642a386b3154d01be023880507020e2440e880f0dbe1e8410e406d808e01b41c9838f100901b602387db07221f4a024c5410e7a011c0a1880f00921af2032c06b00d20eac1b883b5103900560348067002a06e2028c14909b6073200ac21b0029011e0358069008e0142030c60900c901462e585d301ae018406c861f018e0cc4035806700a220643f486090f8201963db8cba80a3172c2e9806100d2019c1c1837d0702152c3f287d3036e06e4028813b0a5e08a2030c81b0702200a028c0d701b2187c06a83c9018e0cc4036806900a2206440a87e90c121f0460d8ced09fa33da028c06d076a0e043fd87f30c121a443c98d02809301ac2a9821c808f234c3258adb0439010e2fc872880231a0c3a9400f8a6220b2005c2490495001e027885b0466019c226809702aa011c22a806502f201ec2298443000e0bb405e80c105161b6c2d685b90b8a17242d985b706be02c41338131027602fc00780510016021c16e82d9079602bc1eb812d0022010c27e88930765010e0218ced05f6331a021c2ef05ea335a008c0c1016600440218ce905de3352008c75f1c9a35dc3b782d710de12da005c04f0466216c02380650886001c176828b0db616e42d985b70b8a099c098813b012e055405f805108aa05e403d84530b92003c05882c306be16b406080bd07e211340058011009234b468e8bd7095a010a024c04902260b5c4c586fb1a222f4c737846a809331ac631811f177d004606080bd05f60bd4024806100de13f4008406f98ae0cb4626406182260b5c4c586fb128239bc3868213065a2f142358cce8093012416b870312821d8c386804304260cb466a40519bbe07bc3d5404998b60cb46284043883a0f7468940119322057a007c35f0b5a030405e885b001e1eac0f7804905f60bd4021832d19ce33c40088c58809331dc69e80111a51010e66c8c4f19a60046089898a801f3b8c02482fb1679002e032809702aa001c176828b0db608cc02785c504ce02fc2db80c1017a114c226806701d21a6c7718049090a0bec0378b3c800f08cc00384bf0b9206ac0058065008e08cc0278007097e1714133813b028616dc2d985c90b5a36dc1af836906de114c1f880110ab211e4221809703ee05e422a844d10b6019c05787ab008607bc13a815f0df61c0c2b78763092e003c68f80df1a1e1bd4669400b808e08cc0278007097e171405885b70b6617246db836906de0c4400885590886114c032807b10b6019c7718051065a0b6c021809909621be2003c09702aa08cc02780070e3a0c2c2e280bf04cd001e0238065012e05540278233000e172c2e28267027602fc1b5400780ca110c04b801103ee114c023817908aa0fc422682331026236413f83a706be036c08b800b091a003c27f800702be03dc07a8703190e0414640400f801e03dc0ad400f891a07dc030808518d6070c6268625010621da005c17902ba074400583d31925002e24d81f709fe001c0af80ad01e61c0c4a08c9b0ec607aa003c00f0016001a042c08106b501be03280470466013c2e282670276128c1aa80b10b6616e4221845302f211541f8809710b6019c046804307961a5449f8125124e0eec0ac8dae8087023433383e90f3d00462218453008e019422a83f1012e1134119804f00ce0044021806f010a037c25f83a702bb34241e78c9c81bf05e411985c50b6e099c5be8d3d1a5232746798d1901d213f40f480f307b234cc248800680df011c032809702aa013c119824704da01bc03380b9061609f46db88d901a2036c06f85cb0b8a160405882670f62050c498856d1a1a069c43840858022010c221804700ca11541f88097009e08cc03380850e3a09fc25f83a701b605740b08d0b07a2327a0b0c35f02f2058408bc117068606a44bc416181ee05540f38161030e122c4d9418780c2170c7298113128231ac0c38c4482c3020c0408c54810b0d7c0bc815510b608cc2d685b90b8a16cc2db826702760d5405f80af0cce03a40f789ad130a057407b80851a6e348c30b8c9882bb0b8467b4085810a018410785c30ec6044c1ee8c6a813307240ca40438e360c142e486f28023110c023806508aa0fc404b844d009e08cc03381af0b7217142e485b304ce004402181ab013105661eb835f0b5a12c4096878d136102661aa815510b608cc0ac827d1b6e034406d80df126216042b6809903ea07cc0b04159891e04ec2d6860302f205541af80bf015e199c07481ef02b2057413b83dd083a13f4689415d82ba319462f83db031d07be6a6895e831f123c0e18c4d18ca189407b83ae82bb123c030808103de044c44385c302b703d46414043891e011c119804f0b8a099c032813b026202c416185b30b9216e42d6844300f605e422a83f1012e0554030844d10b6019c0458ee3065a0c2c028879f06be02fc07483d70e2605641d98043010207bc08988870b8603ac5e540438386319462f8bbd01ee010a0acc75f1c9a35dc3b782d70a36070a008c0470466013c0d785c504ce0d54032813b026202c416185b30b9216e42d686030886114c03d817908aa0fc404b8155089a216c033801101163b8c196830b05b601443cf835f017e03a40e483d70e26)) (q (ReplayFast.packedGroup 6 0x6345fe43638296047a17bc45f13a101ae03582f70116072a1aac98312050bde30c806b0bc6178406882f686971e6434a83ba8693087c0dc4341884e0d52115c3e7084a08aa172c7c305c90cfe40482a1104d0cde04b83b2866b341466585d71a15067e0cf8c2303122eaa0cfc18d033e2e3a01cc03908ad0c9e444862885ff082c22b42f78b2e072c6b9861e84970d2c129825906650176223824a803f007c02e424b8d2a1644284824b00650bce34a85910db9016e02d808d07c20382116c55b11310386070836283bb0cdc11641cb8546072c046806a803f0a34148801e80bb017414c81dc85730ae41468291174d0ae65cf829919710a96152836506c2308a152c6e119790a762d7832684e70bdc17f82fd19990076017801d029d07d616a827283c70a7c162401f803e2ea42eb8ba283bb32d43a78cb680bb1f145ce405b80b601740df41c78ab6294a0bdc1b1038201646b240f98d6625fc266829d0af6391a06ac1e5039e1acc269850502f615ec2854023870a008c1c8891e80470e140f188c9057203546a18023013e071c07c821b027607742de84c7001e1c2c6b6802f0c6a25e20abc4c714f503560f180231a860e1415c809f01aa2784157815713c1035604f80231a86035415c404782862002011cd43070a0ae404f804713de350c04f82b903ea0e1402388c90a6204ec15280f900460862152c06f13c107d615c83851a86027c02388c905720e146a1809f008e27bc04f8d43057219c40fa40478286011c27288c6808f0e6419a804684070a7c05284cf0b0507d610d813b06fe077412386eb05e60f120f1cd430572027c0a184db0b81058e1c281628167202c0a180b28367050c27241af810e031406881a786620b9a0abc75904b6055c09f8131034e10040fa415784b617fc15481570cc61da20abc25b0eb20aa40d78663082503e6298821b0276078c0ee80f90366080c44f80550152032c23d8156838f096c1bf40d5843604ec0ee86eb01a901be10d806e820b04140e38032808f14f40a187230436078c0ee804701f20a92157c5fb0a8e171420285bd098e20ac3bb8eab08ad04ce09e84ef055e04ca0e6c53d039a11340f2424390161efc164875c842f1ddc22b41cd8a7a09bc0dd81b709c2085c0bb40b3881e090c1e580b303990abe1a482af065f0ea4418895e81ab04ec10d81dd03c6151c06a81b301f216f42638479040e391a023c32f0742094c02340d58eb2096c1a086370cc60cfc06a88e2875f249c0004303875e07020fac0e10361071e0e381f503a103de3e780f7073d090e2f3880b0606090a042c64d010909d629e8274850f19d4143400f8ac2003a076c03b01d90f2e26f867285d30ba415141c38d0a070a0adc66f02b50f0619d8874877f00a425d43bd867613120d3c759034d03d607a834a876b0fe441543b3874217a20b0c66f09ba1cdc257813902c1038e06880e2875f1994339833f04da24dc07040518e4601421d0c40b07f609b404b879487371a7c172439982861cda1b7c5270a250da60dd811503710d8e13681c086b7102c02c81e486ab059c13888ec83df062c19e81ee80a3052402881c108160fec070434b836206fc0a280e08687083410485148667038403281c0865b06c40e088eb10e50bb617682e481671384059432581f2078a127c24f029d0c8e02a805903c50c46331896c85f7025c17d41a38346234a181c58d0b1e09b217dc1330b810be626e852510b90bd60b5896c85df14d421542ed95620b9a02bc66d0d6604f410d853d03e607942c184eb00ae078a074c3fb01d10b86018801d04c908fe479823e85bb359c1b84013802602d2015c01d005509b60a5826c85b30b2413781cf07fe04ca164c4df012e04cc20881e4853716543308593026609ba109c2e504260b9a13bc39b04dd09d610d890c84db04e4019426b89ae135205ec33b1b3e02f40d8424b89c60582124c09700cd021619e86c50bba071c04242298a4a208210ec6b50e51086610d81dd040606d2109c05504cd07be0f783bc841f032c6b1420583fa05d20fbc33105c503f607e833083eb081439741f38a0e04f429e821b0afe208c0ee41ef8336257c475889e802b005419241eb802a2602099c0150265079e00a886883a3005432341c9802a14720e1c015122506be00a8942834f00542b34195802a18820c7c0150bb5061e00a852882c3005433c415f802a1cc20aec0150a2d056e00a867c82b3005421d4155802a1bba09bc0150e01049600a8864823f005438c4117802a1cfa082c0150ae103de00a82c881eb005423a40f3802a108a074c015026d038600a83e481bf00541df40d9802a086206bc0150979035600a8764818f00543be402b802a00aa060c0150de102f600a83ca816700546a940ad802a038204cc0151a9500ce00a8032812f0054680408580d613d203ac97512d2008a037c13b0dc501b6333806b802a01d2034c1fb03a60882033c3ff039d019600a814508c101860838302809304540b8404785521994137401580da00542a38642802b01b439e80150722011c0a187ee808f019c0368069037200541c6864304361f7a00ac04700de011c00a883b01b2035c063806b00d2019c402833107020c8440e83710c9220dc20f8060802b011c00a8065105d005603685350092021400a8642810b01b4023806b1222) (ReplayFast.packedGroup 6 0x1e6015800d08ce094c6cf868d000a16742ea85f90d66134c02b83f3067604d421084d880af0e9c38d863e80571f8c006c0050b3a00ac00684670a22179407181c2801b00ac002859d08260034298816903da10bc32788f311a6223c541834304f2157c00a80ad00f20d22006c68d12a214c40b486890baa003435984d306b20e140078119007e353c10f802105de02b2015c0570b920014015805708ce094c6cf8143027e36842698099019e034406980e3133a09fc16e4099800a00ac02b85471b3e02f404c83f901f102660a1831a80af00ac6cf814300ae0e443f84057800a167434685470baa00ac6cf80bd0852015c2ff84c707f2115c23e83f11ab204b202bc02b0b3a1a342ea84671b3e04fc0988187017a10a41238143000a015c04c83ab0ce2026a04cc33b0baa1a1c23382531b3e04c413585470286368405f837302ca29d40d0898904f602b404c87b5084a35641f1409b81361b44511409b872224e202bcda106761a542f9819b025a0e342db8468805700ac23f403f8142101c4db402b882600142ce802b0b921a3401f809b070900fe29e829b083a0d6c17d80df04f208d401f8275089a0b3a01fcac102ca1a1c1b9826b14ea0ea41c68dfd087210f42da84a5085a00fc2b6892905d900ae002868d0b3a175402b82ab0821001600285c9000a10ec6cf833b0362094c120802b01c203dc01380c281ef0cec0d882531b3e016400e8135082e132407b401d8d120cec0d882531b3e00740bd81950d9e0dda070c5c902720cec0d880630187033c06880e305160de2031c52709ba0cec0d880590cde03841d0815d084e35f400a8de305fd00ae00285c908760cec0d88241000a00ac1298d9f00b2105c264806300cb04d407b40638d1a0c242a6833b02f6088c1a8857307560dc413f830506b900ae21d82410e560fca006c169083a24cc09280df0d9e18aa002c68d0b3a1754120802b0266119c6cf825904a601940028027011a0f040068493088a0e7a006c7d7072a1fb2002c59d0d1a1754120802b0266367c233825904a60194337842f031e00340028423026a03dc00a820b02b900162ff846704a609646cf818f067619bc02e842f0d0e0f0400e817b0c46065439c8ac10ab20dec2248455089e16cc3d5800508f90036233825304b2367c0c78065067619bc02e8247085e13dc34385ad06be19c409581350666056c1eb8aa50d360bdc006810902220ee43b08dd900c6030c0c1851f078a22441ca89468307063c00a815d06da0eba095c46704a609646cf818f067610bc1e0801d02f6188c0ca87390ab20eac1d24065885e1a1c29384dd06de04e428c8d7d02da082c6f1856908ae0fec6b9402b8056119c099402b8482167434685d50d0e04cc19d825904a6367c01583090a9a04ac09a84d9000e05f451080f700ca17fc22285a682570cec337868702f60f04560811b0b66001c0be8666805704cc6cf825306761a3433782410b3a1754343872b027213642db80070ac6105c2ff84030b4e09b4124802b089e060c0c0812b090a071c3128dc7021904ce12087e2813717fc2ea86870a82139403384031b52169c33282c90266091411d82ad05622b040f383f51312035c04d842501590906120843b087f368446e443b8d1a2842120c68d048213940a18a10848309043c18da111a90e363438ac106e616fc0b286a284830f443c141e781b6059412083768043079c2138020823f0e3446040e981d2047a215c5f10b4e124c232824a845710a411544258baa10b422b442388922a5a210c6530ab9107601889d886730a3419c43a58a3e15ca159c2b303510aae20180d58a7203520cdc33d056617741558831005e066a18fc6df0e221e1a110c393063d01ae34a84dd097216642cb833b05e61cdc25783a5027201ac0628220870b1e0c2338384882f0e4c1c8884887e70e4c4cb43a58d2a0fcc39b438587220e121d1c58507460e942d886de82b317b406d830d02b109162ca824480cf137c03343ff8f061482155c50309520aaa1d6c3ad0d1a0b441ff8613075a1042209c391102d10461c688be87ff0eb423f43118cc2196c1884245868a09121fec4dd0a561a240b486e885ef25c4274837283fb113422481bb06d218420dbc45305ed05de0dd81b703fa05da1d6c46707fa0eb401143fd88ce0ffc20883fd01e91046233840b8d1a0daa1ffc41500450c6e1c8892c80db1a54036415586363312032c135067619bc129806502aa04b4249431f8722213a0edc087018a076a174c2b105d10246048831e87c7096c33783e3082e1ef42ff81a687ef171405843f581ae1212127c5b3049d01762f9805c87e70cec3c2859904d90fa61f88810834f021c06281a683ef022c04380c501a207da160c66f08410036160800d05cd0f96098813f00650f8604c857c870b0e1448a43df87e21bfc6f143dd88121cca1edc5df12ba160a124c14b049209b20acc15905450d8e09c814b0cde00cc1f1836287b31c5438b833887ab1c541e6872487a3050c6cf40ff81fe11f210bc21708f90f2e26e806704da1832110c6b309a614e411043bb8bee132420184848767028c1fc89b6835306a441883c887430fec136419383262e240cc8bde8327064c0c88b9484a30944369417f82fe06440c28bda82ff2f7c0bf8bfc844315ec1108582873314b439c418d833a))) (q (q (ReplayFast.packedGroup 6 0x367c0078279066e01ea00fc0170676167400f832c807f19bc127401f8002005c19d859d1b3e119c007814b0161000600b80010e56002c002801d807e24f2000c017003e0cec2ce8001003a0cb2000c043002e01ec00f800b000a01ac0008467048e0192035c07b0086007c17c8525095e137439b80170d120cec2ce846703de0b8416080b10e121a641b983df1b6603740094043803e1a2403d801706761674021832d0cde1cdc09c84dd095e01b2021c5f300d6007200fc07b0016005c33780050b3a007c39584670022091c329809b00ca2404046893c807f0e3c44a401f80f600fc04d800b000a005c19d801f08ce091c12980490ca60194359804280cb019444480ad069e021a00fc00b000a005c19d866f0b3a17543598467065a016447583e90162220c26c86530842240445c80870c7218bc28280d5054e007a04dc07b002e002c2ce809a815b0f544a9409b8cde18542ea409980ca0244193405b9b42016a046c38f111501ce03988fe80f7002c00b807b1b42022600283d111c1021e1c788a680f7002c002894b071e228a039c38f10c101964ac838f1151016e0a188e0807f367c00b400f8d0e003a00bc00b000a1f1c032801700160014039807b00b600fc1ff405b80b626ea03dc00b000a2314039c00b000a01cc00b807b056900fe2a3821b0bfe028c37184c7007e0ecc4db848103be04bc1b38033038a118c10389790b320ba42b682330aa501ee43e83fe80b721f402d4073800a002c54f40658016284200bc2d100171674341800b0052005c068806500e60cec03d86af0b8e363413f8377034a1904154407b80e6019400586830b3a1d1c19d80d101161a0c34f8775034e1de41b9407380f6019403985eb018501ee00580650bd61fda039c00b00ca17ac2cd80f71165019600580d1019e009c341806506761934039852f12aa0f1c1ba407380e6009c00b8d9f0dce053a039c68300e61ac429d407381a6033c0398569098210e41a940738d06026a032c6830a0201940058017019e009c044807302a2076c056407380ca002c06980cf0b3a01cc15d8569010d01ce00580650b3a031400b8de301a60344067808d0052022434186690f1e159403980870b8e09fc188807b11a62b6c1e340878fea0344062808d010e022c0fb8797066202fc39a872d063a0b2c2aa8caa80cb002c3f3838b0fa9002e34185010015004619d80991b3e012412984668017174c0578011087e02bc008800b08ce094c1238d9f00b223745108065096624d41c788a1064218b42d287a307de1e2421585a1112102be008800b1b3e119c02c8253012e1cac3c088d6802302bc06686af00220382066c0e9126a033405085cb0712270a074c0af01d202bc07b813d09ca0e244d540e981d222ca07cc30f08b2176207bc389118503a609e84e5125d03860618934819b0e244e340c3871226d2050c6750c120e8c3d2862905260ce2005c0a10ba6172c0058da107a224d446f8a3b062e25da005c5d30b96030c00580cd0712271c18b89c2819b25241ea89448187002c061838912ce0f544b140c391fa0f5447c400b8b3a002a050c0a10186172c34185d3015e0cec2ce832d1b3e119c0a280b106e60eac066838f128a1c544a440cd91421c5444e40998676033404c82a911d6035e26c86cf05160dd406d8170819b0cec2338d9f028a04d405884d881871a0c2ce853f0ba6363434c85cb01860cec6cf846702960d8c05882390241030e3cb80c3019a02fc1c78389062e21aa066c0cd07160f6448540cd87b22142061c665068a0d1c13b826f01d2053205fc38f07122162057c0af071e0e2443340af909a0e2c48340ad871e0e2441f40a1848e1674233800a81332584024c049097e284c26c404986ea0dcc472804880f71a0c334823f06e100862f8822b08ca0fb2006c0ff090500160068017005200142ce826508ce104a006c00d07e6003401080798e56015e1c983911095008600687e2801f2b0408a84d8801b015c002859d12ca015c006811f0f0610ec02b853102d2086c24f8743036a0134263807b0042003c056400d888204a4006838480af01e41c880571b4222c202bc0790366015a03cc47f00ae001403c80990a8213941dd840300ce3aac06e85c900710266346859d0baa015c2a08da90cae0b641a28403000a1674131868d04f209145608373002a0c340b280d7084a0304135843a80730334265803880f321f402bc057063501764e6886c80b7086c09e832504e9015e1e880050b3a098c1c2402b88ce094c6cf8059066d00560e781a303c900362bb86ad095614ac1fe823104020e1c0038742800b00ac34680050b3a01e402b85c90019000635985f908ce094c6cf866f09da0be4292822912e60f2c1ed805b09d600046fe8df2801b01e4015833b0b3a1a34002800d00ae1a2400a808b011a038c0d78373000217fc2d986dd10510056296842f08ce094c19d866f04b201743448d9f031e0cdc00a815d025605ac2af833302be0ecc0ad834b03061d0430040578d12119c129833b0cde17542fc86b309a6015c1bb837302da2b3433b40798056003403c86870136172404c409b8676009c06780e30f99026603c802b08ce094c12c8d9f001a001419b841701320ecc19940998d0e0cec33783c102f6046c560837504f616dc2dd85b30f561a5c0578db30661) (ReplayFast.packedGroup 6 0x21e3ce82be80fb0c2c035814700f224c403e88d901120a5c149808680fb0c2c035814700f224c403e8087052602242e4808a81130084044814681170c2c035814700f224c436d800706262eac14280231a821ec418e843481130dfc656840b0509021e185814700f224c40108ba719be001c142837f081501f6185806b028e01e44988299044a337a035c07b00fa01aa03dc8e9060a19fc2e380fd1b1a0cac34f86d880d7021c2e580890526110c674800705020a0c4bd801b047a032c2298de3089a174c67881790ba201ec1c0838906ba0fc415e82a917c2305c4d389a11346043c03582868113001c65485cb12f60f346564087974e0a4c0428b9880fb0a6414b807d195202162e588d880fb172c474407b80f62eb414c829719c636bc657407b800e32bc1498ce311d2171c0d54079878636dc0c54039852a23dc01c407380020e044ad406d8c12181c4a7406b89161f8427f87a70e0501a62c380a3086612cc07c40678002058a032c37d1209018e2c388fb0c8a0e72030c93500020e044f6405b82ce047202bc2b309e60c5404240498002139a006c33d0019011e0a184db1249010e0a48302807f182c18f403990c60e0442140338002027a015c001028d007e00f802782f2008600082cc803f08440bc8001033a06440108de3009a05fc00f8be28043061400081790192040c010801f024500860bc8001030a06740c88c2308322f8a00fc533003b05d40b980c908b9005e138856c800b19ac002401591ea0f0c11b82668023036c008401380d2153a008c0c90661003e16f832a801b06a418389308017089c06d8107066100162fd86a080030014005800d0002038c2f24001801600346d080050c9a000400985eb01c6004420a8759001e0abc023831a801f0ca40458807104e202400783b102a9004e0028001002600542e28010802b172c009c00501a6033c00680e30016368419d80d1018a00043c58373037a1a0c00883dd11b900463fc83911069003e19f8838801b0014000800d0ba2104c3e3400d901a0e243fc400b8016004c2e2833b000a034c06880cf018a009c3c580e306f1002e00280010fb20e3c3fc4005800a0cec005800d0022197434b81c1002a171400740158bca244413d82790b3e0f942188630802300342e2800b000a0cec337800d0c4e0044007c01d001b002c002896b000a002c0068d9f003e1a2419d800f08ce016400b85cf0656005200bcde3000e375c1b94015821a0f341e9809301760a7c05a400f800a003400580151b3e016412b801701e5003600580050002003c34c84670a221d14006400f8016001400783bd0062004605e8964801f0004002800d0016367c233852f0f361a2433784dd1ae2018a005c00b0b8a00140088da10002003c45a839111cd007600085cb00190046000800d001f172c005c00b000a003c6d08078801700140078da10016173c002800f1b42119c19d8d9f026a035c341800b003e03d432a86530cae091c3958a25080217ec10e8021076a023c015400f801e007418d8005003a003c0088143082d007600e88db001f0014007801f006600e402b82af11b900e6019801d11c100ce00785fb0022001400a825f04ae007419d8143066e01242e786b5084100ae039809101321ae4169401f84b6119a00ec5d1001f000445a83910002003c473401588ce0012008cd9f0009003e002800b0bd600041e88a3880170004005800d844225341c788a480170cec34180111b3e04e406b8466800b00040058005002617ac015800d02ae0ffa006c015003e001400985eb00160004015801d001e00342f4401f800a004c2f58001005610240fe800b000a004c2f58033000200ac20685fd01f616a400f82e48067001400985eb000200ac2a3800b04860072015c7b30f59007e03082ea803b11fc15a40178cd6198432d858d0d12037c17a8032801f17f42c7825503f10036330825d012d002e000800f0026002c00687b2802b000400785cf0f65002e00787830026003c00087b3001611fa007c005002617ac1ff8005002617ac00a800f056a04f4207861c8027004c0024015800a004c2f58aac80271a04168400f800a000432885eb0f59003629a800d03920eb2006c4050b8a17ec335868902d214d418881c903f100160028a108017150430984090bf61b2c27285c500ce13441ad8edf001a002c00a8471042d002e2a084e5039e0b640a08015037a234c11a81cb007201f410b4005800217441ab4001800a002c00b8001100e367c1c7805b0fb9000600b80011b42002c044400180f6005c19d866f0b3a0004343800f0026367c0af801d0496138c3138431154a085400f827b06e60c542df401f8d321bdc06c401d9b3e057c0a2813508ce1a1c19d866f05c2220c13280b115820dcc0b6801d0d2e0f1c18a874a803b05b434381eb07d6143c2868301062a116c0e983e08027003c000807b002e0cec0098d9f08ce0964129818f005605ec1cc4013801e000403d801706761674196868706761cdc0b084dd095e0bcc292869907be119c17080b10e120dcc00982030155003e00b800b000a003c395801c801f000434380170676002c002801f1b3e003c233827b000e010c0bd8375007e1a5c05b8e310b3e02ec0c08185045900fe00b833b0d0e367c2338259007e003a021c017003e119c12c833b0002)) (q (ReplayFast.packedGroup 6 0xfc43618103009a378c09d8019197a3234611828903d232b43878dc7088611340048ccb179e33fc67d8d0b04e6020c073829c8033040c1c88007050a0f3c2e58c7f012a110c0048c950b5e327a007c38f000a000c003824d00320f3c2d18131003601dc09d83cf003605f4376802500522e7c14b800f194100a60be828905222e64007c10b0c7a083c0078578804b0f3c00d810700520a241488b991726371c0048025170900a61e7801b020e0e041c78cc1173e312c60580f100be02040f882d7128200241478cc2804b07c40408381071e0bf41488bb117222ebc247811301d6170a00dcc7f05222e5a00cccbd05222eaa002c0031262062c31a8059000a07d416a82b70b9e0caa002c6350316016400188d1067a1a5c003824d000a337c65c836105fa00641ae83b707e201dc2a881fb174e305c0c4885f01e2039467880451799006600180070c6a005615c83f106b900160018635067a001c002828d06ba01dc2a8800d854a22ba002c003000e0f3465e40038786001419e80150daa0dac1e18005000e11ec0c5800d00060ae400a8a8f0b96174c20f80190b960cf436a8381119a18244654003800a0f0c31a8015067a1b5423d801b000608240d0805b1175006e00283c3067a005436a8635065e00141e18015067a1b5423d8a8f0182031c106801b0ba62b0c205894a803711ec1e18005002a2a3c06381b901820834012801b0052008c4a58453105900a62e287b88037009423d83c3000a062c00a8a8f018e0cf406080e30c6a016411a81170682003434b824d083e1a2c01c879900361ee42f7858a804b11ec1e1800503162a3c063800d0b96107c01c801b0ba21ee200dc06d0d8d005623d83c3000a062c006863500b20cf454783ab000e378c010801308360a5415c8845003600942e58855083e21443048014804b091c2e388510b9a213c15b803f10a5006e00283c3031618d402c847b1bc6106c19e8013052a001c00682b9108a008407181a9062a005400d88550d5e171c6c688510caa182c0ac8852803718242e58850802b330c1b28c38801b1eec00640058056174c00a800500562a3c1d580070b96107c012801b005218244c68c9f0f921b341e986288053242c1be891c804b00641c480250c1200ac1c085cb1345009650d81e08037286c4874019804a0c1c3794015800a00ac1e1847b151e001c126810103fe0fc41e48315060e006c6f185cb00320054107868f0a5e1ac40e685d30caa13d44ba892d004a0e2402e402599860a3467b4015805617445478005020200640ff83c9060e11ec00d8de304360f0c015803b07e200540ea82e70d3e1b040304019800a11ec547810103fe0f24183801b1bc60c54068802b078600642e88263058a3aac05487a9043600a40e8401b8096013c17182c5003300f41c48072800b00ac1e18007005e0c3418a83070572006c134802d000a00c400c81770d6e14bc34f820f008200f4012869d0546098c33182c503ae0ea2020c09d05cd00c6017830700620f0c186801b0056036c016803b0ba2099a01dc2e3073601046c687eb0cb21b22018c3c3005e0c3418380070572006c016800504d2034418a847b04c200f416280a50152086c0828029903e0092002c02b0052001413081e30079001634b800504ce0b8c02085de800b17f417381d90bbe083c3588004805b001c0178307057209a400d830d01b600ac4e886b70d3e00b42e88212805b00ac01780db000e0c1c15c826913a21adc34f830d062a0da40dd8029039614bc00d83c308f60984012803d01ba0b12014c05900a60b8c038401b805e036c00d802d006205e40b78197052a00a40a64031805a006c003802f060e0ae418a830d01b600ac018837d11ee01544e886b70d3e1abc0e58a1b0076247a02ac02d0036001c017830705720c5406d802b078611ec54783ab049a01ac0bb8079005236340a986570caa19fc0e783bf123a16a412382631236261c2758715007e282a018c02d0036001c017830705720c5418680db00560f0c23d8a8f07560934421805500d605dc03c8d8d0cae195433f83bf1216091c0148153039e16a448482630e2a13ac4874029806200a400d81d303a101e601880290036036c35881d103a6083a035c031005a00a400d8307062a0c3406d83c30d6e14bc34f820f0396074401281d705cd0156016801b13a21adc34f86af0396243c436803b8c0e00e667b83d3193d00be1e4861b03fe06e401c4007800e00bc2e5897a805f001c03d806b061600bc01d8931094211dc02a88f1070621041bf88aa80ab0e6c37e403b805e001c03d806b061600ec23b803d0736363433f80b90502342c4c3806d0ba61b1a01dc06b0942015401d4071858a00f202ac30b0d7d00f6477837d11e100ee00385cb050100be042800780d60c2c0a3802100f224c40bc84a100761b6c11988d91b5e001c06883130b5a337c5d58d0b01de015412c87b1022e008c4ab802f066a183c09b83e719f600f467f405580d60c2c0a380791262128401d8daf19be2364665807f058e2f3c02a83f6807701ac185814700f224c4250802102f217d4044807d1756021c01d8ccb045e337c23b825100e101f60a3802106fe01ac185807912621284043847700fa09f4065807f05c6010405381be80ff01fc47f407d847a0aa40d6835c80d701ac0a3807d1b5e) (q (ReplayFast.packedGroup 5 0x94001c0050016000c34786590daa011c45840038016000400a852f00061d341e1847b0c6a1c142a2800d067a004a001c0010016005429780090006006400e82050325000e3b5800280330d54383817e80071514001819f07e2063200ac00b0d62151437e400d852a0022005c01900560144002893d00161a3400c400b80161a3402480210c26019a005c68d001a0004010800b0046102c2a38033002a04ec10c400d80021a34010840b001600cc2ce800c804f00140938006804b00142504017925619942a18d8f0d62086c0f986330986005a00dc00500350026003800587020e2400483910009002600080270012009c00080250ba6011c4fa40098ba60022013c5d1000200940138029008e27ba014c001004e172c0128047014227c2013c5cb004e0004050838f10f1009e000838f10f500961c48001006626a42e589a30ba6269c05085d11341007e16d8882802b0cf402b400b80ce00042058051087500261c7838110fd001e00d8007107a21243ea804300c1001e0128015004e0024424801f109e19bc41e86b100ea211c4298e2b00160ec40038840804f212434a85f1150e0022012c5d30013002442b401f8ba2008200ac949002a22da00dc00104d10066000836a802b006442a83830029006610d80190036256200cc6b10a5e006200dc0011a8100662a485eb0f2206dc2bf401580022482008c011000224641be8906802300041c08389133d003e34b87288017181c2ff8068800b00040138881135200145038001001602cc4fb400b800227aa002c0011352009c440800b12de233c000866f0daa197c00780050b562812002c00f000a27aa007c5ff13d5002e2ce800111020b0c000800b119e003609d837f04360c8c236400b80022812004c68d0041001e1508062800b01bc10e4003800a000c003800909422d6465e80151756003c03b8011033e337c005800c801f001400484a1000600545d58007191a0664006813b026a0084422835d001e0a9200ac00500121284001800707e21b0c64682a5003e211409d800d8006001c0028009094200545d586c3001900560018007000a00242508cbd002a337c008835c802b00240018007002a01dc00640158006001c0028009094232f41a68c8d002a006c205801880372f3c19582c3006d006600480050942000c1a68007197a323400a8bcf0e4e1b5c18c8019054a0e5a00cc4a100062f3c1b5803711360b0c7928436802b371c24e8cad05860774076401181de0bc403b846f184600d462e400b82760084008832b00162a1c35882df0df9004631c86ba801f10640b9889b002100260018007002a00140018007001e) (ReplayFast.packedGroup 2 0x580090006001c000801700210006002800300020df44564001800a00044574007800a000400340098006006a003c065122d000e000800b000600140048007008e0182004c00302f2009a001c00b0d62005400183ab0ba20024498863500b2007c00740098002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32019 : (runProg 6 (evenMask 217) (s32019,get4 s32019 0) p32019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h45 h46 h54 h63 h64 h84 h94 h96 h100 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u48 := (R u62 (R u46 (R u45 Z2351 45) 46) 62)
  have u42 := (R u62 (R u46 (R u45 Z2354 45) 46) 62)
  have u38 := (R u62 (R u46 (R u45 Z2356 45) 46) 62)
  have u14 := (R u62 (R u46 (R u45 Z2358 45) 46) 62)
  have good : Claims4 f s32019 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4176 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z740 71),(R Z5490 u48 48),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1744,Z7198,Z1744,Z1744⟩,Z2821⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4811,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z967 u84 84),Z6004,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1974 u110 110),Z7436,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z365 71),(R Z5073 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1149 7),Z6324,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2212,Z7779,Z2212,Z2212⟩,Z3428⟩,⟨⟨Z550,(R Z5278 u48 48),Z550,Z550⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6700,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R Z2504 u110 110),Z3741⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4402,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z805 u96 96),(R (R (R Z5710 u38 38) u42 42) u48 48),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R Z1790 u36 36),Z7260,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R Z2877 u127 127)⟩,⟨⟨Z292,(R Z4886 u48 48),Z292,Z292⟩,⟨Z1032,Z6080,Z1032,Z1032⟩,⟨(R u71 Z2012 71),Z7497,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨(R u65 Z428 65),(R Z5099 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1200 32),Z6408,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2252,Z7819,Z2252,Z2252⟩,Z3509⟩,⟨⟨Z573,Z5321,Z573,Z573⟩,⟨Z1487,Z6817,Z1487,Z1487⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3826⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4751 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z854 65),(R (R Z5772 u42 42) u48 48),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1853 100),Z7302,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z316 7),(R (R Z4942 u14 14) u42 42),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1075,Z6172,Z1075,Z1075⟩,⟨Z2059,Z7623,Z2059,Z2059⟩,Z3322⟩,⟨⟨Z481,(R Z5162 u84 84),Z481,Z481⟩,⟨(R u121 Z1271 121),Z6484,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u100 Z2283 100),Z3591⟩,⟨⟨(R u45 Z618 45),(R Z5397 u48 48),(R u45 Z618 45),(R u45 Z618 45)⟩,⟨Z1591,Z6953,Z1591,Z1591⟩,(R u116 Z2693 116),Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4782,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z911 u84 84),(R Z5847 u48 48),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1898,Z7372,Z1898,Z1898⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z333 71),(R (R Z5019 u14 14) u42 42),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1121,Z6248,Z1121,Z1121⟩,⟨(R u121 Z2119 121),Z7702,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3376⟩,⟨⟨Z519,(R Z5201 u48 48),Z519,Z519⟩,⟨(R u28 Z1346 28),Z6612,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2434,Z3649⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5454 u38 38) u42 42),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1692 65),Z7124,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2746,(R (R Z4096 u14 14) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4248,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z748 71),Z5499,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1752 100),Z7218,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u63 Z2830 63)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4856 u38 38),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z972 28),Z6020,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1981 7),Z7441,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z369 71),(R Z5082 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1165 71),Z6340,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2225,Z7790,Z2225,Z2225⟩,Z3445⟩,⟨⟨(R u28 Z554 28),(R Z5295 u48 48),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6739,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,(R u57 Z2518 57),Z3776⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4516 u38 38) u42 42),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z810 u96 96),(R (R Z5734 u38 38) u48 48),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u100 Z1794 100),Z7265,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨Z296,Z4901,Z296,Z296⟩,⟨Z1047,Z6104,Z1047,Z1047⟩,⟨(R u71 Z2019 71),Z7518,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z461 u14 14),(R Z5111 u84 84),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R Z1229 u84 84) u96 96),Z6428,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2271,Z7826,Z2271,Z2271⟩,Z3522⟩,⟨⟨Z579,Z5325,Z579,Z579⟩,⟨(R Z1498 u94 94),Z6838,(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u116 Z2602 116),Z3830⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4757 u38 38) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z875,(R Z5784 u42 42),Z875,Z875⟩,⟨(R u116 (R u100 Z1858 100) 116),Z7309,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z320 71),(R (R Z4956 u14 14) u42 42),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1082,Z6188,Z1082,Z1082⟩,⟨(R u100 Z2068 100),Z7639,(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z3328⟩,⟨⟨Z485,(R (R Z5175 u48 48) u84 84),Z485,Z485⟩,⟨(R u121 Z1279 121),Z6512,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2287,Z3614⟩,⟨⟨Z646,(R Z5401 u48 48),Z646,Z646⟩,⟨(R (R Z1604 u96 96) u127 127),Z6978,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u116 (R u100 Z2698 100) 116),Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4793,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z915,Z5866,Z915,Z915⟩,⟨Z1920,Z7379,Z1920,Z1920⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z337 7),(R Z5047 u14 14),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1127 u94 94),Z6268,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2171,Z7714,Z2171,Z2171⟩,Z3384⟩,⟨⟨Z529,Z5208,Z529,Z529⟩,⟨Z1378,Z6636,Z1378,Z1378⟩,(R (R Z2451 u109 109) u127 127),Z3670⟩,⟨⟨(R u7 Z710 7),(R Z5460 u38 38),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),Z7163,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2769,(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4308,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z758,(R Z5537 u38 38),Z758,Z758⟩,⟨Z1756,Z7240,Z1756,Z1756⟩,(R u63 Z2842 63)⟩,⟨⟨(R Z268 u14 14),(R Z4864 u42 42),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u28 Z978 28),Z6040,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1990 7),Z7463,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u116 Z3114 116)⟩,⟨⟨(R u1 Z392 1),(R Z5086 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),Z6360,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2233,Z7802,Z2233,Z2233⟩,Z3489⟩,⟨⟨(R u28 Z558 28),Z5301,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z6760,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,(R u121 Z2544 121),Z3787⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4666 u48 48),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z823 1),(R Z5750 u38 38),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1805,Z7277,Z1805,Z1805⟩,(R u116 Z2910 116)⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4911 u14 14) u42 42) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1056,Z6124,Z1056,Z1056⟩,⟨Z2024,Z7553,Z2024,Z2024⟩,(R u126 Z3302 126)⟩,⟨⟨Z469,(R (R Z5144 u38 38) u84 84),Z469,Z469⟩,⟨(R (R Z1233 u84 84) u96 96),Z6448,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2275,Z7833,Z2275,Z2275⟩,Z3528⟩,⟨⟨Z590,(R Z5371 u38 38),Z590,Z590⟩,⟨(R u63 (R u32 Z1557 32) 63),Z6880,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,(R Z2635 u52 52),Z3858⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4763 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z885,(R Z5798 u48 48),Z885,Z885⟩,⟨(R u100 Z1862 100),Z7339,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z325 71),(R (R Z4968 u14 14) u38 38),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6212,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2072,Z7666,Z2072,Z2072⟩,Z3351⟩,⟨⟨Z490,(R Z5184 u84 84),Z490,Z490⟩,⟨(R u28 Z1302 28),Z6572,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u46 (R u45 Z2299 45) 46),Z3632⟩,⟨⟨(R Z651 u109 109),(R Z5420 u38 38),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u32 Z1614 32),Z7017,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u116 (R u100 Z2706 100) 116),(R Z3976 u14 14)⟩⟩,⟨⟨⟨Z162,Z4797,Z162,Z162⟩,⟨Z940,Z5964,Z940,Z940⟩,⟨Z1951,Z7387,Z1951,Z1951⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u7 Z341 7),(R Z5058 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1135 7),Z6284,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2186,Z7723,Z2186,Z2186⟩,Z3390⟩,⟨⟨Z541,(R Z5224 u38 38),Z541,Z541⟩,⟨(R Z1388 u92 92),Z6656,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2487,Z3692⟩,⟨⟨(R u7 Z719 7),(R Z5468 u42 42),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z7173,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,(R u126 Z2806 126),(R (R Z4152 u42 42) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4350,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z795,(R Z5568 u48 48),Z795,Z795⟩,⟨Z1765,Z7245,Z1765,Z1765⟩,(R Z2872 u127 127)⟩,⟨⟨Z287,Z4874,Z287,Z287⟩,⟨(R u28 Z987 28),Z6056,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1996 7),Z7478,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u65 Z421 65),(R (R Z5095 u48 48) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1187 32),Z6384,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2239,Z7811,Z2239,Z2239⟩,Z3501⟩,⟨⟨(R u28 Z563 28),Z5308,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1447,Z6802,Z1447,Z1447⟩,(R u121 Z2551 121),Z3806⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4716,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z847 65),(R (R Z5768 u42 42) u48 48),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z7289,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R u116 Z2917 116)⟩,⟨⟨(R u7 Z310 7),(R (R Z4919 u14 14) u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1070,Z6148,Z1070,Z1070⟩,⟨(R (R Z2054 u38 38) u48 48),Z7584,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,Z3318⟩,⟨⟨Z476,(R (R Z5153 u42 42) u84 84),Z476,Z476⟩,⟨(R u57 Z1248 57),Z6468,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2279 100),Z7841,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3546⟩,⟨⟨(R Z597 u92 92),(R Z5379 u42 42),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u63 Z1566 63),Z6912,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u116 Z2648 116),Z3862⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4768,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z907,(R Z5841 u48 48),Z907,Z907⟩,⟨Z1871,Z7348,Z1871,Z1871⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z329 71),(R (R Z5007 u14 14) u38 38),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1108,Z6232,Z1108,Z1108⟩,⟨Z2083,Z7678,Z2083,Z2083⟩,Z3357⟩,⟨⟨Z514,(R Z5190 u84 84),Z514,Z514⟩,⟨(R (R Z1337 u92 92) u94 94),Z6588,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,Z2401,Z3642⟩,⟨⟨Z689,Z5426,Z689,Z689⟩,⟨(R u1 Z1663 1),Z7042,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2740 u54 54) u61 61),Z4028⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4807,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z958,Z5980,Z958,Z958⟩,⟨Z1963,Z7392,Z1963,Z1963⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u71 Z361 71),(R Z5068 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),Z6304,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2194,Z7731,Z2194,Z2194⟩,Z3422⟩,⟨⟨Z546,(R Z5271 u42 42),Z546,Z546⟩,⟨(R Z1392 u92 92),Z6676,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2500,Z3729⟩,⟨⟨(R u7 Z725 7),(R Z5474 u48 48),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1739 100),Z7187,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u126 Z2813 126),(R Z4168 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4178 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z742 71),(R Z5491 u48 48),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1749 100),Z7199,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2825⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4822,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z968 u84 84),Z6008,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1975 u110 110),Z7437,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z366 71),(R (R Z5077 u38 38) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1158 71),Z6328,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2219,Z7781,Z2219,Z2219⟩,Z3430⟩,⟨⟨Z551,(R Z5292 u48 48),Z551,Z551⟩,⟨(R u32 (R u28 Z1400 28) 32),Z6708,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,(R Z2506 u110 110),Z3756⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4406,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z807 u96 96),(R (R Z5714 u38 38) u42 42),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1791,Z7261,Z1791,Z1791⟩,Z2878⟩,⟨⟨Z293,(R Z4887 u48 48),Z293,Z293⟩,⟨Z1038,Z6084,Z1038,Z1038⟩,⟨(R u71 Z2013 71),Z7506,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u63 Z3228 63)⟩,⟨⟨(R u65 Z430 65),(R Z5100 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1202 32),Z6416,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R (R Z2268 u36 36) u42 42) u48 48),Z7822,(R (R (R Z2268 u36 36) u42 42) u48 48),(R (R (R Z2268 u36 36) u42 42) u48 48)⟩,Z3517⟩,⟨⟨Z574,Z5322,Z574,Z574⟩,⟨(R Z1495 u94 94),Z6818,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R (R Z2585 u54 54) u58 58),Z3827⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4752 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z856 65),(R Z5779 u42 42),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z7304,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z317 7),(R (R Z4945 u14 14) u48 48),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1076,Z6176,Z1076,Z1076⟩,⟨(R u100 Z2061 100),Z7629,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3324⟩,⟨⟨Z482,(R (R Z5172 u48 48) u84 84),Z482,Z482⟩,⟨(R u121 Z1274 121),Z6492,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2284,Z3594⟩,⟨⟨(R Z620 u14 14),(R Z5398 u48 48),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R Z1601 u96 96) u127 127),Z6955,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R u116 Z2694 116),Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4784,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z912 u84 84),(R Z5848 u48 48),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1900,Z7376,Z1900,Z1900⟩,(R u121 Z2962 121)⟩,⟨⟨Z334,(R (R Z5038 u14 14) u48 48),Z334,Z334⟩,⟨(R Z1123 u94 94),Z6252,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2123 121),Z7708,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3378⟩,⟨⟨Z522,Z5203,Z522,Z522⟩,⟨(R u28 Z1347 28),Z6620,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R (R Z2448 u109 109) u127 127),Z3651⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5455 u38 38),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1694 65),Z7141,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2758,(R Z4116 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4286 u48 48),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z749 71),Z5503,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1753 100),Z7223,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u63 Z2836 63)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4857 u38 38),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z973,Z6028,Z973,Z973⟩,⟨(R u7 Z1984 7),Z7443,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u71 Z370 71),(R Z5083 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1167 71),Z6348,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2226,Z7793,Z2226,Z2226⟩,Z3469⟩,⟨⟨Z555,(R Z5296 u48 48),Z555,Z555⟩,⟨(R u32 (R u28 Z1406 28) 32),Z6744,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,(R u121 Z2538 121),Z3778⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4595 u48 48),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z811,(R (R Z5735 u38 38) u48 48),Z811,Z811⟩,⟨(R u100 Z1796 100),Z7267,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z298,(R (R Z4904 u14 14) u84 84),Z298,Z298⟩,⟨Z1049,Z6108,Z1049,Z1049⟩,⟨(R u71 Z2021 71),Z7519,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z5112 u84 84),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R (R Z1230 u84 84) u96 96),Z6432,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2272,Z7827,Z2272,Z2272⟩,Z3524⟩,⟨⟨Z581,(R (R Z5366 u38 38) u48 48),Z581,Z581⟩,⟨Z1553,Z6852,Z1553,Z1553⟩,Z2611,Z3835⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4758 u42 42) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z877,(R Z5786 u42 42),Z877,Z877⟩,⟨(R u100 Z1859 100),Z7328,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z321 71),(R Z4961 u14 14),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1088,Z6192,Z1088,Z1088⟩,⟨(R u100 Z2069 100),Z7656,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3333⟩,⟨⟨Z486,(R (R Z5176 u48 48) u84 84),Z486,Z486⟩,⟨(R u121 Z1280 121),Z6516,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u100 Z2288 100),Z3615⟩,⟨⟨(R Z647 u109 109),Z5406,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R Z1605 u127 127),Z6985,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u116 (R u100 Z2700 100) 116),Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4794,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z916 u84 84),Z5869,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R Z1921 u109 109),Z7382,(R Z1921 u109 109),(R Z1921 u109 109)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z338 7),(R Z5048 u14 14),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1128 u94 94),Z6272,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2177,Z7715,Z2177,Z2177⟩,Z3385⟩,⟨⟨Z535,(R Z5212 u42 42),Z535,Z535⟩,⟨Z1381,Z6640,Z1381,Z1381⟩,(R Z2452 u127 127),Z3689⟩,⟨⟨(R u7 Z713 7),(R Z5462 u38 38),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),Z7166,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2770,(R Z4132 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4313,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z780 u14 14) u48 48),(R Z5538 u38 38),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1757,Z7241,Z1757,Z1757⟩,Z2854⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4865 u42 42),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u28 Z981 28),Z6044,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1992 7),Z7469,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z3120 u92 92)⟩,⟨⟨(R u1 Z398 1),(R Z5088 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),Z6368,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2236,Z7804,Z2236,Z2236⟩,Z3495⟩,⟨⟨(R u28 Z560 28),Z5304,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z6775,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,(R u121 Z2547 121),Z3801⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4686,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z840 65),(R (R Z5754 u42 42) u48 48),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1817,Z7283,Z1817,Z1817⟩,(R u116 Z2911 116)⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4914 u14 14) u48 48) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1058,Z6128,Z1058,Z1058⟩,⟨Z2030,Z7563,Z2030,Z2030⟩,(R u126 Z3304 126)⟩,⟨⟨Z470,(R (R Z5146 u38 38) u84 84),Z470,Z470⟩,⟨(R (R Z1234 u84 84) u96 96),Z6452,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u100 Z2276 100),Z7836,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3530⟩,⟨⟨Z594,(R Z5373 u42 42),Z594,Z594⟩,⟨(R u32 Z1558 32),Z6902,(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R u116 Z2643 116),Z3859⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4764 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z895,(R Z5799 u48 48),Z895,Z895⟩,⟨(R u116 (R u100 Z1863 100) 116),Z7340,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R u121 Z2954 121)⟩,⟨⟨(R u71 Z326 71),(R Z4976 u14 14),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6216,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u100 Z2073 100),Z7668,(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z3352⟩,⟨⟨Z491,(R Z5185 u84 84),Z491,Z491⟩,⟨(R (R Z1313 u30 30) u58 58),Z6576,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u46 (R u45 Z2304 45) 46),Z3633⟩,⟨⟨Z679,Z5422,Z679,Z679⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7021,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R u116 (R u100 Z2709 100) 116),(R Z3978 u84 84)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4799,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z941,Z5968,Z941,Z941⟩,⟨Z1954,Z7388,Z1954,Z1954⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z342 7),(R Z5059 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),Z6292,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2187 u110 110),Z7726,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3412⟩,⟨⟨Z543,(R (R Z5261 u38 38) u48 48),Z543,Z543⟩,⟨(R Z1389 u92 92),Z6660,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2489,Z3694⟩,⟨⟨(R u7 Z720 7),(R Z5469 u42 42),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1735 u36 36) u38 38),Z7177,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u126 Z2807 126),(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4358,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z797,Z5577,Z797,Z797⟩,⟨(R Z1787 u36 36),Z7247,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R Z2873 u127 127)⟩,⟨⟨Z289,(R Z4883 u48 48),Z289,Z289⟩,⟨(R Z993 u52 52),Z6060,(R Z993 u52 52),(R Z993 u52 52)⟩,⟨(R u7 Z1997 7),Z7479,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u65 Z422 65),(R Z5096 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1193 32),Z6392,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2240,Z7812,Z2240,Z2240⟩,Z3503⟩,⟨⟨Z564,Z5310,Z564,Z564⟩,⟨Z1461,Z6806,Z1461,Z1461⟩,Z2556,Z3808⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4722,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z849 65),(R (R Z5769 u42 42) u48 48),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1848 100),Z7291,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u116 Z2921 116)⟩,⟨⟨(R u7 Z311 7),(R Z4928 u14 14),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1072,Z6152,Z1072,Z1072⟩,⟨(R (R Z2055 u36 36) u48 48),Z7587,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,Z3319⟩,⟨⟨Z478,(R (R Z5154 u42 42) u84 84),Z478,Z478⟩,⟨(R u121 Z1265 121),Z6472,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2280,Z7843,Z2280,Z2280⟩,Z3550⟩,⟨⟨(R Z598 u92 92),(R Z5380 u42 42),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u63 Z1568 63),Z6918,(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R u116 Z2649 116),Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4774 u42 42),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z908,(R Z5843 u48 48),Z908,Z908⟩,⟨(R u45 Z1885 45),Z7349,(R u45 Z1885 45),(R u45 Z1885 45)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u71 Z330 71),(R (R Z5010 u14 14) u38 38),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1109,Z6236,Z1109,Z1109⟩,⟨(R u57 (R u45 Z2095 45) 57),Z7684,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,Z3372⟩,⟨⟨Z515,Z5193,Z515,Z515⟩,⟨(R Z1339 u94 94),Z6592,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u63 (R u45 Z2413 45) 63),Z3644⟩,⟨⟨(R Z699 u94 94),Z5427,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1666 1),Z7044,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2741 u54 54) u61 61),Z4042⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4808,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z961,Z5984,Z961,Z961⟩,⟨Z1966,Z7394,Z1966,Z1966⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z362 71),(R Z5069 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1145 7),Z6308,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2196,Z7772,Z2196,Z2196⟩,Z3424⟩,⟨⟨Z547,(R Z5273 u42 42),Z547,Z547⟩,⟨Z1393,Z6680,Z1393,Z1393⟩,(R Z2501 u110 110),Z3733⟩,⟨⟨(R u71 Z733 71),Z5477,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1740 100),Z7191,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u126 Z2815 126),(R Z4170 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4182 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z745 71),(R Z5492 u48 48),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1750 100),Z7201,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2826⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4849 u38 38) u42 42),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z969,Z6012,Z969,Z969⟩,⟨(R Z1976 u110 110),Z7439,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z367 71),(R (R Z5078 u42 42) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1161 71),Z6332,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2220,Z7783,Z2220,Z2220⟩,Z3441⟩,⟨⟨(R u28 Z552 28),(R Z5293 u48 48),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z6727,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,(R u57 Z2509 57),Z3763⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4408,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z808 u96 96),(R (R Z5715 u38 38) u42 42),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1792 100),Z7262,(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2888⟩,⟨⟨Z294,Z4892,Z294,Z294⟩,⟨Z1044,Z6092,Z1044,Z1044⟩,⟨(R u71 Z2016 71),Z7508,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u65 Z431 65),(R (R Z5108 u48 48) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1205,Z6420,Z1205,Z1205⟩,⟨Z2269,Z7823,Z2269,Z2269⟩,Z3519⟩,⟨⟨Z576,Z5323,Z576,Z576⟩,⟨(R Z1496 u94 94),Z6833,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3828⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4753 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z859,(R Z5780 u42 42),Z859,Z859⟩,⟨(R u116 (R u100 Z1856 100) 116),Z7306,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z318 71),(R Z4950 u14 14),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1077,Z6180,Z1077,Z1077⟩,⟨Z2064,Z7634,Z2064,Z2064⟩,Z3325⟩,⟨⟨Z483,(R (R Z5173 u48 48) u84 84),Z483,Z483⟩,⟨(R u121 Z1276 121),Z6500,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u100 Z2285 100),Z3596⟩,⟨⟨Z628,(R Z5399 u48 48),Z628,Z628⟩,⟨(R (R Z1602 u96 96) u127 127),Z6975,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R u116 (R u100 Z2695 100) 116),Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4789 u42 42),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z913 u84 84),(R Z5850 u48 48),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1903,Z7377,Z1903,Z1903⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z335 7),(R (R Z5040 u14 14) u48 48),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1124 u94 94),Z6260,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2125 121),Z7711,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3380⟩,⟨⟨Z525,Z5204,Z525,Z525⟩,⟨(R u28 Z1349 28),Z6628,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R Z2449 u109 109),Z3663⟩,⟨⟨Z705,(R (R Z5457 u38 38) u48 48),Z705,Z705⟩,⟨(R u65 Z1695 65),Z7144,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2766,(R Z4126 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4292,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z751 71),Z5504,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1754 100),Z7227,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2837⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4861 u42 42) u48 48),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z975 28),Z6032,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1986 7),Z7457,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3071⟩,⟨⟨Z387,(R Z5084 u84 84),Z387,Z387⟩,⟨(R u71 Z1169 71),Z6352,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2228,Z7795,Z2228,Z2228⟩,Z3471⟩,⟨⟨(R u28 Z556 28),Z5299,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z6749,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,(R u121 Z2541 121),Z3783⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4603,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),(R (R Z5736 u38 38) u48 48),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1797 100),Z7271,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z302 7),(R (R Z4905 u14 14) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1050,Z6112,Z1050,Z1050⟩,⟨(R u71 Z2022 71),Z7535,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R (R Z5138 u38 38) u42 42) u84 84),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R Z1231 u84 84),Z6436,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u100 Z2273 100),Z7829,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3525⟩,⟨⟨Z583,(R Z5369 u38 38),Z583,Z583⟩,⟨(R u32 Z1554 32),Z6859,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2613,Z3837⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4761 u48 48) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z879,(R Z5796 u48 48),Z879,Z879⟩,⟨(R u116 (R u100 Z1860 100) 116),Z7336,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R u121 Z2950 121)⟩,⟨⟨(R u71 Z322 71),(R Z4963 u14 14),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6200,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2070,Z7659,Z2070,Z2070⟩,Z3335⟩,⟨⟨Z487,(R Z5181 u84 84),Z487,Z487⟩,⟨Z1288,Z6524,Z1288,Z1288⟩,Z2291,Z3616⟩,⟨⟨(R Z649 u109 109),Z5409,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6988,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R u116 Z2703 116),Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4795,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,Z5956,Z917,Z917⟩,⟨(R Z1922 u109 109),Z7383,(R Z1922 u109 109),(R Z1922 u109 109)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z339 7),(R Z5051 u14 14),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1129,Z6276,Z1129,Z1129⟩,⟨(R Z2183 u110 110),Z7717,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3386⟩,⟨⟨Z538,(R Z5215 u48 48),Z538,Z538⟩,⟨Z1384,Z6644,Z1384,Z1384⟩,(R (R Z2453 u109 109) u127 127),Z3690⟩,⟨⟨(R u7 Z714 7),(R (R Z5466 u42 42) u48 48),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1706,Z7169,Z1706,Z1706⟩,(R u126 Z2800 126),(R (R Z4148 u38 38) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4334,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z788,(R Z5549 u42 42),Z788,Z788⟩,⟨Z1758,Z7243,Z1758,Z1758⟩,Z2855⟩,⟨⟨(R Z270 u38 38),(R Z4866 u42 42),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z982,Z6048,Z982,Z982⟩,⟨(R u7 Z1993 7),Z7470,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u65 Z415 65),(R (R Z5091 u38 38) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1175 71),Z6376,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2237,Z7808,Z2237,Z2237⟩,Z3498⟩,⟨⟨Z561,Z5305,Z561,Z561⟩,⟨(R u28 Z1414 28),Z6784,(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R u121 Z2548 121),Z3803⟩⟩,⟨⟨⟨Z35,Z4688,Z35,Z35⟩,⟨(R u65 Z843 65),(R Z5758 u42 42),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1845 100),Z7284,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2914⟩,⟨⟨(R u7 Z308 7),(R (R Z4915 u14 14) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1060,Z6136,Z1060,Z1060⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),Z7567,(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z472,(R (R (R Z5150 u42 42) u48 48) u84 84),Z472,Z472⟩,⟨(R u57 Z1239 57),Z6460,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u100 Z2277 100),Z7837,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3534⟩,⟨⟨(R Z595 u92 92),(R (R Z5375 u42 42) u48 48),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z6906,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,(R u116 Z2645 116),Z3860⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4765 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z897,(R Z5800 u48 48),Z897,Z897⟩,⟨(R u116 (R u100 Z1864 100) 116),Z7342,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5002 u14 14) u38 38) u42 42),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1103,Z6220,Z1103,Z1103⟩,⟨(R u100 Z2074 100),Z7669,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3353⟩,⟨⟨Z493,(R Z5187 u84 84),Z493,Z493⟩,⟨Z1322,Z6580,Z1322,Z1322⟩,(R u45 Z2310 45),Z3635⟩,⟨⟨Z680,(R Z5424 u48 48),Z680,Z680⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z7024,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R u116 (R Z2714 u84 84) 116),(R Z3980 u84 84)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4803 u42 42),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z942,Z5972,Z942,Z942⟩,⟨Z1957,Z7389,Z1957,Z1957⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u7 Z343 7),(R (R Z5063 u42 42) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1139 7),Z6296,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2188 u110 110),Z7727,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3413⟩,⟨⟨Z544,(R Z5266 u38 38),Z544,Z544⟩,⟨(R Z1390 u92 92),Z6664,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2490,Z3696⟩,⟨⟨(R u7 Z722 7),(R Z5470 u42 42),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1736 u36 36) u42 42),Z7179,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R u126 Z2809 126),(R (R Z4162 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4362,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z799,Z5578,Z799,Z799⟩,⟨(R Z1788 u36 36),Z7257,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2875 u127 127)⟩,⟨⟨Z290,(R Z4884 u48 48),Z290,Z290⟩,⟨Z1023,Z6068,Z1023,Z1023⟩,⟨(R u71 Z2007 71),Z7482,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u65 Z424 65),(R Z5097 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1195,Z6400,Z1195,Z1195⟩,⟨Z2241,Z7814,Z2241,Z2241⟩,Z3505⟩,⟨⟨(R u28 Z565 28),(R Z5317 u42 42),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6812,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2560,Z3809⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4733 u14 14) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z851 65),(R (R Z5770 u42 42) u48 48),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z7296,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,(R u116 Z2923 116)⟩,⟨⟨(R u7 Z314 7),(R Z4931 u14 14),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1073,Z6160,Z1073,Z1073⟩,⟨(R u100 Z2057 100),Z7601,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3320⟩,⟨⟨Z479,(R (R Z5155 u42 42) u84 84),Z479,Z479⟩,⟨(R u121 Z1268 121),Z6476,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2281,Z7845,Z2281,Z2281⟩,Z3566⟩,⟨⟨Z599,(R Z5383 u48 48),Z599,Z599⟩,⟨(R u63 Z1569 63),Z6925,(R u63 Z1569 63),(R u63 Z1569 63)⟩,Z2658,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4777 u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z909,(R Z5844 u48 48),Z909,Z909⟩,⟨(R u45 Z1888 45),Z7366,(R u45 Z1888 45),(R u45 Z1888 45)⟩,(R u121 Z2959 121)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5014 u14 14) u42 42) u48 48),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1114,Z6240,Z1114,Z1114⟩,⟨(R u121 Z2112 121),Z7700,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3373⟩,⟨⟨Z517,Z5194,Z517,Z517⟩,⟨(R (R Z1340 u92 92) u94 94),Z6600,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R u63 (R u45 Z2417 45) 63),Z3645⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5428,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u1 Z1672 1),Z7049,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2743 u54 54) u61 61),Z4044⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4809,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z964 u84 84),Z5988,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1971 u110 110),Z7396,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z363 71),(R Z5070 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1146 7),Z6316,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2198,Z7775,Z2198,Z2198⟩,Z3425⟩,⟨⟨Z548,(R Z5274 u42 42),Z548,Z548⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6688,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R Z2502 u110 110),Z3735⟩,⟨⟨(R u71 Z736 71),(R Z5488 u48 48),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1741 100),Z7193,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u126 Z2816 126),(R Z4171 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4184 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z746 71),Z5497,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1751 100),Z7212,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u63 Z2827 63)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4852 u38 38) u48 48),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z971,Z6016,Z971,Z971⟩,⟨Z1977,Z7440,Z1977,Z1977⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z368 71),(R (R Z5081 u48 48) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1163 71),Z6336,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2222,Z7787,Z2222,Z2222⟩,Z3443⟩,⟨⟨Z553,(R Z5294 u48 48),Z553,Z553⟩,⟨(R u28 Z1404 28),Z6731,(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R u57 Z2512 57),Z3775⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4416,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z809 u96 96),(R (R Z5718 u38 38) u48 48),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u100 Z1793 100),Z7264,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨Z295,Z4899,Z295,Z295⟩,⟨Z1046,Z6100,Z1046,Z1046⟩,⟨(R u71 Z2018 71),Z7516,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z440,(R Z5110 u84 84),Z440,Z440⟩,⟨Z1224,Z6424,Z1224,Z1224⟩,⟨(R u100 Z2270 100),Z7824,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3521⟩,⟨⟨Z577,Z5324,Z577,Z577⟩,⟨(R Z1497 u94 94),Z6835,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u116 Z2599 116),Z3829⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4754 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z864,(R Z5783 u42 42),Z864,Z864⟩,⟨(R u100 Z1857 100),Z7308,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z319 71),(R (R Z4955 u14 14) u38 38),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1079,Z6184,Z1079,Z1079⟩,⟨(R u100 Z2067 100),Z7636,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3326⟩,⟨⟨Z484,(R (R Z5174 u48 48) u84 84),Z484,Z484⟩,⟨(R u121 Z1277 121),Z6508,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u100 Z2286 100),Z3613⟩,⟨⟨Z631,(R Z5400 u48 48),Z631,Z631⟩,⟨(R (R Z1603 u96 96) u127 127),Z6976,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R u116 Z2697 116),Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4792 u48 48),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z914 u84 84),Z5864,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1919 u109 109),Z7378,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u121 Z2964 121)⟩,⟨⟨(R u7 Z336 7),(R Z5045 u14 14),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1126 u94 94),Z6264,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2131 u109 109),Z7713,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3382⟩,⟨⟨Z526,Z5205,Z526,Z526⟩,⟨Z1358,Z6632,Z1358,Z1358⟩,(R (R Z2450 u109 109) u127 127),Z3665⟩,⟨⟨(R u7 Z707 7),(R Z5459 u38 38),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),Z7157,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2767,(R Z4128 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4306,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z754,Z5506,Z754,Z754⟩,⟨Z1755,Z7239,Z1755,Z1755⟩,(R u63 Z2839 63)⟩,⟨⟨Z247,(R Z4862 u42 42),Z247,Z247⟩,⟨Z976,Z6036,Z976,Z976⟩,⟨(R u7 Z1987 7),Z7458,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u1 Z389 1),(R Z5085 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),Z6356,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2230,Z7798,Z2230,Z2230⟩,Z3472⟩,⟨⟨Z557,Z5300,Z557,Z557⟩,⟨(R u32 (R u28 Z1411 28) 32),Z6755,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,(R u121 Z2542 121),Z3784⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4614,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),(R Z5748 u38 38),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1799 100),Z7273,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u116 Z2905 116)⟩,⟨⟨(R u7 Z303 7),(R (R Z4906 u14 14) u84 84),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1054,Z6120,Z1054,Z1054⟩,⟨(R u71 Z2023 71),Z7542,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3301 126)⟩,⟨⟨Z467,(R (R (R Z5141 u38 38) u48 48) u84 84),Z467,Z467⟩,⟨(R Z1232 u96 96),Z6440,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2274,Z7831,Z2274,Z2274⟩,Z3527⟩,⟨⟨Z587,(R Z5370 u38 38),Z587,Z587⟩,⟨(R u32 Z1555 32),Z6874,(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2632,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4762 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z882,(R Z5797 u48 48),Z882,Z882⟩,⟨(R u116 (R u100 Z1861 100) 116),Z7338,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z324 71),(R Z4964 u14 14),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6208,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2071,Z7660,Z2071,Z2071⟩,Z3341⟩,⟨⟨Z488,(R Z5183 u84 84),Z488,Z488⟩,⟨(R u28 Z1290 28),Z6532,(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R u46 (R u45 Z2297 45) 46),Z3620⟩,⟨⟨(R Z650 u109 109),Z5413,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7005,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R u116 (R u100 Z2704 100) 116),Z3918⟩⟩,⟨⟨⟨Z141,Z4796,Z141,Z141⟩,⟨Z938,Z5960,Z938,Z938⟩,⟨(R Z1923 u109 109),Z7384,(R Z1923 u109 109),(R Z1923 u109 109)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z340 7),(R Z5057 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),Z6280,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2185 u110 110),Z7719,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3388⟩,⟨⟨Z540,Z5220,Z540,Z540⟩,⟨Z1385,Z6652,Z1385,Z1385⟩,Z2485,Z3691⟩,⟨⟨(R u7 Z716 7),(R Z5467 u42 42),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,Z7171,Z1712,Z1712⟩,(R u126 Z2803 126),(R (R Z4150 u42 42) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4342 u48 48),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z791,(R Z5552 u48 48),Z791,Z791⟩,⟨Z1763,Z7244,Z1763,Z1763⟩,Z2858⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R Z4869 u48 48),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R u28 Z984 28),Z6052,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1995 7),Z7473,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u65 Z418 65),(R (R Z5092 u42 42) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,Z6380,Z1182,Z1182⟩,⟨Z2238,Z7809,Z2238,Z2238⟩,Z3500⟩,⟨⟨(R u28 Z562 28),Z5307,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1418 28),Z6789,(R u28 Z1418 28),(R u28 Z1418 28)⟩,(R u121 Z2550 121),Z3805⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4702,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z845 65),(R Z5759 u42 42),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1846 100),Z7286,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u116 Z2916 116)⟩,⟨⟨(R u7 Z309 7),(R (R Z4918 u14 14) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1067,Z6144,Z1067,Z1067⟩,⟨(R (R Z2053 u36 36) u38 38),Z7582,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,Z3317⟩,⟨⟨Z473,(R (R Z5151 u42 42) u84 84),Z473,Z473⟩,⟨(R u57 Z1242 57),Z6464,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2278,Z7839,Z2278,Z2278⟩,Z3545⟩,⟨⟨(R Z596 u92 92),(R Z5378 u42 42),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u63 (R u32 Z1563 32) 63),Z6910,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,(R u116 Z2646 116),Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4766 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z899,(R Z5839 u48 48),Z899,Z899⟩,⟨(R u100 Z1866 100),Z7346,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5005 u14 14) u38 38) u48 48),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1105,Z6224,Z1105,Z1105⟩,⟨Z2076,Z7672,Z2076,Z2076⟩,Z3355⟩,⟨⟨Z503,(R Z5188 u84 84),Z503,Z503⟩,⟨(R (R Z1336 u92 92) u94 94),Z6584,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R (R u45 Z2321 45) u61 61),Z3637⟩,⟨⟨Z683,Z5425,Z683,Z683⟩,⟨Z1659,Z7033,Z1659,Z1659⟩,Z2735,(R Z4024 u48 48)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4806 u48 48),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z943,Z5976,Z943,Z943⟩,⟨Z1962,Z7391,Z1962,Z1962⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u7 Z344 7),(R (R Z5066 u48 48) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),Z6300,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2189,Z7729,Z2189,Z2189⟩,Z3415⟩,⟨⟨Z545,(R (R Z5270 u42 42) u48 48),Z545,Z545⟩,⟨(R Z1391 u92 92),Z6672,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2498,Z3722⟩,⟨⟨(R u7 Z723 7),(R Z5471 u42 42),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1738 u36 36) u38 38) u42 42),Z7183,(R (R (R Z1738 u36 36) u38 38) u42 42),(R (R (R Z1738 u36 36) u38 38) u42 42)⟩,(R u126 Z2812 126),(R (R Z4164 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4380 u38 38),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z802,Z5581,Z802,Z802⟩,⟨(R Z1789 u36 36),Z7258,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R Z2876 u127 127)⟩,⟨⟨Z291,(R Z4885 u48 48),Z291,Z291⟩,⟨Z1025,Z6076,Z1025,Z1025⟩,⟨(R u71 Z2010 71),Z7485,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u65 Z427 65),(R Z5098 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1197 32),Z6404,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2242,Z7818,Z2242,Z2242⟩,Z3508⟩,⟨⟨(R u28 Z566 28),(R Z5320 u48 48),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6814,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3823⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4735 u14 14),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z853 65),(R (R Z5771 u42 42) u48 48),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z7298,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,Z2928⟩,⟨⟨(R u7 Z315 7),(R (R Z4941 u14 14) u38 38),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1074,Z6168,Z1074,Z1074⟩,⟨Z2058,Z7602,Z2058,Z2058⟩,Z3321⟩,⟨⟨Z480,(R Z5161 u84 84),Z480,Z480⟩,⟨(R u121 Z1270 121),Z6480,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u100 Z2282 100),Z7850,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3585⟩,⟨⟨(R u45 Z615 45),Z5386,(R u45 Z615 45),(R u45 Z615 45)⟩,⟨Z1590,Z6931,Z1590,Z1590⟩,Z2665,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4778,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z910,(R Z5845 u48 48),Z910,Z910⟩,⟨(R Z1894 u38 38),Z7370,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u71 Z332 71),(R (R Z5018 u14 14) u42 42),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1115,Z6244,Z1115,Z1115⟩,⟨(R u121 Z2117 121),Z7701,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3375⟩,⟨⟨Z518,(R Z5198 u42 42),Z518,Z518⟩,⟨Z1341,Z6604,Z1341,Z1341⟩,Z2432,Z3647⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5429,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1689 65),Z7073,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2744 u54 54) u61 61),(R Z4058 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4810,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z966 u84 84),Z5996,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1972 u110 110),Z7419,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z364 71),(R Z5071 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1148 7),Z6320,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2207,Z7778,Z2207,Z2207⟩,Z3427⟩,⟨⟨(R u28 Z549 28),(R Z5275 u42 42),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1398 28),Z6692,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R Z2503 u110 110),Z3739⟩,⟨⟨(R u71 Z739 71),(R Z5489 u48 48),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1743,Z7197,Z1743,Z1743⟩,(R u126 Z2818 126),(R Z4174 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32019 ok32019)
