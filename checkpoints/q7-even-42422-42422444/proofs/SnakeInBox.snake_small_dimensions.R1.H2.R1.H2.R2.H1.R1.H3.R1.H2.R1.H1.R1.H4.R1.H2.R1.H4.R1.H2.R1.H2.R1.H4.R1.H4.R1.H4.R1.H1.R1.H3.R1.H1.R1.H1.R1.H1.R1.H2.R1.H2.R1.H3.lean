import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s20133 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981896874993221672) (lf 90117) (lf 90117)) (node (lf 129205167022243) (lf 9150621013826612281444) (lf 129205167022243) (lf 129205167022243)) (node (lf 14027423944) (lf 7453205266386399789082) (lf 14027423944) (lf 14027423944)) (lf 3244301)) (node (node (lf 94568470126724) (lf 100067638165556) (lf 94568470126724) (lf 94568470126724)) (node (lf 101716973740197) (lf 747672309632122888) (lf 101716973740197) (lf 101716973740197)) (node (lf 8120901717) (lf 7969786163542802956324) (lf 8120901717) (lf 8120901717)) (lf 3195205)) (node (node (lf 3825377289) (lf 139650460008506) (lf 3825377289) (lf 3825377289)) (node (lf 140200551866551) (lf 6272586616372495335436) (lf 140200551866551) (lf 140200551866551)) (node (lf 1603336999258325028) (lf 7969930296323065118788) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424627)) (node (node (lf 15235080355) (lf 139653681234026) (lf 15235080355) (lf 15235080355)) (node (lf 57729259970569) (lf 738671709728833556) (lf 57729259970569) (lf 57729259970569)) (lf 139654084813030) (lf 126454307012636))) (node (node (node (lf 1597603) (lf 1144034160575987752) (lf 1597603) (lf 1597603)) (node (lf 97318390292621) (lf 6051198663690790535176) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569923) (lf 909811794104107034) (lf 14698569923) (lf 14698569923)) (lf 3424537)) (node (node (lf 1543675923) (lf 8633995059783214399540) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957911) (lf 7231979435594699227144) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558297154224275530) (lf 792724800862027814) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3490125)) (node (node (lf 12550627475) (lf 117661435084876) (lf 12550627475) (lf 12550627475)) (node (lf 55530505183301) (lf 6789140486433576091660) (lf 55530505183301) (lf 55530505183301)) (lf 15973802210) (lf 12080021515)) (node (node (lf 810742502000967812) (lf 1144024264971386952) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 58829979623499) (lf 7674728321559367811092) (lf 58829979623499) (lf 58829979623499)) (lf 811091) (lf 9150548916650155622428))) (node (node (node (lf 11074117765) (lf 8043591158634331406380) (lf 11074117765) (lf 11074117765)) (node (lf 7449600047) (lf 5903651732698609958920) (lf 7449600047) (lf 7449600047)) (node (lf 118761551593620) (lf 792721502327144480) (lf 118761551593620) (lf 118761551593620)) (lf 3309863)) (node (node (lf 46732801187861) (lf 9150611980239078457396) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639543) (lf 909801898499457032) (lf 8120639543) (lf 8120639543)) (node (lf 69825498701911) (lf 972868785957175334) (lf 69825498701911) (lf 69825498701911)) (lf 3440987)) (node (node (lf 10537361549) (lf 119861129461846) (lf 10537361549) (lf 10537361549)) (node (lf 125908377247941) (lf 5682272796012252938260) (lf 125908377247941) (lf 125908377247941)) (lf 62129454227497) (lf 774704900767809564)) (node (node (lf 126456052375714) (lf 8412697199984778100822) (lf 126456052375714) (lf 126456052375714)) (node (lf 42336231399437) (lf 720658408449245206) (lf 42336231399437) (lf 42336231399437)) (lf 13872496543862660726840) (lf 1080958476085461032))) (node (node (node (lf 13422895236) (lf 128654404042796) (lf 13422895236) (lf 13422895236)) (node (lf 12550840499) (lf 720650714149552136) (lf 12550840499) (lf 12550840499)) (node (lf 1777753) (lf 6494001601647080685604) (lf 1777753) (lf 1777753)) (lf 3424565)) (node (node (lf 118209782145171) (lf 9150539923744552026166) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819325083) (lf 7231790286609372577804) (lf 12819325083) (lf 12819325083)) (node (lf 7181492323) (lf 999900278654812216) (lf 7181492323) (lf 7181492323)) (lf 3457383)) (node (node (lf 1318945) (lf 15435874400) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 6051252713483388846100) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 130857656139978) (lf 810733701276532764)) (node (node (lf 57728185999397) (lf 9150612001129799385178) (lf 57728185999397) (lf 57728185999397)) (node (lf 7449747535) (lf 7969822184643240591382) (lf 7449747535) (lf 7449747535)) (lf 991329) (lf 13422362664)))) (node (node (node (node (lf 155659) (lf 1144026463994478632) (lf 155659) (lf 155659)) (node (lf 1053944578930204834) (lf 9150666050922397696102) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5839167571) (lf 6789140494130157486106) (lf 5839167571) (lf 5839167571)) (lf 3162383)) (node (node (lf 918828892453707908) (lf 112162266251316) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 99517816152213) (lf 747672311913824264) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120901705) (lf 828752498369429540) (lf 8120901705) (lf 8120901705)) (lf 3227975)) (node (node (lf 5972959241) (lf 8634103149472806371386) (lf 5972959241) (lf 5972959241)) (node (lf 1597507) (lf 693631313126834188) (lf 1597507) (lf 1597507)) (node (lf 15369781412) (lf 972891874627551302) (lf 15369781412) (lf 15369781412)) (lf 3252619)) (node (node (lf 1351717) (lf 9150503904843137646664) (lf 1351717) (lf 1351717)) (node (lf 57730333745161) (lf 6494019607249497178132) (lf 57730333745161) (lf 57730333745161)) (lf 62129856913457) (lf 139648446742556))) (node (node (node (lf 2483101701) (lf 1035953265466703912) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 666607516339306504) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531272257522516036) (lf 6789140497428692369440) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3277083)) (node (node (lf 10403094675) (lf 8634031088580233429044) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841239) (lf 855758702970912776) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066955) (lf 7453313359374526644262) (lf 122610245066955) (lf 122610245066955)) (lf 3375445)) (node (node (lf 981886983818403986) (lf 128656551526476) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 97926681079912863791333380) (lf 6789149493632830849036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 62129454243941) (lf 13690830859)) (node (node (lf 8412526040113556504708) (lf 9150639012831959007304) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291233317385788735498) (lf 81370840350740) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1859795) (lf 1116978477548699676))) (node (node (node (lf 13221798021) (lf 9150395803058917769260) (lf 13221798021) (lf 13221798021)) (node (lf 91882494582086001678942224) (lf 6051252706886319079432) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 47834326425623) (lf 8191210140623480274976) (lf 47834326425623) (lf 47834326425623)) (lf 3195179)) (node (node (lf 117110136348821) (lf 9150422830154240180278) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639529) (lf 972852293282758664) (lf 8120639529) (lf 8120639529)) (node (lf 12913288357932668993614) (lf 7969786166841337839658) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3277151)) (node (node (lf 10537312397) (lf 128657222615126) (lf 10537312397) (lf 10537312397)) (node (lf 8412670172896167502018) (lf 7674521155976508391444) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 66528037642281) (lf 85768349745180)) (node (node (lf 22542605918217) (lf 1053959967663194198) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495237412451287052) (lf 6272631657866327261206) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 8523735103) (lf 963869282075574312))) (node (node (node (lf 221195) (lf 918828888426643500) (lf 221195) (lf 221195)) (node (lf 12282388643) (lf 6789140484234552836104) (lf 12282388643) (lf 12282388643)) (node (lf 5973401685) (lf 8191102056431446442020) (lf 5973401685) (lf 5973401685)) (lf 3359031)) (node (node (lf 1543675913) (lf 1116992771199860790) (lf 1543675913) (lf 1543675913)) (node (lf 855786745484361882) (lf 7969660049559096819724) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15369789603) (lf 909828286778523704) (lf 15369789603) (lf 15369789603)) (lf 3391851)) (node (node (lf 1335331) (lf 17046683744) (lf 1335331) (lf 1335331)) (node (lf 57729259987013) (lf 6789122476433113088020) (lf 57729259987013) (lf 57729259987013)) (lf 1957999) (lf 8855247889082935050268)) (node (node (lf 57727649128457) (lf 9372026973210245202010) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989319) (lf 999881586957139990) (lf 6375989319) (lf 6375989319)) (lf 3293443) (lf 14630469672)))) (node (node (node (node (lf 548883) (lf 981902372551442472) (lf 548883) (lf 548883)) (node (lf 26941055131661) (lf 5903588682303826657288) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107586579) (lf 6494019610548032061466) (lf 6107586579) (lf 6107586579)) (lf 3293455)) (node (node (lf 5435957261) (lf 12080382004) (lf 5435957261) (lf 5435957261)) (node (lf 12148056213) (lf 7674611221371986198536) (lf 12148056213) (lf 12148056213)) (node (lf 136903762026697) (lf 90166933372964) (lf 136903762026697) (lf 136903762026697)) (lf 3490121)) (node (node (lf 10330573028833030733832) (lf 13422559304) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 13624713411) (lf 6051252709085342334988) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 122052770775110) (lf 1892455) (lf 1892455)) (lf 3539321)) (node (node (lf 55528894341157) (lf 963880277863219272) (lf 55528894341157) (lf 55528894341157)) (node (lf 119310502109321) (lf 7969786154746709934100) (lf 119310502109321) (lf 119310502109321)) (lf 62129454063665) (lf 9150503880653881835548))) (node (node (node (lf 4630618117) (lf 1080990361923141672) (lf 4630618117) (lf 4630618117)) (node (lf 3288719403) (lf 5903633718300100444168) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530437) (lf 738678306798600224) (lf 119311307530437) (lf 119311307530437)) (lf 3473693)) (node (node (lf 14161207443) (lf 963869282746941492) (lf 14161207443) (lf 14161207443)) (node (lf 855785096552431766) (lf 882780300735184904) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 122060489244874) (lf 828753597881057318) (lf 122060489244874) (lf 122060489244874)) (lf 3490133)) (node (node (lf 15944730714125) (lf 119860995244116) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289283) (lf 792710504929165324) (lf 117111747289283) (lf 117111747289283)) (lf 66528037642343) (lf 786439)) (node (node (lf 88858040197222780681601030) (lf 1117004865827766348) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119860459299010) (lf 972858890352525332) (lf 119860459299010) (lf 119860459299010)) (lf 8121147495) (lf 9371999917527620468764))) (node (node (node (lf 319495) (lf 109962706092076) (lf 319495) (lf 319495)) (node (lf 16107577516) (lf 6789122469836043321352) (lf 16107577516) (lf 16107577516)) (node (lf 103367511432038939215151126) (lf 936836688792567840) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3522861)) (node (node (lf 954862087519248530) (lf 117659958689846) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 136351858475188) (lf 5682263784414951669772) (lf 136351858475188) (lf 136351858475188)) (node (lf 17114587351) (lf 855780693203468336) (lf 17114587351) (lf 17114587351)) (lf 3391845)) (node (node (lf 1564833) (lf 14630518874) (lf 1564833) (lf 1564833)) (node (lf 8412670172895966150788) (lf 6125012668180596998164) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 108807751456828358694338600) (lf 6641602571436743295004)) (node (node (lf 57727649128487) (lf 9150611998930776129622) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724033677) (lf 738672809240461334) (lf 114912724033677) (lf 114912724033677)) (lf 17114710238) (lf 1080962874132037672))) (node (node (node (lf 42333143965709) (lf 8634058105779951190060) (lf 42333143965709) (lf 42333143965709)) (node (lf 6863008549520194945170) (lf 7674584199774221926408) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526426882121) (lf 6789167521225479897124) (lf 66526426882121) (lf 66526426882121)) (lf 3506491)) (node (node (lf 3825475607) (lf 117660227125306) (lf 3825475607) (lf 3825475607)) (node (lf 1482925) (lf 5903633720499123699724) (lf 1482925) (lf 1482925)) (node (lf 15772442819) (lf 882809985267433534) (lf 15772442819) (lf 15772442819)) (lf 3162479)) (node (node (lf 3422871587) (lf 136354743648356) (lf 3422871587) (lf 3422871587)) (node (lf 44535120453641) (lf 7674566191972782178324) (lf 44535120453641) (lf 44535120453641)) (lf 110620845065368920025317422) (lf 102265050841116)) (node (node (lf 89464347826477860678565896) (lf 1144039658134208608) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 53331750395977) (lf 6051252716781923729434) (lf 53331750395977) (lf 53331750395977)) (lf 3514795) (lf 15704342568)))) (node (node (node (node (lf 1335429) (lf 119853210615848) (lf 1335429) (lf 1335429)) (node (lf 1351106279510458380) (lf 630578719320277000) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14295916691) (lf 792718203792261146) (lf 14295916691) (lf 14295916691)) (lf 3277079)) (node (node (lf 3288604689) (lf 136351522422836) (lf 3288604689) (lf 3288604689)) (node (lf 93696104730989123407855654) (lf 828737102924939272) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136354006221000) (lf 1071946878650482724) (lf 136354006221000) (lf 136354006221000)) (lf 3375437)) (node (node (lf 10404369013426366930954) (lf 131954818023496) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 15235375299) (lf 7231844329804901122060) (lf 15235375299) (lf 15235375299)) (lf 61029808136231) (lf 3383707)) (node (node (lf 99517413499013) (lf 9150566955237920948296) (lf 99517413499013) (lf 99517413499013)) (node (lf 114362699776136) (lf 828743702276407316) (lf 114362699776136) (lf 114362699776136)) (lf 132507124760752) (lf 8634031075386093895708))) (node (node (node (lf 10000343173) (lf 1117024657037197352) (lf 10000343173) (lf 10000343173)) (node (lf 3154468903) (lf 675614715594063880) (lf 3154468903) (lf 3154468903)) (node (lf 118761551708356) (lf 747685506053357600) (lf 118761551708356) (lf 118761551708356)) (lf 3162407)) (node (node (lf 1220629) (lf 1026919677798645812) (lf 1220629) (lf 1220629)) (node (lf 3825655861) (lf 999873890375745544) (lf 3825655861) (lf 3825655861)) (node (lf 999919527894007962) (lf 855775195645329446) (lf 999919527894007962) (lf 999919527894007962)) (lf 3424599)) (node (node (lf 1279039888305586188) (lf 128657088397396) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125907840344261) (lf 7453313345080875483148) (lf 125907840344261) (lf 125907840344261)) (lf 66527500754985) (lf 16643981319)) (node (node (lf 88859811120685952352403462) (lf 9150566961834990714964) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128657491845314) (lf 6125039690877872898070) (lf 128657491845314) (lf 128657491845314)) (lf 7986798679) (lf 954857684640038952))) (node (node (node (lf 4899282953) (lf 119858310889516) (lf 4899282953) (lf 4899282953)) (node (lf 3691421747) (lf 7453205256490795139080) (lf 3691421747) (lf 3691421747)) (node (lf 122060287959250) (lf 936836690403262496) (lf 122060287959250) (lf 122060287959250)) (lf 3260721)) (node (node (lf 1237015) (lf 126456051843126) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 6272559594774731063308) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338081) (lf 7453367412465659838520) (lf 6510338081) (lf 6510338081)) (lf 3539301)) (node (node (lf 1826971) (lf 131956025983066) (lf 1826971) (lf 1826971)) (node (lf 98530627489893313900199942) (lf 693635711173345300) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1630361895557480490) (lf 8412490002516081475612)) (node (node (lf 31339370061861) (lf 9372026971011221946454) (lf 31339370061861) (lf 31339370061861)) (node (lf 114362968211596) (lf 747680008495218710) (lf 114362968211596) (lf 114362968211596)) (lf 1040505) (lf 1116992771199516712))) (node (node (node (lf 81000833945388945089052676) (lf 9150611975841031946284) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11363446580124630417428) (lf 8781388844198808289288) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 66526963769429) (lf 765702103586127908) (lf 66526963769429) (lf 66526963769429)) (lf 3277119)) (node (node (lf 5973155863) (lf 126456320278586) (lf 5973155863) (lf 5973155863)) (node (lf 1564735) (lf 7231799293808627335180) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 972881980096708670) (lf 57731139018789) (lf 57731139018789)) (lf 3342703)) (node (node (lf 12013838499) (lf 136354877866086) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874309) (lf 6493992585651732906004) (lf 57729796874309) (lf 57729796874309)) (lf 140203907735783) (lf 117658213859356)) (node (node (lf 90067113590792198824411146) (lf 1117021358502264928) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 101553901283135817486237712) (lf 6789122479731647971354) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3227913) (lf 109957605818408))))) (node (node (node (node (node (lf 155653) (lf 112156629106728) (lf 155653) (lf 155653)) (node (lf 102266125508770) (lf 9150639028225121796196) (lf 102266125508770) (lf 102266125508770)) (node (lf 16107839692) (lf 7674566195271317061658) (lf 16107839692) (lf 16107839692)) (lf 3260685)) (node (node (lf 112160656171140) (lf 9150404814656219037748) (lf 112160656171140) (lf 112160656171140)) (node (lf 101716973740181) (lf 7674593206973476683784) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769417) (lf 792723701350400036) (lf 66526963769417) (lf 66526963769417)) (lf 3342661)) (node (node (lf 5972860937) (lf 963872581281824826) (lf 5972860937) (lf 5972860937)) (node (lf 17114325179) (lf 6789095450437302304780) (lf 17114325179) (lf 17114325179)) (node (lf 1603338648727093284) (lf 936856481612562500) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3473779)) (node (node (lf 12013887651) (lf 136355548954736) (lf 12013887651) (lf 12013887651)) (node (lf 57730333810761) (lf 6494001592850987663380) (lf 57730333810761) (lf 57730333810761)) (lf 139654017663206) (lf 128653330300956))) (node (node (node (lf 106663500726404) (lf 125351037239336) (lf 106663500726404) (lf 106663500726404)) (node (lf 11611234469) (lf 6124985639985762959368) (lf 11611234469) (lf 11611234469)) (node (lf 14698569875) (lf 972862188887408666) (lf 14698569875) (lf 14698569875)) (lf 3490073)) (node (node (lf 1812111379) (lf 9150503893848021368884) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091751) (lf 855758700689211400) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224275482) (lf 7010591501604692099110) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3178833)) (node (node (lf 14698111123) (lf 13690994764) (lf 14698111123) (lf 14698111123)) (node (lf 55531042054213) (lf 738667309400621068) (lf 55531042054213) (lf 55531042054213)) (lf 130857387704486) (lf 100062001020939)) (node (node (lf 1026919682631049378) (lf 8486529204579442917448) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 58829979639883) (lf 8191237155624174780436) (lf 58829979639883) (lf 58829979639883)) (lf 811059) (lf 9150566931048665137180))) (node (node (node (lf 13221601413) (lf 810742497369554988) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 693629114103578632) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 7969822190140798730272) (lf 1761367) (lf 1761367)) (lf 3326247)) (node (node (lf 117108525670547) (lf 9371972909123995729972) (lf 117108525670547) (lf 117108525670547)) (node (lf 3825639465) (lf 7969930263337716285448) (lf 3825639465) (lf 3825639465)) (node (lf 52232909938767) (lf 999890383721447462) (lf 52232909938767) (lf 52232909938767)) (lf 3473755)) (node (node (lf 88521223348365) (lf 14362083414) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111747289221) (lf 5903633724897170210836) (lf 117111747289221) (lf 117111747289221)) (lf 66527500738633) (lf 810733698323644444)) (node (node (lf 15436529831) (lf 8855419057754612645974) (lf 15436529831) (lf 15436529831)) (node (lf 44535388872717) (lf 7674566193072293806102) (lf 44535388872717) (lf 44535388872717)) (lf 2040024) (lf 1116987273641295912))) (node (node (node (lf 13422895236) (lf 131952938975276) (lf 13422895236) (lf 13422895236)) (node (lf 12148170915) (lf 6125057697579801018376) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348821) (lf 6789149506826970382372) (lf 53332287348821) (lf 53332287348821)) (lf 3473717)) (node (node (lf 14429905047) (lf 8486466144289054965814) (lf 14429905047) (lf 14429905047)) (node (lf 12550824107) (lf 666609715362562060) (lf 12550824107) (lf 12550824107)) (node (lf 15504023779) (lf 101162049650744) (lf 15504023779) (lf 15504023779)) (lf 3309929)) (node (node (lf 6509830173) (lf 15704342624) (lf 6509830173) (lf 6509830173)) (node (lf 1646665) (lf 6125039689778361270292) (lf 1646665) (lf 1646665)) (lf 130857656139946) (lf 8412526031313100505116)) (node (node (lf 57727112224777) (lf 9371972930014716657754) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302214727) (lf 7674728322658879438870) (lf 5302214727) (lf 5302214727)) (lf 925793) (lf 13690830888)))) (node (node (node (node (lf 286731) (lf 963886874261880872) (lf 286731) (lf 286731)) (node (lf 128655344099490) (lf 9372063008604333998182) (lf 128655344099490) (lf 128655344099490)) (node (lf 6107603027) (lf 6789149501329412243482) (lf 6107603027) (lf 6107603027)) (lf 3211535)) (node (node (lf 9961593105863934033926) (lf 116560312827956) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 12416622757) (lf 8781397851398063046664) (lf 12416622757) (lf 12416622757)) (node (lf 119311441764553) (lf 7231979450987862016036) (lf 119311441764553) (lf 119311441764553)) (lf 3260743)) (node (node (lf 5973155873) (lf 116561655005256) (lf 5973155873) (lf 5973155873)) (node (lf 4765294659) (lf 7453178237092054122508) (lf 4765294659) (lf 4765294659)) (node (lf 125909249589412) (lf 999913472794427462) (lf 125909249589412) (lf 125909249589412)) (lf 3408249)) (node (node (lf 29140078370853) (lf 954873078608461896) (lf 29140078370853) (lf 29140078370853)) (node (lf 99135754527527676485877828) (lf 7969759133148945661972) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 62129856716849) (lf 8486403079600620503068))) (node (node (node (lf 4630585349) (lf 1080989262411497512) (lf 4630585349) (lf 4630585349)) (node (lf 11879686285) (lf 7674512142180183867400) (lf 11879686285) (lf 11879686285)) (node (lf 1531272257522515988) (lf 7010501426313609642016) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3293467)) (node (node (lf 12013707411) (lf 8855392017465150701620) (lf 12013707411) (lf 12013707411)) (node (lf 855785096552530086) (lf 882780298453483528) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 122610245066907) (lf 7674674288259443916838) (lf 122610245066907) (lf 122610245066907)) (lf 3391829)) (node (node (lf 1286173) (lf 136353133035596) (lf 1286173) (lf 1286173)) (node (lf 97926681115941660810297348) (lf 765688907164893196) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 66527500755045) (lf 14227767307)) (node (node (lf 1026919682631049348) (lf 9372062992111659581512) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 120410282221763) (lf 7674755343157132083220) (lf 120410282221763) (lf 120410282221763)) (lf 1859763) (lf 9150611967044938924060))) (node (node (node (lf 7231862348606289805445) (lf 9371756731943835041836) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11216124826914795126800) (lf 6125039683181291503624) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232641372183) (lf 855771897110446112) (lf 52232641372183) (lf 52232641372183)) (lf 3260715)) (node (node (lf 117110136283269) (lf 109963377180726) (lf 117110136283269) (lf 117110136283269)) (node (lf 136901614297269) (lf 999873891047030792) (lf 136901614297269) (lf 136901614297269)) (node (lf 140202699612375) (lf 792726999885283370) (lf 140202699612375) (lf 140202699612375)) (lf 3318163)) (node (node (lf 720662262378037388) (lf 131955757547606) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7822338331541218279556) (lf 7969669061156398088212) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 62129453998121) (lf 1026906483658653724)) (node (node (lf 57727112241189) (lf 1080981565830070358) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724082885) (lf 6493992586751244533782) (lf 114912724082885) (lf 114912724082885)) (lf 8523604031) (lf 981883680853491752))) (node (node (node (lf 352267) (lf 9371864818334892130348) (lf 352267) (lf 352267)) (node (lf 12282388627) (lf 7010501413119470108680) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348809) (lf 747687705076613156) (lf 53332287348809) (lf 53332287348809)) (lf 3408183)) (node (node (lf 3825393685) (lf 9150620988537844842550) (lf 3825393685) (lf 3825393685)) (node (lf 1532085) (lf 8191020978444014092300) (lf 1532085) (lf 1532085)) (node (lf 15772475619) (lf 936849884542795832) (lf 15772475619) (lf 15772475619)) (lf 3441003)) (node (node (lf 2617548835) (lf 126459138850916) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 7010483405318030360596) (lf 40136939708425) (lf 40136939708425)) (lf 62129856929895) (lf 9150395794262824747036)) (node (node (lf 57728185999369) (lf 1035953265466703968) (lf 57728185999369) (lf 57728185999369)) (node (lf 7449731143) (lf 82470351978518) (lf 7449731143) (lf 7449731143)) (lf 3318163) (lf 786472)))) (node (node (node (node (lf 548899) (lf 117654187327528) (lf 548899) (lf 548899)) (node (lf 24741897609229) (lf 6051162634893771505672) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 7453250302382673575962) (lf 14430150867) (lf 14430150867)) (lf 3326223)) (node (node (lf 2214731785) (lf 125356405981236) (lf 2214731785) (lf 2214731785)) (node (lf 828761849185206420) (lf 6789194527430081380360) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1117012018962530504) (lf 936838889426518052) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3162443)) (node (node (lf 1269787) (lf 125357748158536) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 6125039685380314759180) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616135) (lf 972891875701358672) (lf 61029942616135) (lf 61029942616135)) (lf 3187075)) (node (node (lf 55528894275589) (lf 9150548940839411433544) (lf 55528894275589) (lf 55528894275589)) (node (lf 119311039013001) (lf 792714905257377812) (lf 119311039013001) (lf 119311039013001)) (lf 132507191877809) (lf 9371864809538799108124))) (node (node (node (lf 4630683653) (lf 1117019159478976552) (lf 4630683653) (lf 4630683653)) (node (lf 3288719399) (lf 6051207670890045292552) (lf 3288719399) (lf 3288719399)) (node (lf 119311307530389) (lf 6494001599448057430048) (lf 119311307530389) (lf 119311307530389)) (lf 3490077)) (node (node (lf 12013756563) (lf 8634040095779488186420) (lf 12013756563) (lf 12013756563)) (node (lf 855784546461073558) (lf 909801896486158344) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122060489244826) (lf 8781478932684030279718) (lf 122060489244826) (lf 122060489244826)) (lf 3539285)) (node (node (lf 18143888187405) (lf 14227865684) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840311491) (lf 7969786150348663422988) (lf 125907840311491) (lf 125907840311491)) (lf 62129454243913) (lf 786443)) (node (node (lf 88859811084653856798556166) (lf 9150611993433217990732) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128656552321218) (lf 999880488116797460) (lf 128656552321218) (lf 128656552321218)) (lf 8121147479) (lf 9372062967922403770396))) (node (node (node (lf 581639) (lf 112161729380396) (lf 581639) (lf 581639)) (node (lf 16107577516) (lf 7010483398720960593928) (lf 16107577516) (lf 16107577516)) (node (lf 122610110882003) (lf 999887084515278880) (lf 122610110882003) (lf 122610110882003)) (lf 3178801)) (node (node (lf 954862087049461892) (lf 119858981978166) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16644513974) (lf 5903624713299868942348) (lf 16644513974) (lf 16644513974)) (node (lf 139652943790294) (lf 972874283515314224) (lf 139652943790294) (lf 139652943790294)) (lf 3424613)) (node (node (lf 1826977) (lf 125358956118106) (lf 1826977) (lf 1826977)) (node (lf 8412670172896167501956) (lf 6789095454835348815892) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1925227) (lf 94568469331996)) (node (node (lf 31338833174537) (lf 9371972927815693402198) (lf 31338833174537) (lf 31338833174537)) (node (lf 114362968260804) (lf 6494001593950499291158) (lf 114362968260804) (lf 114362968260804)) (lf 17114710206) (lf 1116991671687872552))) (node (node (node (lf 42333143932933) (lf 1026915279752134700) (lf 42333143932933) (lf 42333143932933)) (node (lf 1482805) (lf 7969732104954111623176) (lf 1482805) (lf 1482805)) (node (lf 5973401673) (lf 7010528450110397169700) (lf 5973401673) (lf 5973401673)) (lf 3522875)) (node (node (lf 5972959255) (lf 119859250413626) (lf 5972959255) (lf 5972959255)) (node (lf 1482909) (lf 6051207673089068548108) (lf 1482909) (lf 1482909)) (node (lf 15772442787) (lf 882809987549134910) (lf 15772442787) (lf 15772442787)) (lf 3244399)) (node (node (lf 6644097059) (lf 139653278580836) (lf 6644097059) (lf 6644097059)) (node (lf 57730333745223) (lf 7969714097152671875092) (lf 57730333745223) (lf 57730333745223)) (lf 110621361578709332299202606) (lf 109961632350236)) (node (node (lf 58827831877675) (lf 1053968763756265568) (lf 58827831877675) (lf 58827831877675)) (node (lf 62127843418185) (lf 6125039693076896153626) (lf 62127843418185) (lf 62127843418185)) (lf 3547567) (lf 16107044904)))) (node (node (node (node (lf 1597573) (lf 1035947767908483112) (lf 1597573) (lf 1597573)) (node (lf 1351104630041640972) (lf 5534689829625983565832) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698602707) (lf 855768598575562778) (lf 14698602707) (lf 14698602707)) (lf 3293463)) (node (node (lf 5436088337) (lf 139650057355316) (lf 5436088337) (lf 5436088337)) (node (lf 93696104730989123407855638) (lf 7674674271766769500168) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136354006204616) (lf 6789167522324991524902) (lf 136354006204616) (lf 136354006204616)) (lf 3391821)) (node (node (lf 10537361555) (lf 136352864600136) (lf 10537361555) (lf 10537361555)) (node (lf 1613893) (lf 720652910891106316) (lf 1613893) (lf 1613893)) (lf 108203214782563847118798918) (lf 10469212171)) (node (node (lf 125906229502117) (lf 9371927884122838220872) (lf 125906229502117) (lf 125906229502117)) (node (lf 118760746287240) (lf 7231979442191768993812) (lf 118760746287240) (lf 118760746287240)) (lf 16174940336) (lf 8855392004271011168284))) (node (node (node (lf 11074084997) (lf 1144050653250650152) (lf 11074084997) (lf 11074084997)) (node (lf 4228243499) (lf 7674521149379438624776) (lf 4228243499) (lf 4228243499)) (node (lf 118761551708308) (lf 7010528447911373914144) (lf 118761551708308) (lf 118761551708308)) (lf 3211559)) (node (node (lf 3557007381) (lf 1116991671688233012) (lf 3557007381) (lf 3557007381)) (node (lf 66524279136309) (lf 74773770584072) (lf 66524279136309) (lf 66524279136309)) (node (lf 1826911) (lf 882796793409601574) (lf 1826911) (lf 1826911)) (lf 3490135)) (node (node (lf 10805813403) (lf 131955623329876) (lf 10805813403) (lf 10805813403)) (node (lf 125908377215173) (lf 7674674273965792755724) (lf 125908377215173) (lf 125908377215173)) (lf 57731273269289) (lf 16643981323)) (node (node (lf 127005875298467) (lf 1117009263874277460) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 6493974572352735019030) (lf 1679437) (lf 1679437)) (lf 7986798647) (lf 981879282806915112))) (node (node (node (lf 79791760605864921497911300) (lf 11543511084) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3959857203) (lf 7674566185375712411656) (lf 3959857203) (lf 3959857203)) (node (lf 118761685926038) (lf 972865487422292000) (lf 118761685926038) (lf 118761685926038)) (lf 3326257)) (node (node (lf 5838921751) (lf 136351656640566) (lf 5838921751) (lf 5838921751)) (node (lf 1414164371814629418) (lf 6493920523659648335884) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1859683) (lf 7674728341350577111096) (lf 1859683) (lf 1859683)) (lf 3359079)) (node (node (lf 1564823) (lf 136354072559706) (lf 1564823) (lf 1564823)) (node (lf 98531217785703672605851654) (lf 7674539170375017906196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 131407411962059) (lf 9150359765465805717532)) (node (node (lf 26940786647049) (lf 1026940568519573594) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465227) (lf 6494019608349008805910) (lf 5436465227) (lf 5436465227)) (lf 1040497) (lf 12482723880))) (node (node (node (lf 81000834017446539126980612) (lf 9371972904725949218860) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1387137825643986964) (lf 6494001586253917896712) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6510288981) (lf 6789194542823244169252) (lf 6510288981) (lf 6510288981)) (lf 3350935)) (node (node (lf 2214764553) (lf 128655343566906) (lf 2214764553) (lf 2214764553)) (node (lf 69823216705591) (lf 7674521151578461880332) (lf 69823216705591) (lf 69823216705591)) (node (lf 1603338648727339076) (lf 936856480001867844) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3482023)) (node (node (lf 15235063971) (lf 139653412798566) (lf 15235063971) (lf 15235063971)) (node (lf 44535120437257) (lf 7010501419716539875348) (lf 44535120437257) (lf 44535120437257)) (lf 140203773485287) (lf 119857237147676)) (node (node (lf 90068884478223274941366282) (lf 1144046255204073568) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553901350691461298454544) (lf 7010483408616565243930) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3326217) (lf 1026930672914726952))))) (node (node (node (node (node (lf 286725) (lf 1080976068271767592) (lf 286725) (lf 286725)) (node (lf 128654404575394) (lf 9150666049822886068324) (lf 128654404575394) (lf 128654404575394)) (node (lf 16107839688) (lf 7969714100451206758426) (lf 16107839688) (lf 16107839688)) (lf 3293453)) (node (node (lf 112161729912964) (lf 102266661453876) (lf 112161729912964) (lf 112161729912964)) (node (lf 12148170917) (lf 7969741112153366380552) (lf 12148170917) (lf 12148170917)) (node (lf 6510288969) (lf 7010591500505180471332) (lf 6510288969) (lf 6510288969)) (lf 3162439)) (node (node (lf 5973155861) (lf 9150548933142830039098) (lf 5973155861) (lf 5973155861)) (node (lf 17114325175) (lf 7010456379322219577356) (lf 17114325175) (lf 17114325175)) (node (lf 125909316706469) (lf 972885278631592004) (lf 125909316706469) (lf 125909316706469)) (lf 3506547)) (node (node (lf 15235113123) (lf 139654083887216) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852041) (lf 6789149498030877360148) (lf 48933703852041) (lf 48933703852041)) (lf 1974385) (lf 131951865233436))) (node (node (node (lf 1089541) (lf 131948912312360) (lf 1089541) (lf 1089541)) (node (lf 95119232770189) (lf 6493920521460625080328) (lf 95119232770189) (lf 95119232770189)) (node (lf 8043744303020015894674) (lf 6125057710773940551712) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3522841)) (node (node (lf 1812127763) (lf 8412670159695316156468) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091735) (lf 7674701293364533772296) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224209946) (lf 7231952430489609371686) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244369)) (node (node (lf 14698373275) (lf 125358016593996) (lf 14698373275) (lf 14698373275)) (node (lf 55531042086981) (lf 7969732107153134878732) (lf 55531042086981) (lf 55531042086981)) (lf 15503999142) (lf 12482723851)) (node (node (lf 1026915284114751620) (lf 9150611991234194735176) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99739700883462732043010058) (lf 882786897804951572) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 679987) (lf 1026906483659112476))) (node (node (node (lf 11074183301) (lf 8633886968994110799916) (lf 11074183301) (lf 11074183301)) (node (lf 62125695672361) (lf 7674539163777948139528) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232775721031) (lf 828750299346173984) (lf 52232775721031) (lf 52232775721031)) (lf 3375401)) (node (node (lf 117110136283283) (lf 8634112153373526245428) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524279119913) (lf 8191291192222633558024) (lf 66524279119913) (lf 66524279119913)) (node (lf 69825364451415) (lf 1071947978162110502) (lf 69825364451415) (lf 69825364451415)) (lf 3490139)) (node (node (lf 10805813397) (lf 125358687682646) (lf 10805813397) (lf 10805813397)) (node (lf 125907840311429) (lf 6493929535256949604372) (lf 125907840311429) (lf 125907840311429)) (lf 66527500738601) (lf 10469310492)) (node (node (lf 26940786663461) (lf 9150566962934502342742) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495239061920104516) (lf 7969714098252183502870) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 2039992) (lf 12080021544))) (node (node (node (lf 1638537) (lf 136350985551916) (lf 1638537) (lf 1638537)) (node (lf 12148170899) (lf 6272631650169745866760) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603593) (lf 7674593222366639472676) (lf 48934106603593) (lf 48934106603593)) (lf 3506485)) (node (node (lf 117659959222418) (lf 9150548930943806783542) (lf 117659959222418) (lf 117659959222418)) (node (lf 12550824091) (lf 7453151215494289850380) (lf 12550824091) (lf 12550824091)) (node (lf 15772459235) (lf 1071957873766481976) (lf 15772459235) (lf 15772459235)) (lf 3342697)) (node (node (lf 1297089471455658000) (lf 16107044960) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 44535120453701) (lf 6272613642368306118676) (lf 44535120453701) (lf 44535120453701)) (lf 130857655943338) (lf 8486313007608072929308)) (node (node (lf 31339370061833) (lf 8634112174264247173210) (lf 31339370061833) (lf 31339370061833)) (node (lf 6375989323) (lf 8781532967083465801750) (lf 6375989323) (lf 6375989323)) (lf 3187075) (lf 14227767336)))) (node (node (node (node (lf 548875) (lf 116554675683368) (lf 548875) (lf 548875)) (node (lf 1417261) (lf 5460866824533992112136) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 7453232287984164061210) (lf 6107619411) (lf 6107619411)) (lf 3244303)) (node (node (lf 1140957193) (lf 117659824472116) (lf 1140957193) (lf 1140957193)) (node (lf 12416622741) (lf 6494019600652427411464) (lf 12416622741) (lf 12416622741)) (node (lf 136903762043093) (lf 7674701308757696561188) (lf 136903762043093) (lf 136903762043093)) (lf 3293511)) (node (node (lf 5973155849) (lf 117661166649416) (lf 5973155849) (lf 5973155849)) (node (lf 5033730115) (lf 7674539165976971395084) (lf 5033730115) (lf 5033730115)) (node (lf 125909249589412) (lf 114356189265990) (lf 125909249589412) (lf 125909249589412)) (lf 3449251)) (node (node (lf 55528357437477) (lf 9150539933640156676168) (lf 55528357437477) (lf 55528357437477)) (node (lf 119311039013061) (lf 765693307493105684) (lf 119311039013061) (lf 119311039013061)) (lf 7584161873) (lf 9150485866255372320796))) (node (node (node (lf 1409392645) (lf 1117018059967332392) (lf 1409392645) (lf 1409392645)) (node (lf 11611185293) (lf 7969660047360073564168) (lf 11611185293) (lf 11611185293)) (node (lf 1531270608053633044) (lf 7231862355198526914592) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3375389)) (node (node (lf 14161191059) (lf 9150539922645040398388) (lf 14161191059) (lf 14161191059)) (node (lf 855785096552530070) (lf 7674728314962298044424) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 122610245001371) (lf 7969822193439333613606) (lf 122610245001371) (lf 122610245001371)) (lf 3424597)) (node (node (lf 18143888236565) (lf 139651667968076) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111478853827) (lf 7969759128750899150860) (lf 117111478853827) (lf 117111478853827)) (lf 57731273498697) (lf 14362001419)) (node (node (lf 1368103) (lf 963882476886474828) (lf 1368103) (lf 1368103)) (node (lf 129207314784459) (lf 7969930269934786052116) (lf 129207314784459) (lf 129207314784459)) (lf 1728691) (lf 9371972895929856196636))) (node (node (node (lf 73735) (lf 102266124582956) (lf 73735) (lf 73735)) (node (lf 11216124826914795094032) (lf 6272613635771236352008) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 65426780905495) (lf 882793492593016864) (lf 65426780905495) (lf 65426780905495)) (lf 3309867)) (node (node (lf 810733704834072708) (lf 112162400469046) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12416630964) (lf 1071931485487693832) (lf 12416630964) (lf 12416630964)) (node (lf 14967070935) (lf 972870984980430890) (lf 14967070935) (lf 14967070935)) (lf 3514795)) (node (node (lf 1319067) (lf 136353804124246) (lf 1319067) (lf 1319067)) (node (lf 8412634141899923931268) (lf 675621314945531924) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 66527500509225) (lf 1116978477548240924)) (node (node (lf 31339370061863) (lf 1117010363385905238) (lf 31339370061863) (lf 31339370061863)) (node (lf 114912724082829) (lf 6789140491931134230550) (lf 114912724082829) (lf 114912724082829)) (lf 69826438225983) (lf 98962489376808))) (node (node (node (lf 614411) (lf 963864884700430380) (lf 614411) (lf 614411)) (node (lf 12550824099) (lf 7231862342004387381256) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769431) (lf 8781397866791225835556) (lf 66526963769431) (lf 66526963769431)) (lf 3522871)) (node (node (lf 5972877333) (lf 109963645616186) (lf 5972877333) (lf 5972877333)) (node (lf 1532077) (lf 666609717644263436) (lf 1532077) (lf 1532077)) (node (lf 15504007363) (lf 972878681561825336) (lf 15504007363) (lf 15504007363)) (lf 3457387)) (node (node (lf 2885984291) (lf 128658162139236) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852103) (lf 7231844334202947633172) (lf 48933703852103) (lf 48933703852103)) (lf 69826572574823) (lf 9371756723147742019612)) (node (node (lf 89464347826474012186542088) (lf 1053967664244621408) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 7449862223) (lf 936831192845123606) (lf 7449862223) (lf 7449862223)) (lf 3350935) (lf 15301640232)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026938369496236072) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 6272523563778688778248) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 7674611231267590848538) (lf 14698586323) (lf 14698586323)) (lf 3211543)) (node (node (lf 3288473609) (lf 128654940913716) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 7969786148149640167432) (lf 1499191) (lf 1499191)) (node (lf 119311374647496) (lf 972867686445547556) (lf 119311374647496) (lf 119311374647496)) (lf 3195211)) (node (node (lf 50031738724379) (lf 126457259802696) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235326147) (lf 6789122472035066576908) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616103) (lf 999913473465630800) (lf 61029942616103) (lf 61029942616103)) (lf 3219847)) (node (node (lf 125905692565667) (lf 9371909869724328706120) (lf 125905692565667) (lf 125905692565667)) (node (lf 118761216090308) (lf 7674674278363839266836) (lf 118761216090308) (lf 118761216090308)) (lf 16175186128) (lf 8412670146501176623132))) (node (node (node (lf 4630814725) (lf 1117021358502264872) (lf 4630814725) (lf 4630814725)) (node (lf 4228259887) (lf 6493929528659879837704) (lf 4228259887) (lf 4228259887)) (node (lf 117112149942421) (lf 6789149504627947126816) (lf 117112149942421) (lf 117112149942421)) (lf 3522845)) (node (node (lf 14161240211) (lf 9150548929844295155764) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 936823494653034504) (lf 1515577) (lf 1515577)) (node (lf 122060489179290) (lf 855775193363628070) (lf 122060489179290) (lf 122060489179290)) (lf 3359063)) (node (node (lf 1279039888305635348) (lf 125358553464916) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125908377182403) (lf 792710507210866700) (lf 125908377182403) (lf 125908377182403)) (lf 62129454243881) (lf 15435874315)) (node (node (lf 88859811120682653817520134) (lf 963886874932985940) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128657491853515) (lf 1071938082557460500) (lf 128657491853515) (lf 128657491853515)) (lf 8121147447) (lf 837764092583575592))) (node (node (node (lf 1122313) (lf 116559775957036) (lf 1122313) (lf 1122313)) (node (lf 1966257) (lf 7231844327605877866504) (lf 1966257) (lf 1966257)) (node (lf 119311441748119) (lf 87967910117408) (lf 119311441748119) (lf 119311441748119)) (lf 3211569)) (node (node (lf 7822230220957683957892) (lf 12214599734) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16644513972) (lf 6051198665889813790732) (lf 16644513972) (lf 16644513972)) (node (lf 53332690018385) (lf 855785088968278072) (lf 53332690018385) (lf 53332690018385)) (lf 3457381)) (node (node (lf 1269911) (lf 126458467762266) (lf 1269911) (lf 1269911)) (node (lf 56630151028807) (lf 7010456383720266088468) (lf 56630151028807) (lf 56630151028807)) (lf 1630363545429098570) (lf 7822194192156302082076)) (node (node (lf 57728185999399) (lf 9150621006130030886998) (lf 57728185999399) (lf 57728185999399)) (node (lf 114362968260748) (lf 6789149499130388987926) (lf 114362968260748) (lf 114362968260748)) (lf 17114579134) (lf 1144013269854748712))) (node (node (node (lf 42334217805837) (lf 1116987273641721900) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387139475112869924) (lf 8191093033839028895752) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 8120901719) (lf 765702101304426532) (lf 8120901719) (lf 8120901719)) (lf 3211583)) (node (node (lf 3825393673) (lf 12483035194) (lf 3825393673) (lf 3825393673)) (node (lf 1417373) (lf 6272568601973985820684) (lf 1417373) (lf 1417373)) (node (lf 8634112179769926238370) (lf 104460584534078) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3285391)) (node (node (lf 11208532131) (lf 128658296356966) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964745) (lf 720657311219318804) (lf 48933166964745) (lf 48933166964745)) (lf 132507192090855) (lf 112160655638556)) (node (node (lf 58827831894059) (lf 1080990361923141728) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192777) (lf 6272613645666841002010) (lf 62128917192777) (lf 62128917192777)) (lf 3178761) (lf 16643981352)))) (node (node (node (node (lf 1335443) (lf 1053962166686400552) (lf 1335443) (lf 1335443)) (node (lf 97318390292645) (lf 5682263782215928414216) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134467) (lf 882790196339834906) (lf 14430134467) (lf 14430134467)) (lf 3326231)) (node (node (lf 5436219409) (lf 8633977045384704884788) (lf 5436219409) (lf 5436219409)) (node (lf 93696104703966975552176150) (lf 7969822176946659196936) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1794139) (lf 6789194543922755797030) (lf 1794139) (lf 1794139)) (lf 3440973)) (node (node (lf 14698127515) (lf 139651399532616) (lf 14698127515) (lf 14698127515)) (node (lf 55530236715075) (lf 7674566187574735667212) (lf 55530236715075) (lf 55530236715075)) (lf 108203214782563847118798886) (lf 327691)) (node (node (lf 125905692565637) (lf 1035937872303882312) (lf 125905692565637) (lf 125905692565637)) (node (lf 118761216090248) (lf 8191210134026410508308) (lf 118761216090248) (lf 118761216090248)) (lf 974931) (lf 9150539909450900865052))) (node (node (node (lf 13221568645) (lf 98967589650476) (lf 13221568645) (lf 13221568645)) (node (lf 4228243495) (lf 7969669054559328321544) (lf 4228243495) (lf 4228243495)) (node (lf 972894631594852500) (lf 7674611234566125731872) (lf 972894631594852500) (lf 972894631594852500)) (lf 3227943)) (node (node (lf 5704491029) (lf 8634103146174271488052) (lf 5704491029) (lf 5704491029)) (node (lf 3825655849) (lf 1071931485487415304) (lf 3825655849) (lf 3825655849)) (node (lf 53332690034775) (lf 91266445000742) (lf 53332690034775) (lf 53332690034775)) (lf 3359067)) (node (node (lf 86322065875085) (lf 136353669906516) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111478853765) (lf 828739304229896204) (lf 117111478853765) (lf 117111478853765)) (lf 66528037642341) (lf 17046683659)) (node (node (lf 12215181474) (lf 8634103163766457532500) (lf 12215181474) (lf 12215181474)) (node (lf 44535388921925) (lf 6789122477532624715798) (lf 44535388921925) (lf 44535388921925)) (lf 7986667575) (lf 94564442800168))) (node (node (node (lf 1122436) (lf 125355869110316) (lf 1122436) (lf 1122436)) (node (lf 3959873587) (lf 7969714090555602108424) (lf 3959873587) (lf 3959873587)) (node (lf 122060287959190) (lf 999887085186564128) (lf 122060287959190) (lf 122060287959190)) (lf 3375413)) (node (node (lf 10256777044238822162438) (lf 139650191573046) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1414164371814629402) (lf 6789068428839538032652) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6913040483) (lf 936849882932101176) (lf 6913040483) (lf 6913040483)) (lf 3408231)) (node (node (lf 1826967) (lf 139652607492186) (lf 1826967) (lf 1826967)) (node (lf 98531217821732469624815622) (lf 7969687075554907602964) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 131407411765419) (lf 9371720694350722990108)) (node (node (lf 57727649128485) (lf 1080983764853325914) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465223) (lf 792716004769005590) (lf 5436465223) (lf 5436465223)) (lf 1040481) (lf 1026922976333217832))) (node (node (node (lf 112710479093893) (lf 9371981911925203976236) (lf 112710479093893) (lf 112710479093893)) (node (lf 1387139475112755220) (lf 6789149491433807593480) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 66526426865737) (lf 7010555471708161441828) (lf 66526426865737) (lf 66526426865737)) (lf 3547567)) (node (node (lf 3825475605) (lf 131953878499386) (lf 3825475605) (lf 3825475605)) (node (lf 11732696719070832541742) (lf 6051225687487578062860) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1603338648727339044) (lf 972885277557702724) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3359091)) (node (node (lf 11476983971) (lf 131957099724906) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745221) (lf 7674584206371291693076) (lf 57730333745221) (lf 57730333745221)) (lf 131957436268774) (lf 10469769244)) (node (node (lf 90068884532267569981440010) (lf 1144050653250650208) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 132505178579145) (lf 7231844337501482516506) (lf 132505178579145) (lf 132505178579145)) (lf 3178765) (lf 1035937872303685672))))) (node (node (node (node (node (lf 548869) (lf 1117004865827602472) (lf 548869) (lf 548869)) (node (lf 128655344107691) (lf 9150639029324633423974) (lf 128655344107691) (lf 128655344107691)) (node (lf 1728595) (lf 720660609754202138) (lf 1728595) (lf 1728595)) (lf 3326221)) (node (node (lf 112161730035853) (lf 109963242962996) (lf 112161730035853) (lf 112161730035853)) (node (lf 12148170901) (lf 8191102041038283653128) (lf 12148170901) (lf 12148170901)) (node (lf 8120967257) (lf 7453313358275015016484) (lf 8120967257) (lf 8120967257)) (lf 3211591)) (node (node (lf 3825475593) (lf 1116994970223116346) (lf 3825475593) (lf 3825475593)) (node (lf 139650796044470) (lf 7231817308207136849932) (lf 139650796044470) (lf 139650796044470)) (node (lf 15369781444) (lf 999906876395864132) (lf 15369781444) (lf 15369781444)) (lf 3539315)) (node (node (lf 8338730055520019054755) (lf 139654620758136) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874249) (lf 747678908983590932) (lf 57729796874249) (lf 57729796874249)) (lf 62129856913489) (lf 136349911810076))) (node (node (node (lf 872488965) (lf 136347495694376) (lf 872488965) (lf 872488965)) (node (lf 11879686309) (lf 6789068426640514777096) (lf 11879686309) (lf 11879686309)) (node (lf 1744981) (lf 6493992592248802672672) (lf 1744981) (lf 1744981)) (lf 3195163)) (node (node (lf 10134659219) (lf 8486457135990288580660) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 8191210127429340741640) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558295504352788506) (lf 828753595599355942) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3342673)) (node (node (lf 120409073868947) (lf 126457528238156) (lf 120409073868947) (lf 120409073868947)) (node (lf 97926090784102505085681668) (lf 738667311682322444) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15973802150) (lf 13422362635)) (node (node (lf 1026919682161262724) (lf 9150620998433449492552) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99740291179273090748661770) (lf 936830091722801172) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1666396739890462770) (lf 1053928081825988636))) (node (node (node (lf 13221666949) (lf 8855247897879028072492) (lf 13221666949) (lf 13221666949)) (node (lf 11215841098488869093392) (lf 693629116385280008) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 855771894828744736) (lf 48934106488855) (lf 48934106488855)) (lf 3457321)) (node (node (lf 117108525670533) (lf 9150639001836842729524) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120639541) (lf 936823496263729160) (lf 8120639541) (lf 8120639541)) (node (lf 69825364418639) (lf 792726997603581994) (lf 69825364418639) (lf 69825364418639)) (lf 3539291)) (node (node (lf 10805813389) (lf 126458199326806) (lf 10805813389) (lf 10805813389)) (node (lf 125908377182341) (lf 6789077440436839301140) (lf 125908377182341) (lf 125908377182341)) (lf 57731139051561) (lf 954848888546983964)) (node (node (lf 31338833174565) (lf 1026938369496318038) (lf 31338833174565) (lf 31338833174565)) (node (lf 1495239061920104460) (lf 720658410730946582) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2089087) (lf 954862082686615592))) (node (node (node (lf 106507) (lf 139649520484396) (lf 106507) (lf 106507)) (node (lf 12550856883) (lf 6493992579054663139336) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882133) (lf 7969741127546529169444) (lf 66526426882133) (lf 66526426882133)) (lf 3522869)) (node (node (lf 2214780949) (lf 9150566945342316298294) (lf 2214780949) (lf 2214780949)) (node (lf 12550758555) (lf 7674512144379207122956) (lf 12550758555) (lf 12550758555)) (node (lf 15369789635) (lf 7674755362948341383224) (lf 15369789635) (lf 15369789635)) (lf 3359083)) (node (node (lf 1319068) (lf 16643981408) (lf 1319068) (lf 1319068)) (node (lf 48933166964805) (lf 6493974571253223391252) (lf 48933166964805) (lf 48933166964805)) (lf 129207784521898) (lf 8633886960198017777692)) (node (node (lf 57728186064937) (lf 9150621008329054142554) (lf 57728186064937) (lf 57728186064937)) (node (lf 7449731147) (lf 936831191234428950) (lf 7449731147) (lf 7449731147)) (lf 3195139) (lf 14362001448)))) (node (node (node (node (lf 286739) (lf 1117009263874179112) (lf 286739) (lf 286739)) (node (lf 26941055131685) (lf 5682227753418909384712) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107586627) (lf 747682207518474266) (lf 6107586627) (lf 6107586627)) (lf 3260687)) (node (node (lf 3288473613) (lf 119858847760436) (lf 3288473613) (lf 3288473613)) (node (lf 101716973625493) (lf 765686708141637640) (lf 101716973625493) (lf 101716973625493)) (node (lf 136903762043081) (lf 8191237164420267802660) (lf 136903762043081) (lf 136903762043081)) (lf 3342663)) (node (node (lf 10330573028833030750228) (lf 119860189937736) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 5033746499) (lf 7969687071156861091852) (lf 5033746499) (lf 5033746499)) (node (lf 15369535652) (lf 118754235842630) (lf 15369535652) (lf 15369535652)) (lf 3473785)) (node (node (lf 55528894308389) (lf 8043744296414825070664) (lf 55528894308389) (lf 55528894308389)) (node (lf 114912455598217) (lf 7674638249566820237332) (lf 114912455598217) (lf 114912455598217)) (lf 7584161841) (lf 918820092333621276))) (node (node (node (lf 2483134469) (lf 1144039658134208552) (lf 2483134469) (lf 2483134469)) (node (lf 792728653582860428) (lf 666607518621007880) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531272257522401300) (lf 7674584212968361459744) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3440925)) (node (node (lf 12013723795) (lf 8043744285419708792884) (lf 12013723795) (lf 12013723795)) (node (lf 828762948696850582) (lf 7969876220142187741192) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 120410684874907) (lf 8191183122324250886182) (lf 120410684874907) (lf 120410684874907)) (lf 3473749)) (node (node (lf 18143888236557) (lf 117661971955796) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907571876035) (lf 765688909446594572) (lf 125907571876035) (lf 125907571876035)) (lf 57731273498665) (lf 14630469643)) (node (node (lf 56628540153895) (lf 8486484170782192386124) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314768067) (lf 936830093333495828) (lf 129207314768067) (lf 129207314768067)) (lf 15168323762) (lf 9150638988642703196188))) (node (node (node (lf 188423) (lf 9371783753541599313964) (lf 188423) (lf 188423)) (node (lf 1450156) (lf 6493974564656153624584) (lf 1450156) (lf 1450156)) (node (lf 103367511432038939215151174) (lf 882793494874718240) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3457325)) (node (node (lf 954848892909928580) (lf 116560447045686) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136351858475188) (lf 5534689831825006821388) (lf 136351858475188) (lf 136351858475188)) (node (lf 17114587355) (lf 828759095439196208) (lf 17114587355) (lf 17114587355)) (lf 3375461)) (node (node (lf 1319063) (lf 139652339056726) (lf 1319063) (lf 1319063)) (node (lf 8412670170696942895236) (lf 6051225691885624573972) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 108807456308923179341512744) (lf 1144000075715117084)) (node (node (lf 26940786663433) (lf 1144031961552781398) (lf 26940786663433) (lf 26940786663433)) (node (lf 112713566560397) (lf 7231862349700968775702) (lf 112713566560397) (lf 112713566560397)) (lf 140203773386943) (lf 1026919677798285352))) (node (node (node (lf 1155085) (lf 9150548925446248644652) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 738665110377365512) (lf 12550824083) (lf 12550824083)) (node (lf 6510288983) (lf 6494019616045590200356) (lf 6510288983) (lf 6510288983)) (lf 3359035)) (node (node (lf 2214780937) (lf 116560715481146) (lf 2214780937) (lf 2214780937)) (node (lf 1532061) (lf 8781316788803793485836) (lf 1532061) (lf 1532061)) (node (lf 15504007331) (lf 999900279326097464) (lf 15504007331) (lf 15504007331)) (lf 3539307)) (node (node (lf 2886000675) (lf 131956697071716) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874311) (lf 720657308937617428) (lf 57729796874311) (lf 57729796874311)) (lf 69826438324327) (lf 100066027552796)) (node (node (lf 89464347826477860678582280) (lf 1117018059967332448) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1712209) (lf 972859989864153110) (lf 1712209) (lf 1712209)) (lf 3449251) (lf 15435874344)))) (node (node (node (node (lf 1204357) (lf 1117010363385823272) (lf 1204357) (lf 1204357)) (node (lf 1351106279510458404) (lf 6493884492663606050824) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14295916739) (lf 8191120065332397817882) (lf 14295916739) (lf 14295916739)) (lf 3227927)) (node (node (lf 5435957257) (lf 131953475846196) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 792708308187611144) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354006221012) (lf 999889284209819684) (lf 136354006221012) (lf 136354006221012)) (lf 3244363)) (node (node (lf 10404224881745549475850) (lf 128656283091016) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 14161633475) (lf 7010483400919983849484) (lf 14161633475) (lf 14161633475)) (lf 57731273252903) (lf 3416479)) (node (node (lf 125906229436579) (lf 981894676372734024) (lf 125906229436579) (lf 125906229436579)) (node (lf 972891882211803272) (lf 7969822183543728963604) (lf 972891882211803272) (lf 972891882211803272)) (lf 16175186096) (lf 8486457122796149047324))) (node (node (node (lf 9463472261) (lf 1144042956669141032) (lf 9463472261) (lf 9463472261)) (node (lf 7449485359) (lf 6789077433839769534472) (lf 7449485359) (lf 7449485359)) (node (lf 119311307415701) (lf 8191102054232423186464) (lf 119311307415701) (lf 119311307415701)) (lf 3277089)) (node (node (lf 7748434236364146507923) (lf 8486484157588052852788) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813353) (lf 972852292208869384) (lf 31339772813353) (lf 31339772813353)) (node (lf 120410617757850) (lf 7674701309857208188966) (lf 120410617757850) (lf 120410617757850)) (lf 3408215)) (node (node (lf 1279038238836817932) (lf 126458065109076) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111747322053) (lf 7231952416195958210572) (lf 117111747322053) (lf 117111747322053)) (lf 66527500755017) (lf 16107044875)) (node (node (lf 88859811120685952419553286) (lf 9150548947436481200212) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1053962173263995074) (lf 6051252714582900473878) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 8523800663) (lf 11543085096))) (node (node (node (lf 4899086345) (lf 117659287601196) (lf 4899086345) (lf 4899086345)) (node (lf 1466419) (lf 720650711867850760) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 909815092638990368) (lf 122610110881943) (lf 122610110881943)) (lf 3244337)) (node (node (lf 954862087519248516) (lf 125356540198966) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1531963) (lf 6124985642184786214924) (lf 1531963) (lf 1531963)) (node (lf 53332689952801) (lf 855785091249979448) (lf 53332689952801) (lf 53332689952801)) (lf 3506533)) (node (node (lf 1564827) (lf 128657491050586) (lf 1564827) (lf 1564827)) (node (lf 56630687899719) (lf 7231817312605183361044) (lf 56630687899719) (lf 56630687899719)) (lf 1630363545429098538) (lf 774704904257503260)) (node (node (lf 57727112241161) (lf 9150639020528540401750) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713499443340) (lf 7969741119849947774998) (lf 112713499443340) (lf 112713499443340)) (lf 140203706269886) (lf 12214255656))) (node (node (node (lf 80999653353768227677749252) (lf 8855464070661142249516) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1387139475112869908) (lf 738665112659066888) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 53332287332425) (lf 7969759141945038684196) (lf 53332287332425) (lf 53332287332425)) (lf 3244351)) (node (node (lf 5972877321) (lf 125356808634426) (lf 5972877321) (lf 5972877321)) (node (lf 102266662387868) (lf 6493929530858903093260) (lf 102266662387868) (lf 102266662387868)) (node (lf 1876069) (lf 936853183077679166) (lf 1876069) (lf 1876069)) (lf 3309935)) (node (node (lf 11476967587) (lf 131956831289446) (lf 11476967587) (lf 11476967587)) (node (lf 57729259986953) (lf 6272631656766815633428) (lf 57729259986953) (lf 57729259986953)) (lf 140203907735787) (lf 116558702215196)) (node (node (lf 58827831861283) (lf 1117019159478976608) (lf 58827831861283) (lf 58827831861283)) (node (lf 101553310987325458780586000) (lf 6493974574551758274586) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3211529) (lf 17046683688)))) (node (node (node (node (lf 1597587) (lf 1117012562409111592) (lf 1597587) (lf 1597587)) (node (lf 11879686315) (lf 5903624711100845686792) (lf 11879686315) (lf 11879686315)) (node (lf 14430134419) (lf 909811792090808346) (lf 14430134419) (lf 14430134419)) (lf 3408153)) (node (node (lf 1204243) (lf 8043699249423435006004) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 828737105206640648) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909840411) (lf 7969786164642314584102) (lf 52232909840411) (lf 52232909840411)) (lf 3457357)) (node (node (lf 120407060603027) (lf 116561923440716) (lf 120407060603027) (lf 120407060603027)) (node (lf 46734412161093) (lf 7969714092754625363980) (lf 46734412161093) (lf 46734412161093)) (lf 131407143526567) (lf 11543085067)) (node (node (lf 125906229436549) (lf 1117002666804510792) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 855765300040679444) (lf 1663051) (lf 1663051)) (lf 974899) (lf 963856088607408156))) (node (node (node (lf 10000375941) (lf 7822230229749414133804) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 675614717875765256) (lf 7449468967) (lf 7449468967)) (node (lf 117112082825364) (lf 7010555469509138186272) (lf 117112082825364) (lf 117112082825364)) (lf 3260711)) (node (node (lf 5704687637) (lf 8855464075059188760628) (lf 5704687637) (lf 5704687637)) (node (lf 66524279136297) (lf 7674755336560062316552) (lf 66524279136297) (lf 66524279136297)) (node (lf 69825498701915) (lf 936839988938145830) (lf 69825498701915) (lf 69825498701915)) (lf 3391835)) (node (node (lf 10537361557) (lf 139652204838996) (lf 10537361557) (lf 10537361557)) (node (lf 125907571875973) (lf 972854492306014220) (lf 125907571875973) (lf 125907571875973)) (lf 62129454227529) (lf 117654187327499)) (node (node (lf 15436406946) (lf 981902372954128470) (lf 15436406946) (lf 15436406946)) (node (lf 44535388921869) (lf 7231844335302459260950) (lf 44535388921869) (lf 44535388921869)) (lf 2039929) (lf 1035922479140667432))) (node (node (node (lf 13422895236) (lf 126455380754476) (lf 13422895236) (lf 13422895236)) (node (lf 12282405043) (lf 8191075019440519381000) (lf 12282405043) (lf 12282405043)) (node (lf 122060220809366) (lf 1071944679627227168) (lf 122060220809366) (lf 122060220809366)) (lf 3391797)) (node (node (lf 12282159251) (lf 9150503894947532996662) (lf 12282159251) (lf 12282159251)) (node (lf 1414162721943142426) (lf 7010429357724455305228) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181475939) (lf 972878680487936056) (lf 7181475939) (lf 7181475939)) (lf 3424615)) (node (node (lf 1827007) (lf 15301640288) (lf 1827007) (lf 1827007)) (node (lf 98531217821735768226848774) (lf 693635713455046676) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 129207851638955) (lf 98966515908636)) (node (node (lf 31338833158153) (lf 1117012562409160794) (lf 31338833158153) (lf 31338833158153)) (node (lf 6376005711) (lf 7674674279463350894614) (lf 6376005711) (lf 6376005711)) (lf 991345) (lf 1116994970222805032))) (node (node (node (lf 112711552835717) (lf 9150638997438796218412) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416622771) (lf 7010510420318724866056) (lf 12416622771) (lf 12416622771)) (node (lf 5973385289) (lf 792723699068698660) (lf 5973385289) (lf 5973385289)) (lf 3178821)) (node (node (lf 5972959253) (lf 136351925076026) (lf 5972959253) (lf 5972959253)) (node (lf 12819325111) (lf 6125012663782550487052) (lf 12819325111) (lf 12819325111)) (node (lf 13134550210374361710628) (lf 107759119417412) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3391859)) (node (node (lf 12013854883) (lf 136355146301546) (lf 12013854883) (lf 12013854883)) (node (lf 48933166948361) (lf 8191093040436098662420) (lf 48933166948361) (lf 48933166948361)) (lf 139654084813034) (lf 125354795368476)) (node (node (lf 129204227498147) (lf 8855473108646722584676) (lf 129204227498147) (lf 129204227498147)) (node (lf 131955422757064) (lf 720660607472500762) (lf 131955422757064) (lf 131955422757064)) (lf 3195149) (lf 1117002666804314152))))))
set_option maxRecDepth 524288 in
private def p20133 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x144c2b84dc5812200c41e1807a83f7083c0b681fa9b870e4c0324dc18b26101233cc4f30cf136d62c982549b6313d42d7464980d608ec324861300261a3c1ac4dad8286059a31fc06b047618fa324c06b04760b643244d699ad206ca69bc31506951b0637886c1094106d669b81b49b5700740664d959b2a01e26d0c01700b9366e27285069b0315dc2b24d7785b2045a336c48b082619b26bac30b06b135c618a834e9abf13942b34d379aee0d7a38cc25b05b51b961e180788c7700841a6455182f60692195c1b30c76190c340868f0dca0cac1ae84670aa11c5e22580dc8d471b34351471580b635a469b46bb8a2e0c2c1ad465587fa166a0fdc2310caa07ea2f9c6bb0e05169e2f985a6862b0c5418985ae8e2706dc386cd7706b51c1e1f68d9a8e0b019c6da41ab80a206aa380c0511ae1001e029800683fb08ec0fe463d80a218f20fcc06b03f11bee11e8dac8df30f946ba46f780ce36aa37ac0451b010e0e1c2838280b7013402d411780d2045a0d8c051036101ee033807a83f701ac0fd435d80a60d721adc05306b501de0338076874f01b41d3435980a60d621b0c05306c10d7e029835e823301a408c41b580a206d20dcc051037106ce02881b2836f01440db40dd809e03721d2c06d074901e60338078875301b41d446f18e1a1c0236fc70d0dbd188638686208da71c34369469b8e2e1a6a366c7131b411a4e38986f08cfb1c4c34946738cfa19ca333c67d0ccd194633e86508c6b19f431a46258cfa189235dc6cd0d751ac636686b08d431b3435046918d9a1a42319c6cd0c651bb637d86ec8dc31bec370469f8df61a7a36ac6fb0da9179e38c85e68dcf1c6437346db8e321b6a33dc67b0df11b9633d86e48d4f19ec35346838cf61a0a365c6cb0ded1b8e36586e28d931bd436446378dea18da00ac71500291a0638a86808b4f1c1c2d347038e0a169a37ec7030b4d179e37e85a6802b179c00a4d3780a236c2384c0451a6d19e627880228c9f1bec3274677891e170a314c2350132091a0fec06b05b207f408b44c3898a130c33c82fc83fb18a40fe464b8aee175a314c64b0c5118f611e82d91abe0bf431e87090ced19061fe83d28bd300542f4864080bf00f402f4dbf9b6e06f26dec03d00b936ee6db81be8c9319240fe4db980760182307c5dd0f11022e307808a9b6f006402e4db58bda01ea6d9c58b07f117d634285f48dbb1bfc36e4d719ae2022a6d8c2391abd36be34386958e2a1a52304c04d0116182438985f500b600140d54dad80d2029414b86169b57009c03d460d8c1a022a351c6a307f1183630685f900b5184e309808a9b5310dc24a4da7808602026d2c3110771368e26b8d2a9b4318240454d9f854e356a0d5c1ab036519e633c808a8dff1c5c37f85a69a6701146994d9d8bf2195a6cdc5cd0ae636662c282549ae335c40db46798c1e1bd433c460b802a022c30585e68c9b1b2c326468f8cf61a3a6a6cd4d1b0917b62f6808a9b2f05dc0d0463f85b2022c31f81169a57022c1fd8d2b0c1136562fc860083f30b640fc4d938bc226826c8c4bd13e1363e03581f88c971bd43254d8d8d4e19ec30346058c9a1b2c30248a9845235f23ccc03d00c51d9e3cc88a9017a1d9a3ccc0bb017e1e622f4c6cb0bd1362e33186478df6191a35fc7170d7d1846308808a8d571c5c3554d8984b609da6c3c25b05b9361612d82749b070f440424d81851e0682324c08b0c1619226bfc7090c7917e638485f88c2f013c045861701b919be38c866e8cab192432a82488bff1c542ff4d658b4e35943674d7d808202026bdc7150c9135c66b8863c8c73022c03c85ed8c121c4c2fe45eb806e02022f2c68f011617b430940078c7219042f285eb0bea1a340034d798c1a022a003c00700b51a2638486889aef1904365868c9aeb0c3c22583608cab1c5432a4d738072017230bc6171ae31c243064007800e0d6a6b7c6f50c5135b60be820a9ad7063c4e34d699ad218e2313c7150c4d1a1638986848c7f189c305c7150c15186630c86f50c7d35a638985f49acf00ec02e4d658e321bf26b1c5eb0c81358601b805c8dd31c5c37441ab8c82022c2f586108347068c00c81aa9abf05bc0d84d5d807e02026adc175037935660ba81be9aaf006c01081a09a5300f46944d558af2174a336c337087117ce2f9866c9a9335243374d5382fe06042d74d518922170a6a7c11502693536385865f8e2e197a6a5c17b004519a638c86689a931c6432e4d47881610aa14dc0db05351c0638085a68d5b18bc311c70d0d5917c62f886228d8b128c16e86bd8d8a1b3433846b98e321af22f7c6b9094217bc3604d458946350e2d386c10e1a1c0235ac7190d69198638686609a8310342514d3f803a007c27a4d3d830a081269dc5bd08de114606d8450885310242144d3982ee0812111c1770446080a69bc28901560332561cd3715860dbc55b4d3787062b1c1b98ab487070e0c1b68aba9a6b1a2c37a861882f705e40bd85ae9a670a3c066405f8722017a698c86705da2402697c8651a5b0bb447f4d2b8e261a8a693c3111a4d34a61c7805e9a4f0f2c1d84d25833e065c0114d2382fa080a368c7170da134861d084a69a3f16a40de85249a3b105c20c80229a3712f468cc40d0941345e23583f10715120e241846d08e22442241c90d0906250a1c5c3570715) (ReplayFast.packedGroup 6 0x10ba765c5e112793b262ee893e9d8f177444d4ec58306082a758c5e3112d3a1623b847908c6264a001c2350005385602a8e149ce73a1473942bf8a720afa126c09d049913561ef84d485fb08ec17e457187d615c269ec5ab1a7939fe1f78eb080f700bc03d4aad83a639fa1bfc37715590dd61ba837e9c330fac70c46e581221b920fcc23b03f13ace0bf8eb29c27025470946f7811a1bda761c3b507661054760c311087d3afe042801b07653af6034806b1ba53aee0c8821a9d7302fc7174eb7891610e258bc52f162d3ad600e8017034d34f617482ed1a793ace14f81c086bb16ac292400786160d72002c005000d39ae0b78e6a980b106c2658458963f0c947074b0f961e2c7c6024105820a286a758c37107112b0e271852082e705cc561438382e62b1c1c18ac89d5f298451f80e7145d06c60b5823d03613ab620a84b29d5716bc18a8ea989de008a753c17d04091d8e01a837909f20ca23accea70ec61d440c787588ec7062c0c687629d4f1d043a581910e853a960ba81c09a5708d404e85911a553a8e51680f516953a86234846f08ea26ea382c3dd078600c43824e778a3239da687c1a10a1934261b58d02961f04cc0968b0e99ff16b4159438987120dec1c08d0c99fb141c67dc5a9087d2ab61b78aac80f7085403d43899a1233ea1c2c6b30cce09f20b9cd0f02e50df61b9837d15550dfe1bf8cfd071233fa1bfc37f07090dd61b5837706ea341274fc19104fa140e72285029a1f0dd41bb83711a252ade55d836715610d56119816b042a1c1403d83550c0235fc0d94aaf955e2ada684c38719fd2abe557836915910e161c08d0e82e705cc1c283871a1d05ce68483891a1905c60b981710bcd2ab61b48aac9d1f138c2844b1b9d1e2a22584cb0917fe04c458d4b09826604b45844a1d978203a45b743a5861e0e92507c5f5143e28340978a1c8beb17d45088131148117d6099812d141d001600980050be93a7626e84fa9d370dc41b78aca9be702fc2174a95838a072454a4d9d9be637fa124cd9d0491359612c818f09ba37fc2dd8d649d3328c407c8a509d2f03c450d4e9581ce28da30cc619020e03bc07d8b468c3318645b480f5168518660748101177903760dc861901b93a4e51d8e9181ce28aa747c1c5152d3a3607780fb16913a2e0e88a669d13296c628837718b13a1e52581d1149d3a160eb81e9186530de61b8a5f03ae3172741c0bf1b1219943588e2e9d032e4c51281d7170531967108d8894e331940eb8a709cff073c0e48c7a9cfb07245634e7b89c6149273cc0bf1bf9157e2ae855f0a41001e00381b29cef08fc0d94e75806e0182739cc41039e30e26c7c4eb0a41173e2e785828c570f3c301c3110761045e6a981bc80070b641088603022e000c0078d8e8c0718ac6b7864d0c0607e400280769b1f08c46c74e71814a0372737c41d1cdb0c642d74e6b847206e2734c55b06320eca733c6ed0aa9229637686c28bbf17842ef89648f2b229405d80bf0f2922963b180bd1149351612e81151a8939962bc85d09cc7104c2d74e618072018a72fc323085e1abc35986d50cce14042d182789c4f137c27d459f8b3a167c7134e5d8836117a72dc3ad07ad396627185069caf1a8436b4df78a12141c0248df69cab137c36786e70aa9394e197833f0045394602180889c9f29f4726cca506d6329a15fc2bf035e32c2725c4df09fa37ce6f986d89ad335a402d4be3817a38ba57dc2f90ba52be65f18afb077a2be25f1c3bf07822f8a724c5a90a11391e358870296a72da45a9812f15b9388e71186649c8b1b543314e4384b202ec13b4e4184b209da71fc5730d96184271ecb61025e2b5271dc4df09f938e61d085549c6f137c0f985569c6b0e842504e3388f6351a718c48d0b852d065a08acf025e2d0a14dc5bd053538be2048469085538b65b18a1f03ae2dd2715c4df03e60e842ac4e29881611ec05f8e278856389613b8e218cce1aca5fdc6d509f52c5e0c68dfe960b2c5c5824b6b878210b258bce2116d604c458b4b05960a2fea711c6b108552d5620d84b6961b04cc0968b0c960b2d540998b049c4304b40978ade963f04c458f45e58bca0d6270fc17d037d387602180848307060c0c285ae9c37021417a80829c3314641af4e1781ae0ee270ac1e903ca32c2709c08f0132284226ac4d50991087610e8e1182ee080a0f2c1e5152e074c650402d967a00b45cc41e583ce07340f28a889c1f137c2804e0d809235c2705cae901ee2b3a704c49f0749363e1088d8e9c0f01140694d8f80ee18146c740a1814202945684e058092008a701c4ed0b5d38061f5851306b509362c5824c9bff137427e4dfd8812118c2154dfb8db61b3a06bc41b0965034606b801701a137e620a843886a713a40ca850886930d2400d83529bef0c441a54df584b237ce33382749be3105421d4def882a10fa6f6c341087d37ae19d8de9882610f26f3c5a90a12141c024831306953796209843a9bc7097c1494de1868214326efc4e90045377627484e70045376e20a84b09bb3030409b4dd789ca14226eac69f0d85374e12d82de9ba3137c2ac4dcf8816129a6e6c0510d1a1a246b18d79001606ca6e5c01703411b7636e851c9b93010c04142fd85b20bf269ac28f008a069a2fac35b0bea016a37cc04f08961be469a80dc9b8f164c2be45718b0e)) (q (ReplayFast.packedGroup 6 0x15043f04f3b8cbe187a79cc1af0a393cde00c801d01a53cd62e583b89e6722942aa4f3180421092797c52d1bfd3c961d083c49e47359c1cc4f21817e3b3278bc2cd0b893bc6283804903412636242898c9ddf15a425d85d0816302c40724ed98d72128a65dccbb00be2a22767c4bb05f2175269dc40d097a34ea760ce530a0d1d8605f87609d5709143f54e85849e165a736c95b1ccf17844a84e33817e38ca72bc4e30a15389618f89109bbf102c2514d31803200841a54ba389c616ba440c2c1110111f623d847f133d11c615f896088cb119474284871d4226da232c47108fa1192238c9b5137611c44c5447d88ce11f44c84465933e11944e648b1890e11d4458486f88de21ba137c26d04de008a5cdc3b907ad2dfe13684e90b5d2dee21885c2938b062c13a49c182f606824d5c5eb073125ae011826d1d55247e209891e9253058c09a48a19dea0eca16bc2d7114224a249cc4bf138124a617783b90042007c00d83171d81249606d8af090d30644434491f891a1162466c4e11401231e00f801b0199231627785ae917b016408847bb83221eea459c4c5138d228616b8415024a12ca44ec41511130124022843e85af0b5c7758ec890d7099c17448578812271242ac191031e1eda16bceeb05ad1e4e2f0895e863302fc21542d785ae1e4a170c9ab0bba267a16bcedb05da0b8416b831907710b5e42a82ed05ad215617083b490a7112c57548458bc2216a3d6c6e30d191e9620485e68eeb3c8c36b42e19dd60b8223bc50f0a120d146ef42e185c23b221c1c25904e90b863c982ed05c23c5c3ba812b0f5a0eac1cf8ec71e0a3b6c06084770bba214c20d80d70b8a0b9415a85af09d2138c0118961068a1e9428786eb03120e0a23bcec7018204ac4b4891d08ee214c06b811301a2059c42248538f623c12422c1631d9e2dd41b48b6e8f6312542e147ad86720ff41ec85eb1da91dd63ba879385de183e307877c8eeb1dd476d477f9de209ea3bac2ed05c20b5e76382d71dd11db62ee88d485af03041cf82d703223c143ba84df0cc61bb42aa85690daa383c191876d0bba0f2448847758eae09f23b6c9690cc6199436a86b11c1e37f41918ee30cee247216bc2d71a62177442d47619c4a3ae23aec6b30c4a044234fc0db0d3b1acc312810e8d3316b417443c987fa16521e3c41b08b10b8617682ef0f4e0f243bb82ed05c21e9c1e4869912723c4c1cf893510aa247c467819100ea09641e3866304ea0adc3f243c789be1a7c376876d078d1a6617687a711160f2617682e105de0f2434c878305de0e7c3bf87530eea137c0c88b1f0ec21b3a34cc2ef0ebd0f261708e6505da0e7c34c869d125221844b68975064a064403a84dd0792395c280469d85da0b8434c80c11e260e7c34e8793064a1d7433186af085e10b423085a50812301413d819110ad1e4e26f88cd10a609640c885d104f615a473386628ebb137c34f86ed0eb91db679285548d3b0e7c17682e11e261a6434e8e6512d613842e885690aaa1bac330876c8f1f062c411476d818225c446b87571c811a767328ed88d3339941cf86991142211445e88c5064a01d426e83c90d3a1b4c31184fb0a5614b4463889d0b8619dc230842911651a661cf889309be2224192883d00ea0f2434c87618dce3bba2ccc3ef0ad216623abc2b50b891a86020808885c33b2417782e10f260bb43d382ed05de0b843b0839f0eae1e3c3b684df03220c9458f86cf0dae1b9c350875d8aaa3c941e247578eba17743ab42bb84b20aec13a42e185c23b6a2e5c3171cd90b8617687a71d8e21ac3d8839f018204ac3d6892503223c5c17683b30042006c18b80d5035212cc5bf82e10b962dea435c7b1073e3b1c49687ad80ea1eb47744869831e1ef23d8c2ed1d8e1ec4060812b10d221741928f170766006c18b831101aa12cc5d182e10b962e6a434c2ed10cd1ec643585dd10d11eb60c883251e411e9e1d983198042006c18c47a589c215bc2aa47938f6217743d3478f8f2617743c7476d8f5a17743d247618eda17743b04d0f880e10aa18cc3190622343a796c7871e5717843be4ed98182178446a89611db2138433186ed1ddf15542b485d08f673bbc3d94f29831e1fd2793c04101053c962b483ef0b293c8e358842e9e432c7c72b83c89e3f099c2d74f1d92fe3c6e2f089628f671ecc2ee87a89e330c441d94f178846049c2594f15831e37fa789c3010ba93c4619284289e1f160c2ca4f0d8bba1cf229bc54d0a6e20a2760c023019a3b02785c1630efd270626089c086ab023c1aa46bd8d7a0b7a765cecb1265260e2ef89830bc6259a782cf051e131784783c5d912d13c164c385dd12cd3c0e23085c29e0322642f088909dff007c00d80d29dfb006c0d34efb8b52148277cc6b10dad3bde1dc8ef586320c442834ef3841606140bb85088d571c2c13bc65f0d5609dc778c5a5085539be73783b88707198413e417382e60e0a777c5d90f113bb620f80e108bd3bae18185d49dd325cc2ee895e9dcf24042ee88f49a93374c6a48d849d933b244994ee59dca176e2ee85db12c93b964c285e312d13b8e4a78ee18bba250a763cec711213b7e75888909db73b6c4b14edd92c6178c4be4edb8bba260276cc2bb1c813b5e0ce850c9dab0ff419c83989da7063c5c04ed182ae1752767c0c1085e1ab409a4ecd870a) (q (ReplayFast.packedGroup 6 0x285650a8a65042a2a327efc4eb1fbd22a61fe833907b2143c45486548de3008400f82708dd710341d086f10dd6155267dc34119f6378276bc3471dad22e627481951bc121ce2f0894290d3178446a4843844217aa3e6c7cd11720634421478f90d21e3c439474d831e1d326b5cd6b10253fa61e88dc88f3b1e7405f876a9fcf096c0f982de9e7316ec79c4fe58aee335218bc31709520ee27f1cf5d00453f860ac84b095f715a457d4fdf8af6148231dc0190c753f7601f80889fb7149c15181169fb3066c7474fd789a21752291c57b0a450a660d7825d05313f5642f897503e623e258dcfd5163629da7eacfd5039e07246414fd598d6076c6504ed5809a013c0298a3882cb135c0b24eb788aa045a71ac4151f9133562e88ccf82be174a5fec3391daa359c2874be1806e02125b9c04708712d462068e34965b13ac596483996a220e40988bf896bb02a405684b296b3104c75b4b51826620e257fc133025a2bfa58cccd50a2e328a389c517047a1c4a58ac97b11f20bec46c41e7811a016a0e6c1e7162a073466781c519612c5658a81dd0396327258acc7b03a2318a0f3cb1503ce07840ea8c60962b07340e381d919412ab60f28aac839b320c63581cd19112c1e19084fa96072c0c098812d16312c0e583813317f928165028ae29183230456b4a9d95d22d740978b72947b2d5c0978b6c940b2dbc0978b5891832d440978b628e1b2b8456b8ae307d605ac18583670e1920e658a812d160514c62988a05105a20e429488328a9320b43e981910f8514f60c5818d118114c62a4853d105614c4414453d8a5614f441845498a7215142a489fe941300ec4e04a059412281429a8a00941314bc2a08a088cb3059431b865881e32f8451e80f301e22a7251ecbe1146e042c51e4be18212041c0778be09fa7354c0df4fd19eba033269ac17b1a692d360778b4c9d2f060c1014b4583ae145c0024a35802e3f4207ec0fd1d2d28965a28a3514493a5e0b086191d2e29427e2c04900460cd47e24b0180d601a45804fd1803e0d327e7c021003e09c418a4fcd81ce03c456e46838d06181a6e6c03901a506ae6e6835b001a004c0d54fcb92d2058c3c44fc9875a12da7e3c0a701c9092604a824900b53f1602481a89f8706ec0d044ed89da14923aec75d085d131e263808a9f830ebc2584f8b80923e2a7dfc3cd080536ce04e8db28c1b01343064fbd8aba3eec2ae821f040d3eee17582d69f73354c0e04763877a1d8a7dbc3e3061e0d620c2c207040606142b04fb5872610022bfc55d0afd2d1607d80ef16893ece27285629f6315dc2cb4faf8aee158a7d6cd891f5738846fe4fa98aba0eca7d3c33b0a0d3e9607480e714c13e8e12d85e69f43036c5ec4f9f8a4a16ac1594e7799f614322f4c33b1cb106c60b585e90361093611b824c80f7023c03d4705809e1c121aac05306a91c1e12087068e1b14643868e769f3b00ec6a5467d8cfa35527cdc0c11b111ab620580bd08561ab46a74f999d462e5c54e80e917c12abe1ba8aae88b7038422d4f9789ce0cd42834f9581be02da7c9c08f00050d2e1a5850e946b03ec0738a349f23056425b4f63808e034a74ac15102953326274850898ef0b1c7b1421783e6085a437c86f10e9294630c8a511d2a289a388c6670e221702599c335082e10fa596c5750ac52c965928cc91666084c6404b25964a083c10a8b2c964b2c941088c769f1f3dc47c7492f823e24ba7c7c41b0b5d0b6e0f982da9ef313942848f8d1ef11b9601886e49de316ac0bc8ef09d473a8c08080eb1479372e00e8dca9f1b01242834f8b8622008a5a5c5ab0a1128b67c58b73145a03bc5a54f8b9f1228f407d8bc49f13039c0748a5c9f0f3874287434b8696139c2844f85862e0ec2164c2af02b60aaa163c2c705921f127c1c2970c793d5e211811f13730ecc25b48579eae215c4dc411d823a12ca7c0c7ff104e0fc44034f7f9ee216ba7b2c24f0b3526ee4dd87d6955b3d945348aad18c53df60c58d849ef7344474d8d1495330dbc1c38a989ef313942b38d970a113dde131826500453dc61348f769b07010c6c14f659ee23d927bbc26b00453dd6200859a99a3334455481cf19713dce51f844b157526ee17d87da93171204243898a931b23fc17d88da88fb11f44c689ba858b0b144484f7183b6071453e4f6f871a170a7b6ca9f199e073c6584f6b883e09ac2d74f6982be05741594f67930e0b1c44d4f65993a2ab45494f6391320b0c3fa4f6191b60af43fa4f5f91de0bec46741e583ca07ac0f381d514f53d7605580ad0b5d22064408c9d03ae2a4a162c967058a1faa7adc827035e27da497c423096522060e881e914f917be16388808a07120423a892e84eb140c13a44518b7a10341d084c50bde114222cc45b02ba11627acc4df0aa92f365348bcd01de30a2228c4c5081a11427abc40b081a26da4e3c475138d22964528d209bab375413a4ea989da3aa2320c3370c813d56198843e9ea706444324f51891637923d2c7a50d9d2c7e1928775163d3d3e6c683f69e9b14bc3fa467d82be39922fec67d0bf93d2e710842c9db33b6432e47038b7a09643814f4984b20ae43b04f478af214826eace451c1d0f166ea83c48f77063c3dd46f184b216f43784f458d221b5a7a1c2cb0b89270e25f84c113853d0626f85569e7f06447254f3d8a7e) (ReplayFast.packedGroup 6 0x214a02dc4f9006a016a04ec1e303ba28340068ada80b71a3c2fd868d0dc60db402d8a0d001a2b6c2c8809d0a9d016e04b805a813b1a241ee8053013a0c3c0a88d79046a2b7a00ac24d06b500361ca8ae900be2b846b38ad5006a00340a98aeb06160db41ee805304aa05340a78ad1159e01a4052844b06b21a1c34080150ec605b45728fbd15b100361f78aef001a2b6c2ca8254872b0fbc2308dbd072a01921b6c37106da0d94506857195d2017c570430f80da2b940358ad9001a145c5778ad70aba35b41768ea6849b1eb42a7424b87963c6211bc15315d5000628a86090002002c6b4400d846e162c04e83dd00a60dbc1258e010612003418786130d462b9433d83bb0ae2154c1d9424b8cae09340e88ad70b16027411b824b041a0f74029868d0d121b2c6bc857100d6154c7538ad88caf0dbc11b83dd0cae194c32d86890d261a9c70085711b660c24187855307760ecc57246598396359c56a46298cb218a223ec47d0912262a57bc79312e120e641c8b5291ef235c17d88f694bb2bdc52e8c4301ea2f1257bce9901ee04345de498d931a261a579c8d505f623d241fc0f7020604245a147558eaa084c1078af68eab2bcc1088bca8ea320fc3aa80bf0ea120fe05d80bd107d2c6e20684a096132c245d583c115cd2c261e183bd15c908c61188c6f046a31ca118c231047631f2548c30b1c0129ee024835094d300fc06a4609847e075c3044a6382ae02da440cd8d07f11e5e1b1806483d707ac6448cb103922a7a0f5c1eb03ae072c53441eb98c6078c53e41df83be31ac0f58a6283bf077c0f08a888ecb1e5c05f876483cb07944408f6c94f339cc7438a6094a33bc40d14a399b861132511c1cb03ae29e250cca7717a203bc618478b8c321b1661281d7149118660f181cb1495000e0018fe50ab517d63f581630e89156e3f5821f8bba1fda001c5c30c32000c10f85970aea3f4c2298494843f093c10f8495165a114c7e9400382de170c2e28dc30c32000c2c9849508ae093c10f82f10ac60b342d5815f0565000e2e2844d00060a2c16642239d021b1451781cf170d000e2e2844d0516165c2ad816f0b86186424a845308ae10042ba8159089a3f240a98f6902be16ac13382230ace349c1e68d9b0296000c3ca8a19144607a42a3852f0bea1e2a511ceaf1ce6073c0738bd89433286462080e717b928662a3852f1229000e7408e130d8a33445ba8aed171a000c5af46c596f20744511455b8b8a0ad40b785c308c218647f280b9051a1254068845305ea0bbc0a48e61143228e46cd8d350ab616bc14f8e970ac6164c362844d963611345848e8a8d8b05c436287ea8ab710041eb855b1d0928e60238f63003e28e250cc5c5051a186406882ef1432011c7b18fcf14733d74272834e9433366c2e185c50c320a3406882ef05ea02e415a84611fca28e40228a189473366c2e185c50c320a3406882ef05ea02e415a84611fca034c00e81a9143305c4362830712be24cc448896911aa216c47a832303220bec64546c59d923ba476385dd1cbe19160c888668c371f1442a87ec8c3305bc7f285c3091a134c20081591c69113658d81dd03c6072c53d4449881a113a1b3c92700ea1e021b0c1150d8905be0b7836081fb186452880fd143e03ac51843619fca05c648e85dd122105be51c879902de0d9c51c8153089205c41bb836f14b60d8421b8e9086c316542ba816f02be11240b8837706de2a941b38a3902b2291424a8443091a38f45418517047a0a5c738861b0c3a358c3478e6b03722a44009855d06c20f8c55f444982ba05bc224837706de28ea224c15d02de2f9c1b88a3e82e305bc5f3837102e2057c55441718b2a15d40b78be706e228e41b38171052e286454441718b8a166c2ca857502de0d9c15a8a3902a62f9c1b88a6101360f741218a19151205c40ac8a4682e308f402980690df635e41ab8449089a35fc38081b902d605c432281f097cf054c5638c5902ba03bc5f64a3982de01941bf862b1a060dac563462b86e20d94558436782e6018401e836706e60da41b78d0086cf18ac68183671a2518ae1b2836d1a0905be0b78065157605740a9862b17d5286671e84311fa518ae0778c5482df01942ca81530aea3f940b98be7156a295c1bc8aab02de026c269815f02ba0564221848d154628e45218e3d014a2a047a3829707b639c455986150aba18ac3138a8f143204bc6bb416f8b2a15d40a98a5702de2a0471e8437145205740fec0e7147105be2ca815314ae05642a98a431fda0eb4734855d151e05bc6fb84371452057c051812d03fa2a8a6fbcdf706913fb625b8b5516f612527a3c4d302be05740ac8443154628e437d8a4297cf054c1c38c5102ba03bc5f34f33844e093a71ecd591bae38f2759c01900420d3a71ec5c5037e3acc00c8d709c732b141bb8d0a98c3138471c4b0f8b523d1a09cc075018204e254ecb0f15392d6619d8b5897e3096c7144b838afa1742250c3a11e6612825bcc1d703d22e0a5a7c21304222de21c4c37707112c4e71e8b4e96232c445f8813116c12c260eb81e903c6318255ec4370a1d299e28b8abc942f04c45894a159b163612502cb091409284e50a8a671426083c50b4a678422084c5334feb89c614946ad8e8e94ff2b5427c8ae094d729fc0e58a6a9d173a2c5314a8d9aa20d42001c12f0005)))) (q (q (ReplayFast.packedGroup 6 0x174a11cc32509f508de1a1843e83c3391427f41b9831e392a0dbc3d91b4a0f520dac1b5017a02fc3b441b58f3602ec45541019d4204042408487136902860508b35164e083c59741019d422734750847b136d03ae0758b4917be040451d40eb81d628ac07a8b9481d703ac0748a9a836712f44ec410393ba270c4f440a59f3202940d98b47020628da0d9c0f701da289a0d5c3a1078a2d42078c0f114b905fe12d81911fce07cc75d813104f505f6060816b98ca10ba0b4c3370881042e19d843d0b52141a083c499087504161d6856681f3008c68e8f5481bb01f41a183d6814b3a8c07c810d020902860508ccb0426320a050c215042231e2045c1571d29016e1e68ebe80af05d4187405189ca1432009c55d0415002e25983b88013082c1768204800f147c2d7400585da3a9c174400195c6000456b8009159e056c56f823d000e2b9c0a78ad30136002c506837107ba004c00281d715d9002e0058064801b0d946ba400b800e2b9c1ee8009159e0554568806900022b5c028814f15a6026c0ad8adf047a022c3648d790d120574575836306da161402b8ae9088a13541af8e190b8e14442c08aee8013001c57383dd00022b5c028800b15d20034569809b0012112c575815f02b22b7c568823d00d235e434480ef141a019402bc36307222bb435d8ae08013001c573800d15a6026c1ee800115ae01440778a0d00122b7c0ab8ad100d2004c02b8d790d121e5c1af40578026001c573800d15a6002456f815f15d6135c1ee809b01de28340058ae900022b5c11f823915de2b6402b836307220d7c570868b0d121b2435284c907ee0fec2e38b090b0a15fa02bc00d15a603bc02d40138002029456b4009800e2b9c0068ad307ba026c0008ad7047a0294004400d800e2b9c1ee800115ae00340a6815302a228345688aeb15be025c22586fa8017001c57383dd00022b5c22380f315a600340a68151141a2b4456f80970df5001e0008ad7002628345768659002628340058ad300ae2ba400380f3159d001e0098a0d000e2bb40008ad702b6359c56f8ad5047a05ac06e81b280af004c6e18a0c800f190c34780a115da004c506800115ae0d8c1c9838f15d22b8c5708517000e1114223805715d5037628b8ae28143004c02dc0651419015e0ae8ace80272bb40008ad700b6015c0498ad3029e2b3c0a98aeb02a22b7c571829703ae145c1bb844b0e26004c0da405780b6000456b81d715c6145c1bb81ab047a2b7c0a8815b00ad016e02d8aeb07d22b8a02dc15d02a6015e56780ef15a500561e584008003016c000814f15a6015c5068dbf054e2b7402e8019037e144402e803d15c201941b1803b02162ba46e18ae715c62bb41ee830b14fe163400a40578002053c5698057020e2b741538eb701b900060008dbf1b6e06e2000c0a115de000450640a1959e05f40de829515c606e450680ef15a605340a9815115a202845758adf02d21c5a0bec01900ba28340bf8ad302fa08da0bfc1b7159d05f60ba8ad5005205f456c806b02fe016c569814d02a22b441748adf05b208ec0f08db515da2b9c1c3809707be18320f0cad915aa2b6c117820f0f6905a630a861d1af61a3c0f0816902ea05f456a8ad903f20834107824f15b507860df851115c62bb41f48377072906de0778a0c80b7078456781b7141a017400c803b037a2b54153805b15b906de0f08acf029e2b4c0838add1b3e06da0f0c32b052a078450680ef00b22b4c0db814d02a635640508aeb0a222b8c38b844b07d21874347835e865706f400c817500ba06dc506424d82b217520f0cdbb037603640dc41b795aa078c576405795d2382c084814f15a50006576805715a6053c56780f50001015e083800195ba06dc2b4800115ae015c56782a7030306f40e181810a4106de1f58ae2800314540eb823f036e2b3c0a78ad3012600041bb8ae2836f08fc0778ad3029a054c0a88ad115d62b7c0348297036e1c0432180950cf61c1c56d405781de2b4c0a98aeb07da013c195805715da078412686f30d122b8c1cac44b06bd0cae0a88adf0482054c57583ed029a2b4403486130cf62bb4126c15115be09040a98aeb0b9a0fb40f085730b0a162412a8ada83c3144c57141b9837e01745678aed0036009401d803d14fe06e41518adf03c22b845768ae706f2002c569809b009e2b8c1ee830b049a1a1c344868106b60ca456c83bb1612157c1d941e180162b4c6e180f315d106e6567800b1f9a2b4a06ec1bd003a039204ec3db061a0e9a02dc1e115d9002e02d8ae3001a2bb40058ae9072a2b9c6948d6700ba29fc00c814f159e111c0df8e5702a6117440a405b829e2b3c571800d02a22b7c5768d6700ba016c56a8a7f0032077404e8adb15ce36d46e18153037e2bbc574845d15d6175c56184470b9a274a02dc05f15d234a41ca8ae6801b2b5c576800d15de359c02e8ad5007a072c005870d15d1003656b800d15b62b8c57681d100162ba41ca8ae71a522b8418583730a2e08cc02e8d67004a2b5453f816b0655002e5768dc31ace2b9c56a800b15c5003657682550b262b9c0068ae28017016c1ca85708013013c14b80091af2185c6bf800f03710026004800b01b90db61ef8da286b701ac11d8d78861f0c54702424d86b6144428b8dbb15ad029628b8aec80b70c2c1b683dd00b60d640a78acf02a6) (q (ReplayFast.packedGroup 6 0x16bc369c4230842008a23cc5a90e2d119e23384791025158e7b98aca89e713cc0ff85628d23108c05b4661916627c2322c4bf097a2652309cd4d0b8100e601c8fe28b3b19143ea818d031e212a2ccc001171608445c845818f7a17843e1454d969e000228ec443090611bc4cf43a5874a36bc7db41f19b1607c227dc7ad06a6394a11cc3250eea08e2251c483132612144e6438b87aa369c1e9431d8a5a137458342c58a5e392a09ac52d06ae16e436786d70db61a4430985990715035e17a878680df1da416280d705ea0bb409a88f512a21df44b381151c6224cc33b806f1f360b0c3f5406f8182102c32e86650d7218cc3588dcf1bb210b41cf806f06360f5c38941b189ba063c0c9c52f0b0104d609a80d705da0bd4162895b11e61dec4538768826b0b144298765127a04d45ac891b041a34bc17a84a30ed220a43fa413590a60b144b88853058a1d9449e854d12f204d448d8f5101723d342a682c512f213741068d2f0ed23ca42c041358a9a0b14429897909ba0bc417a8765094608346978115127a1da429685dd1e0a04d418d84fb0d9e19bc6c382f91fad04d629684dd0826045439c873b087e02e42c081631052064c09a862f0c5a198436986df0d7219bc6c484fb0ec6361c15c831d0b3a104417c81b10a3a174a429c76505da0bd4718876911de0b1425187e50cee242c414c163058620a2251c4a30f0d1d963b482c505ea0bb4106847b10a61dc444280bf0ec92216161874490a703046a386a90d661ae431a84d91a5e03046a386b30c4a19dc47681630fb60b0c3bb44d9822a353c26c8dde8d5b058c23d86ac8ed30bd417887690f2f22440b1875e8ed3214c06b82f105ea0bb42e18e3108c21d7c3cb88848a9b231478188f7117a153445680bb131e38c42e287691265263e3ab891d9b12199431981631a9d23de17688f50bc623f433e85dd120122f617882ed110a153406b82f1112238c42e1846102c61e5a456c54d01ae0bc417688f3111e2544453c7e9058619dc4878163105302ec6c48f3b0eef121445e454d81ae0bd43bd82c505ea0bc417687710ebe1e1c3be825b0ebe1d141618e29094738c43bb42c585ea3cac2f088f7115a229c41480d705e2254408a82c50a9a1faa162c9511e0e12242df82c504b63624388865d0b3a1ae433784a31d9e0b72388c7111b1123de2f088f71222035c4a88b591266102c45682f50efa045445388290b7e260c4548923123a362432e86650d7218cc3588dcf16d604da48ec5bf05e20b1247bc79311ee20a445388ad123a258426e85811317063c3f5491d8a56258447bc5bf118b3c1445fc67d130522b617688ab8bc223d2453c5bf10a70bc4780482b81761dca414c2f505e216fc78080bb1e5520560798a1a8f5b1eb428347b580362e6a06ac01f003603523d6cddd033a143a3cec3531d811dbe3b787708f3704c47c9476f8f120bec3b74797911e1ab44454769856a1d966328d468ec7096c08a8d8905ba128c7678f668eab1e7405e80bb1159035e26580d71e091c5e05b8ea88e27389449140d78b86035c2668e5c8e1b2dd450f81e916cd1c1e5ba8fa5178d1c0612d81b88cb3096c725423b847a08ec64d44578cb2258a13dce2104f5035e22b815501ad1bee47b89728de716b476246e389fe12da362c0b30251113e20684c5089d06ae25e83f10355074e29981d28c570dbc31543e187c236ca1f1c1cf0d890e961f183a4801b0f74006452389d6148a0f3c02703cd1b2e2458dea8d93019c5804355838a0d52324c0530c911b161218e148d7703b47c446a3899e3baa2a1c269118914de2a185368d27263c4cd84c1132d1a360228d4a8087010c18883cf06991a0e25683b88d03157469c467b86d22a422e6c5cd1c7d196e06380c31d51185626e852b08ce185232cc1630f05195e7a28d168997132c2ea815b1cb90a6e17c829a853316ec14c4643837e356466446158c2a10a20f7c539035e07ba0c3c1bb030d187612e829a8c33137479c46178682396230acbfb0d5d184e26e852d0a35182629d81af197905be0b78f0e8b0313f472285808b23133c2e8458d899a04722c5c18b031a22fa2c4c0af04e10ce619c850689ab13543aa8af48a3b15a428e43db81b60f6a2c0c25b04f50abe7e982ae8aff30d45ea80ef14f90c9e01883270d0601e22b9c1050b523f220eacb811862039c5e841c783aa071a2b8c5ab04d609a4760455f817602fc3bb454f918e13d469f8019019909d612d82748a7f139408280511cb6010411280808a530ce4287450b8a56367227fcfe1025113560378755179208545ed44c980320074067445d803a00846988477069d111e0238d70888b0a3c703443d8eca02f405d88a687f7030476643f7808635c21f5c2fb12390f961f28e0887b702ec15c810f1e7639021e2c423084234920f5cf770b5d077e1e285290a661fea0eac1eb03aa077a1e2c7fd0a7e20a20e9c52d0a7620aa0e3c1eb03be074c0e38a7683c3063c0f0827c874f0eb46c04395803a005c0d2436d89a6057c6aa43659bba142a1afcdd70092366a195c32b198a32640e48acc8657288c54581e318d90a5e14b832b0d8a0d7c26b8a7086bf31a40eb8a74865718640f181cb150e135c5414297852e30c464b84d719250a5e14b832b039230e426b8cc28657298426b8aca852f39f465f423f8aee) (ReplayFast.packedGroup 6 0x19b44918f051306301433e895112c20ed41d082d30fd63ee442a43678902121c499408981123c6a15fc18f07050226044886883df058c42d40898bbe022429c81ee853b097414e41ef858216d42e082bb0e1e1b8432385bf0bc2244402c8f050cfa25842708f3903de15a41218596857717843f54089857616fc16985ef15220bc4160853902ce31142fa80891e560b042df82d302ce31142fa8163126602f45cc8f05099219f40e08470811324e42f489ab033e3a9404482bf167a0d9c42f4a9b866a3dda548c5ef0a7216fc1608f010b6a1704385865f15223caa2f7c2f30bdd2a6606380c31bb917be17a82ef0a7216d42f785c10e16197c2df85e11e02216c3f58f7d11e921560d78ca885771e4c15d85b50a720b042e0870b0da238ec2f0885b031a1faa15dc2f1057520f642a861b031a20f215dc5390b6a17bc2e0870b0cbe17842df8f010f261fac0c782ba8fff1264676446d9bc211b467d46dd9e16257a17fc2ff0db914ae29587fe889f16dc22741658136059223bca0108ed273e21a89ce95230ae47214a87803e3d5a500c4e714011c4e03487128e0b105c7aa435581221c12017c02f06a92a161bb8b4488bb006422e4629813218a2489ccf515520dac67942638b5a0a0c131407d8766244a025c07d00952a0e19b849887ef16b4131cf5504c60fdc11b8f7694ff05442ea49c79a1e16ba114c487138d0216114808492730cec287456592721592538c5a90b561f5405b4a5d824a12da51dc2d70969285e50285171183230457f8a1717e528de1818fd691c716c447149ab87fa0cdc4d583d88b9b0fb42e64a2788ea240a50dc3251259238e2d985b511c527ce03a8a1a871317844f9437f922637c21bcc38906fe2aac1bc8ab494472a6454d837719b9286e05e8000934f14144d34a0d8b6616c44a34a018666141a4f8c3b11abd27a67ae80ce8a7314e42ef49dd8e8a1f6c08a87e88a733c2433e853893b70a942ea45398bc21fac29c896093b30d0428349cf815a3d8a236c4e709d20fda233c46708d926de2728f6a936b394c6ee8506934f10c42d749a588023c3a4d1c3471bb926462d589908e832c943a0499d9b721e6428749919de2142248bcd3f1eb91af626785d48cc315542b485d28b1b008400d81a48acb19844ed454f8a9e3f4220dc41b0b1914de21d838d087d14ae29b852b0a6e1af20c2c1850ac9244e20a86e3015212da406c5e10ed11f2e3dd87ca901710542d7446d901611b440648ed80022d3c5b244a79cca3c121fbc0cb094d0f4e1e983f707a9232e5b9843a914b11d424389ce910f26746c444a7818a008a0ddc1bb0a490b86253819305c1102e2058f4b1b110ebe1d785608ff71a4c25f84c51321129e2ec81931b250fae46583eb11d9082612e81f3094d06c60c1820883271ff40d881930eff0c04789823f0dbb099c0ae8159000a0aca0c9c91b032638c40d8877f05de1b723bfc2eb03611b7646587fb0ee506c63fe891b0dba06c47a189131fca1dfa415ca350ce91dfe41588ed110e24543f0877f122e096c29782c31c9520ae2bc8d550b8a0a8c29346dd92363c5c0c9882b12261ff447688a50cfa0bcc3b9890f0dba232a452c91b1c62064a28ec5770a3906c63fe81b1122520ae26785d502ae3ab20d8c2f505e219f44768887122a1f8441581b08dbb245436e87e08ff7243444383db12211b7636e840d1219151608a840d0a891af63fd89a2894f0e8420681150d7a129a1b6c36d1cc915164528e2a8a3b151428e43db82c611bc1ed499d822a3b624cdc6cf0dce3d024cbc1f31ba1265605b82370045242e12d8f3e90a3056476843a5893e0e921dec85112160efc1de8b36921733641e18b3890a32cec67383c119b51fe621f8441082612622bdc57b040d022e04585d48eff2154443419392161ff40c98913122211ec3fc888705de19f43b9891501821f840c7852f1bfe1b5c36c86b10cce1dfa3fcc2eb0327064c26587b1123516462bb8590874f15dc1d68185074d1ab62bb85d08327242c0c988ed121e244435687728dbb137412e85bb035e14bc6a28eef0db9064e3fe82f305ea23b4489890f110e21440c8867d04b6064c23d827a832726743fc84dd017e064a13dc40b017e09ec18c49938b56098c1018fae931f138472349198aee16523fec9190bc624422a2c1851f0a3a5a28ecd810a3a3eba295c5450a561ff23fdc5390ff5246e48d85e1122114fe00e8f30820b0bbc272853f020a0d1410082e30db523de3698fc10045181633c85ae8a3b13c41d844a38a3a128a0b6c02f042605b403b860503f123160e78bd8917b14bc6b2478b8f1630c453081c9187122ce24e83b0915b386c0a5483394620dac5e0465183b62a120bfc6cf0db219bc328866702fd0d8620683608fff1ffc4198a010a8e269a419c53b0a5e26923ffc7ff105a14b4419462b8c562b1c6848d0c914f16ac2d68885822e1492429c39f1a3518ae73f862b15751f560ae815b0ba91f361a08cfc8f871eb40e0468d9eba10d434647ad89d205d4284478f860a3f5a3bac301047d1da63c787cc826704cc58947658eca04c40978b708ecb00040968b1c8ec7313c60e812d174904ce5888133025a2bf239ccb3d0266311238bce8f069d1c4e033806d16151b7e2548f848ceb347421f462785f623f217ec2fd05b219d431381188db7))) (q (ReplayFast.packedGroup 6 0xdd61ba84968be70c142ddc8b905650dd624c853705e2093c2cd8982833f01d412f85af174613a40df807504be16bc2dd85f30a0a067c02e839b06ea246a2f9c50f1b7a0a4c17885bb087617cc080816705e22144127859b089a3fa43a045f3820209442f98dbd0ca117ce08081670fea17d429c8c5a8b7701d412f85af092e126419d8e77033e21442748a7113690a4e17882928b23174c42889fa85270bac149820689b31a4440b846f104d11e63ad818d0f5511d61cd847485270a4c4c144759b7211c60c9846509262aba236c99b1c750fde495897f0742256a03ac2eb00e90ebe0bd8db0841316f41044287904a280a042c041010901d6179807509960a1a1d3cfe513050cde6fd8b16850f260c42882d31fca02247b088ff0f0e059c1ec8bf9022a256a142c487144d09962d5847880eb22fc03a40cb890e032a03ac2f100e908262f98d3a819711d43cf40c5818a23942dc88ea818b16ec2de89d480eb031414280751306191c14383f680eb0a1406280cb01120824304808904ca16b437180751d850a1606282851695041e23886e0819703144c98982818b0cdc06280cb1306041c4b887f50b2224f2083c089074e17ba065c0c5020e02e44c183af0112259c46d8979129a23fc49e885f12fd031619b82d3020e3f1c0b3846d018a25c47b088650522032c0c683d91851032e7b081670bea263c5de40759f8e3f7403a40c5820e0cdc06580c513c60222236c0cb018a0e566ee880a866f260c19b8647066e260c08380b904120e5404488a908ca256c7658d470d521acc35c863512ce1e1c26c88fe872b13947d784c9040508261048982866f260c0838209052211b414983951aba0cda1c4c5390b821c2c368818d162e38ec1c448139ae60e6a3d2c229031a1ab6243847510d91a4624384751025191e14980890c1116462c8886488c7118c47046099d96219457b858d0b23236c4bc894d11fe09742dd84dd0f4a2c5a233c467104e205c231880e875f15dc1d78fb28b1b02243fa43af9c223324101439581120b840e187f511b625e44a683570c110a4e1278fb084131474104410795a20b4c14981891306041c1ca858d0b2202247b08971075e191c24b810115850ebe0448ac1082a0ecc37141078526065c0cf8107092e040456985770d5a0ebc0ae81590d212096503852f106915162a288748dcf08a42f089c91c761b3c373882508ea21b44818e2b137d272623a89c88a8b273448389df13f21ea42a289b095a30b4c1498ad1092e04044c18fe515a702247b08ac395862e5a568c2d315a2260c7f280891ec2041c1048ad3093204342958cec95a70ee4320420981120822083c197033e19d468e833b020d2b46599858c959f15e44c14ac38f0e02f449e4ac182022b0228ac3570a292b065618ac10dae3b2c358842912992b1e4af85e312dd0ab645c82ac93e327c41888d5e947b2c0c51e8000958724ac1928eca9583140470784dd140d24967468e9280eb059c432878711b624ac4a683d900ea2492508c001142203a4578420990ca1e1c46d892b129a23fc4ad820912fd283e5028377141d27ce4328787125627cc49e4ab7826a3a7253fc15314fd2ad61d88566949f133c08e4a25944a2d9c52780e917752aae6ae8b9a954f15345bb4615892e0e6a2f7c5bf0bc23b2c57b89430bde18544b0467987360dd40c943af8cf20ebc0114aa395e625a2550c5751b1d2a7e296870693c719e440543d993c61e1a19bc3fd066e0f6254dc43713412a5626a80e914251c1e3838eae95232aa462580fb173d2a2e3228a8a9227244c5488aa106ee33c2548c38106d22a8a4d0c6931341048e09184b295172e7462480fb154d2a0e1a38a9a950305540ae8eac94cf1bec1918a6690671b4c259451b90662efa28ac4dd0a3637ec27e45138a2a144c65a42fb929e234417d88f094e738e41c38e9b1571299e7af893e94c7002c25c49e382c6259a4e1cb150a5a1bea4d6cd9113c523367ac88cd0aa9209623a84871359201624f8ac0900731641b88c548e0f1c1c07d8b4c86fb056c5314375955e0dd41be89c28f37334c6118ccd19f22ec43cd8b3e87eb2814507836b160600041fa812f16ad0fd65b6836b16dd0fce1f983f107ea20121f9c82507e6200a3a0ca9d0e8127ee0ad80b6931f263c3ec44a389d21432239c9fb14f90436251848308e503d607a8cad01ee2f5207ac10d01ea2f5a511ca230a2a145c6724a23994e144c65947fb8ff62a042898a8a93f7329c1b88caa9397316c56480ef17dd19463288a9514e6073c6404651993e194463349c7808e27a24d0c047069d1ece54e87b28ff714545334693803e006c067428381720a0c4e346458ff61a4c32289a08c57395471d437986f218aa4e1c375156d11ce2428473139926e61a083fe8367288c54f8ceb06e2338a081c1b30205263e06d8816917305742ea4869900e0e8440f4103939627ec26281028367270c0d9810290bf37f420485bd04ba263a42acdc719a91c3e6ee8f711cc51b8667d834116662e6c020867511720202160c41505820c4425b466d9c063aa47bf46479be22a0c6f745ef92460c9449945b58b4210b2240ccfb068222e40ce867488e30d046f742c1882a26e2044c089090e258c04482c1090e2352160c089090216fc7658089090e122423a82c108c216fc4a189110826) (q (ReplayFast.packedGroup 6 0x3ee40b3858502aa039469f824f0aa63a5c22685f503f61dbc58a82fb0df6283c55b41fb987e384c0fd445b85d60c1c2d78fb902ce116c69f8553049e3a5c22685f50e0e289470989c303f730ec0fd8c2a88b70bac27f830702ce1c1c507876f0ca2116a28dc28d0c2a059c30c81df03a60fcc21f81c308320394323851b0caf164c66a464785d6059c1838913162a2a7c37d461583a60bc47b242d382ce134c54541d385e60fcc0ef86150f320b4c0e98ee502ce1f5438342d385a62a6c2e141df87e605c60c9817083a7077c2a581d30a8e27fa0efc1d303be20c230ac3f31dca064c202806506f1146e22685f50bde146a1f9c3f30c2a182432384948ca3016453587068c8f0bc41a0860d88023d921f9c2f30c2a182417883f31bae0a044d3849487e718543048da904a212543cc8a83068210c44d3860d02ce3ee422685f50fc20fcc7444619892a182230ac28b0a1d184e3b789128c1b041c1ff46098b860b4a2f7c7d701b61f9a2e6cb7114b603a45e145b18ee6058c488404b818e012a1f4cca707d232ba2cfce4f14fa328c11d860c8b333d0c03a459186760dfc28345818eca300c3b28b0d16b5116e22d874e8a9b0d4c011819d08ed15162d48ed71a39128625e84a08a5739647478e7b00923f0a290c75501a2166228eca731ef514567b889a68427084c663450d93460dfa285c1bf0a7e3f4a199c333068a3dc227ac757034a128a278c25b06c1136641d852f1415128e3ab8c768913019453b42c38fd20b0c44744878bba253a156c487055a1f02243c18d03221f4223ec7cb0f76063442044798fd60b0c44844758002153410a8b8888e3178c0da446f822a361a22dc5dd0e9111064638704885b064421644358b5a0b22216c52d0a290c761908657063905fe0c8817e875f1dd428e404b8686012a1cac4f710790e2649788f686eb242c458436780423bf219fccf50a3232e20bfc17f1c750c56192842c858f01d478042bf8a5e1862135c2b7057d067e135819e830f13bc0c342bb8e0a2652159c2410b990abe24389c8855b063c4234293831e142a100c6f10b9501f620a8f7e80a33a3c03e850f05263c240288cc90a120cfc0df85ab033e3772070c335068e3dc4543839480a3014417a8051040203841bf850c81c30a4c10080e108c20dd424140e18b7e0ab416a8347066a0a4c29c8f710ffe104c15980e1055d080602882ef055a14e42df847d0b7e178478088450576258447a818b0b62184a0ffca0d0b810146028807d855a0b1a028c05106ce0c5449c848280a301441b38f09062a0a4c15685390b7e24e41c48499082a37c403e8df911960b04066405185263c2418a85bf00a213941a383351ee216bc4058d1d13e208040ff851d13050d9e1b383150b7e24e4244891a86cf0a4c18a8f0906ce0ab429c84cb07130e241cbc5e112450e262df85e11e3a3c04795896112a202ec2d884e107421c442e088f50e160c04374866086cf01444db82b28583049c1604315855a16fc63b82ad0a720d9c2df8f011e560c54765437f8b522a6421f43758826116c159407d86fe37c46fc831100f9061e134818683b72e045c981db145d0ac60ae82b0862b03042cf86ab0b810ace1a383350e1d0ab62df81a48527375c04441a59e0a01d61798074833327444f08a0316a226ca099c2bb0fe904366ee86da80eb04343c78074821b043403a8133051e097c0d24133930604340cc84c902660a1e33e81be834b0c14156419980ea260c27a810d026606fc6a98433086a128c6b98678826701d412f810d051a0b22086c2eb05e206644c18b0f0266260c086806502d3093c32a410d80ea04340b48de3034a0a1c0808167145905a612f82b2821b0c54099828702ce11040b48799021a14ac62d8bb101f62b220d2c15d13b504ce0998983161e0662099c2f1062a04cc2f7808713e504ce18a8075050e06642d4829304be105420c89831f5e04cc0c486a11ab20b2415a81a506ea2bdc2a2846f12990dd629c86e6834b04a40b38a9d034a1e1a099c1990b520a4c4c18faf082a1064094831502ce0a1c2208e5106ea13641a8838915ee15140c6846f02661e821c4c7a50266032a1bac28700ea11047288de3056a0c540cc85a90526260c7d78415083204a40b38a9d06ea14e43c34375992a069423c87f486a31ab44374315833216a403a825f0a120ace6ac828b05910a1e0cc85a905660a1c03a825f1ab217ca143c1990b520a1c159cacf0a410a1e17882870932125c4d58982850f066424b8415082e01d472482f10b52101c1498ab51306093c2cb8569056614e4143830515ee137c2ea892b097612844ad42b380ea0bc44c1831502ce0aca18acdc31ec90ace38383051171069642285e10f2628341c487ea833301d43048198833f0c1406f82b283330dd41a8843b033e01d412f85af0b0205ec0d281991ace260c23a83af062a11c41fe839688eb13c42bb8591004506960d282370076012423a458186a20dd40cf829305e210ec7e98101049e185432a852b0b01185629882510b0332546668cd31982083c0e2858086a301d41a88609930613d61828d5486a301d412f85af033e0dd421d860906a2191c27a801b08e2017430a46478c1201d412f85af033e0dd421d8351003211c402e839a88e3018c2384351862a0d4400c84f48c1301d44c18305047d) (ReplayFast.packedGroup 6 0x14c28d8b29006e0044072815b086a328c695863f193a326c6b3884318c60d9408e84f90baa03da008c12d08860034345863702c9003e0048d7314f90026008805502c2042465684d5195e03ec5c2857f014e024c65383e90106302c0ad8009001e109c21b8ead194a393c015830b004a0334463803f165204bc186832719520eec1d8402582b6328c049805505220bc46ae824f1652327411a8098801f302c03480a7019e03442648025008a011c17582f10406093c556859e80130bcc0ad812b014e024c256800905560392004c0551c9e32946518c0b07d2329c053804d088611540718b29007e003c30281830011020e02a816102aa15fa008c05502c2042465684d501f62e142bf80a700222ca404182950552099c134825f095a32940b68ca707d2034c0aa8c0a81a7009c6578093025e0c3465481131946009c657804d01a6071c64d823b0231071e0338203002608346598077048217b20b6c0a7095a3932041c011165201540b08109195a135465780fb170a15fc053809302b605547e38c0b0886329c1f4812f0106106c069805908e6393c6938ca9093e1fa2069cc0b194632bc0718ca5008e10dc069828904c23ddc6318309062205b41ac8ca919361a1c24f86f30d2a154c1d440e39816328c0138067195e01341868d7519521a1c34485ff06b635e403b8c9b046a09041068c9d19663ef41294083994e01543848083194a393c18583590d1e17ec0e381e6810716ac21b89c6802316ac02a8161021232b426a80fb170a15fc049804d007e038c7e3814901061c244f48de1086e122c48f8e4f05c1003e6538069193608ec31f835b0c22004400786890c9a07e41ac820d08e6360c72740e382aa302c034815b194600fc65780a7052a099c134825f1ee2038c06680d3061204ac41984370442326c11d8119194e0fa472785e482330b6403484c305b201a408c82fd1ade131a110cca3040608341108225193a2ab431487e9097a1f9a28dc3c31e9e1b9227fc5f907c70f8c0f344d582ba15fa04cc06714fa01343668653193a2ab404c8c62899b1eb40de4123899e048a195c57d065512ce3a380bb0f8d12be28083e58d6216d2186c30d07820f942fe8078895b10dc7b144a1881a128223aca9508ea2a9a24bc0191b55065e0cb849706ee0dbc52d449798a20e1c52b43c7893a134a1c4c549071214f47a98848878b12647d38496871320b429e8878868b0b2c01742d18b8a01d20f5c0bb123905e62718a010c2e141c1a285251f861c5a059c0b302f2166a0cac19d032a008a0cbc80314c105e60bc8f330a1105e677a84d482eb09bc174410185ee294417440b39142366c6eb8603095a13341c480b31b36375c024831109ca3e3c2b88fa7071a170c0cb85af0db6108c257817502ee065467f8fb30b26053c703810102961e6c54e85390a421d6a059c8a11b3613341c68603095a0f1c45084e51bae366c30183110092065c0598d9b1bae01242728178832f0f140f54179832e09bc0bc4197816216ba0bcc1790b1102ce26688a11b360e342e18dd7095a180c2728fa7071e01240cb86d3016612ca10ec21d0b2d065e6cd8dd709fe065c16880a489ff0c442728f5d1a4a381a1c4c0491c3a3c9c0ca8388899b22846cd84e51bae180c6fb8415095a3ab4059c5af02f602cc7c544ad9b36180c2568dd70092139436f84ff02a61334200838d1f4e386c2e1804902f63e2c7ae88ad02021eca27fc8a10c96366c267860289ab13941d9445b85e2093a123cfd3000e0a7c4534099813208541234395872a186c449818b10b910663c0816312c10fce3c2816312c9063617580750b8a0bc433e83f31ac23a3c7ef820704fe1f5417980650cee13fc2d7841908b6081c3ea816704a22b1c3f98863014213540c68aa701ce309c0e88c2489ff36dc68f445b84a20b4c22d85e310b5116e0508541158d0fce178825105e6059c3ea8707144a098c0f481dd149228cc0738a2084c7163c3f941d393ce239c0d7881e81ef074c2b289d281e703cc07b8a6083f707ec1b4838114ad08ce4b085dd12f5077e0bb82ef0405025604a82331509074e2b289ac836336840724117945a20fc08b86bb01fe28c208bc83f102a287a017c2f3005d040e1918ab0805f0a2c304802f0c320194081850f1cf610c408b41038c321824146802f114e077c21882f105d616bc27581b109de059c13183f304a2040c3ea8419089a17d40e987b71fd22a5447644198a3e3352081c2f105d613ac0d88103080a2a0417582510362059c0e98251022e1132081c4eb05e21014269825102ce1474081841901ca005c51a8081036d1066383854b03a50fce17885af09de13ac131867d07e50fd64dd87f687e706f417882eb0362059c127859b089a3fa42fa83f302aa1edc1838a1301420ddc507876f188d0fce22682d38f6e17bc26a42638fc206f4127844c83bf0bc40b382eb1bde10fc0ef84190252347c1bc801901020fd4131867d0809098e183861283f731341bb8a54805f0a2c01741df83260fac18382d2805f0bcc01741d38e0e28943db81d3124a30f41078c2e83a70e1c1b78a8f041e29ba017c0650c32077c0e983f302ce18242308615051a146c18d8fe908620bc47dc84010776098c1e581fb0faa195c22685f5142217bc5db8bbb178200bc5dc41fb8b5e161422d82eb060e))))) (q (q (q (ReplayFast.packedGroup 6 0x6fc1a38f97033e008a0b2c431068e05867cb8f7e80fb1f847cb8e5909c619f430b8feb15420c6c1a38809106e01f40d58820828b2f8c05e869c81cf039c1d941438a5a0c7209ec397125502b605780ac826313bc0dd40c591c60312097c0bb1251026e04d8dd6811f3d6c4744073833e13ea038c3a1022a3624331865d0cca1bb435c866f0c6634842528dd3026e1684207841103ea07dc03980710aaa0fb430540338322137c12d81f31b0a35246ea86630cba00cc32786ed0cde3aec10b85570ab21c640478131078209041f38638824f38dc57d82da824709143fb411d8e0e0a94548411997ba2a5c0748b92822f28042a6410583e23612080c245031607c44e240ff817e08e207bc5c5005e0b3207ac55f0ebd03b662a8c4f06d62982066c49101da256c2488f0501ea124403a8f01019a062449c8f2915ed0336248807505aa12441ec816709ea30a444e80751e0210543c380bb16d2048c06640f5882a293a076c491130603b407a84911e0a0ff448c84910cfa25e4320839f093a122c78e84e1129a103425e85b90d82095c79a40ed892203b407a80f71e3a124424580ff1e0a12742bb894d11b612f41d785d305ea34b417c84f10f0d03fe1638f0481ef124407b82c709223c1207bc4911e0a0ae424e848b092203dc4eb84bd1a760f6c35b87af0cbe1afc2c882f5070606640c8887e81ef1274245849101c60db44bc80f7081a253207bc57704b203dc4e888bd102d03de69d82090d6e136c35f88530ac103d6248896681db122c248846101da26c44e683a1081a03dc07a88e9034a22ec78280ff0ad215e458d855513ee12ec37685b91e261bf412d890681ff174c2e882f9060212ec4838d1904b60d8436387a90ce60bd416d887481eb11444fe807501ea22ea07bc49109b6137c7d389ee81eb096415c85bd081a0e8437586c10dfe15a425d866b0536175a076c48b092225342ee849101da226403a898681db03b42a9849d09220fdc3c38d1b05ea164417786c310ca25c447f86ed132d03b625e840d0bba154c24880bb07b613d44c388db110e017447f40e7807a0ee2071c4e51f4d034e18082670b75033e15f8dfb1d3902b615080e4815307f452b40a78f5e1e8c1d0879081473e34284409b843a3eca01ec2ed05d600f40d181050136049451d409b807a0bb417582ef014e026c02481a11b2e05ec25580a2814f00f417682eb05de068c0828d570d0634e4051c15f0201026e6be83d6807b00f4082803d013600f41758a3b0a12057c69e409d8f620b5204dc12708ed02062ce882f10f6062c461403d85da093c2cd803d0136020417582d707561a0c0af886b05d209b42d582ed05de093c0a9815d079a0b34251809d0eb230246428c7118f63e4c590409d90720e5401c8bcc810300f4092808102be12d204dc1250ae50206092869914b900f6176803d075a3eec18b8183040900f617682e305ce12d45aa84b7082a108404083d507ae0ff40a98447069e006401e809a81030bb417782e7096a2d5425b8423082a0bac2f58a6901020e2c00c83fd02a6026e102815d0006124c08b409993b20d041bf4093807e02a409e80cc81231d7411c81e3163d0236024834d092229ea041c7a106ae1e3203dc021003606a203cc5c30f1e125203bc67d1d91017617f8f1280a719f40e1404f901a0e22026c0750599011e7e9844c807713a40df402792f2263458c8cd680273e4426940118aba081a007c49d1a4d00364a3852f128900260088a7d001a002461a814f01e900360048c3502ce0034655803b080a004453e8cb1001e0ddc653400f807604ac0138cb3196216140098b29002229f4046804d00ce002461a8a2302a2328c159800e804f004c594801114fa009c046800d1956370464e840107c60eec6ca403b80262ca40088a7d004e00346558009186a0d8c1c6803b0b0a011c2c98151193a079465182350492083410882151936077c6314047994a329c65883630256004c594801114fa009c0468cb30cf61a1c34785ff0bf601dc1f1820d049e327201dc3630256004c594801114fa00ec1f18255193900ee0098b29002229f4013808d001a32ac2fb85ff00f20eec2014011801a32ac6e18010804b1fe424d4011802232b40048c3501da014a009cd6114fa002461a814f17aa03a46d68b84801b002461a8167001a002461a8143170a004c53e80e900a5004e6b0800d9652002461a814d1816054c6578ca701060fbc239803b17aa112c03d8ca9001a329453e80f501d22e1421b804702a2328c012804f0122019c658805d028a328c60580d1019e132434982eb015a002c00985530c92326a041c00d1b7a329203dc3bf074901766598a230b0e0aca01dc009029e30d2018c091110201e2006c00d06c60dec0328a7c801b2ca40068009186a00941e18091049e08346e286070d4e36641fc400d801a29f464e8b2909fe0f0c30086970d4a1bdc03d83e1041a08446318cb3193605dc34082051952154c04e400d9652017401d8c63196213e465383c30062002461a830b065219fc0a98685195e00342258053829e2f5201bc61f022100961ef800f82a632ba004c00914fa003c5ea80e70021003e0aa800e802335cc5c2400f801229f40078b8501fe32b46d0805f194a302c5c280a3025a01a40ae8caf00ca0d8c1c98cab1962329c1f4809b09ae) (ReplayFast.packedGroup 6 0x79417a807f1fd208ac2cd407f8b8e080c1b181e502860bd433e80d5045a01fc4288a7f00ea13dc73a821b0a9e1d8c07681650f2e063c244836b192103562e3814305ea214453f820300ea04d40e3877b01aa28f4191893081ab01d417a81c701aa2e6a0e3c1c707ad04d60f28143036e195c037867d0b8e080c4ab8135043714b44aa41358636171c0f282031c4e25444aa894108d604d20a1c21b0b8e0794101807506da08842e282c3059a3f940a1877f031e087436c86671b0a23ca0a1c8af112222dc0a1889e8443204440c88010286206a10dc5c70f1e086a105cec50a7e082a10ecf2f043a0c844d7421d9c1e3cbc4f2421b92ba086603a8f16842f2aec7308ba883cb07944ac420383ca25644ae8e67040508560c782c48407243c4ad8075111e354449885c5056a19dc4a08f491d06234c3bf88f284030d4c0df8072813715dc04d41e58bc625420ecc0bf04ed075e108821518e9074e0eb8bd2837b2a2455d8519159906164bc81d3011e12f409741379f5609f2097c8e5116a05fc40b406d99de145c670406b80ea128a034c0750599019e2978f1480b703440b383d903c900f64c48999135212844cf40118e661784008803d01761c8403a8202807b1ccc01e872b0e3a004402d871f0e7601a4033806b026e18bc31886210c9e01b410d81d91aa206f4393406d80b61c7c033806b043100f6008873b00d2019c05e81370c5e188c5f1872d007a19dc393403d802201a403380bd026e18b4337806b0c5e188c03686b91b9e1cbc399847b0856169416f8725085e0c7c2f18729007a1cda02dc05b05da1c92008c0110e35016e02d801100d21ccc38d873d00ea1c8475e86710c6604ba02dc5c704050046177820305ea01a40358075030a214410e85d50ba200443648c17060a08040a88bf5042e002c02d8e170772305420a84d7126622443918f490e7d085e364806900d615dc7df821718290876428818505ea0874364815f0442016c7b2806900d60944608871f0e6e091438e4221847e088210ec2070aba333a0c2c21d02820bd4034806d00d6304c103818500da01a40358c1305ea348c606857b0e6a01a40368c1f0a2e3082110c7370bc61cca10ec713049a055c389421789ae1cca104ca6707d5080e786873283f7145c66f4103820622420fcc839014e1e343c887a907e2339a0fbc5dd1f9507ce49285cc83e331dc1678979077a201c451817f11bd07be17a816683cf0ab443b41e58eaa2da2084c6dd0a820fca079c9cb01e604220e3c4410771042651f8109178d06f60b187768357063c19282790cc6199436a84ae8327178c4f5418d9d6a11120bfc1af056e00220b4c5dd1121042e2ee8932819702fc1c2405d80ba140c230848304520cec409810a80bb0abc02e82f500ba16fc27a853905de0d4414285d9114a01d41ba405d8b7e022429c80cb0bb2229403a88b102d20d440bf805d050905a603a88b109ea0bb4142825b1c96063c34841039b1223d203ac2f302d2040c3f981ab00ea071c16881e10b3206341f981e7032506360e1818d099206f20c9ca7f0389040e2f180751e8601d408181c303e2071c0b4896512be1fac46a896103ca0af40d7800903c224cc0f781930cee250c3ea8fa083df01641918cba820707c40e3816900ea25944af87eb0a8207bc16881e10a4624cc4b184df03e606241408e3b0d9e1b5c35881f71286123c0c98e0d1b72016408141f791aa16f42048be30bce1df412e81f585de23d20f7c0750b8a07bc0f9c28d031907c60e3846100ea16643f588d5057a07c42e284e303c224cc0f981ad1ab606f472b818d08ba1324141867705de1aa44a188f50cd2036c2de829c83e739ec0f8c59903e205a40e189650fd623544b08535035e0bc46508eab10b507c60b481f30b3207c20f9cfd904a107c60e38169038609440cd89610fd625942878dd700be258c2b5832a83df01d41658d5a83cf05a412a41e58a6a15044f541d184aa11320e3c5c300e9022e0a58159011505a633e80750b8606ac16882cb03860bac0e3867702d2116c2cd8a3903c9071e03a85c305a20b2c17587d504fe0bc47f28207051a070c0f082f302ce071c0d5802f0326132c73781d103ce195c032837907a60d220f3c59b1472370c3f684750e0e14b43df41d180ea0b44165802f1fca09fc2658e6f038e064c2e181c303c20bc417981ab1ac2021c1e98d830cae07420b4c2f105e605a404341d1889a05920e2c1d1038a30cc0ee8c38838b072c0e28c4083a3309c61281d11861079603a8fe505e2081c16882cb0faa06ac16941e185963544246802e838f0bc412781c683bf07bc3a941c780ea0b4416581ab0a1e170c2cd838d005e14242d481bb8faa134422f41ab85160b420d4cbbf14aa03a45b641a1809215420ccca8705ed041e01e8441020e0d04555416d8182063c13e81e107ca199207bc5e31265034e25980bd017e1d0a03ec7f30bba01f407b84f502da06643fb855f0fca19f47d687db0c86034a0ccc16d09ea1f941778e830fb505b67a187c481ef05b407b4177881210a427086b10e0505b62e2814585e60b3207bc7f300fa17d43a284610b8a0ad43f284430bde051203ec443092203dc248899d0fc2171403e850f0a0e16a4274816505ea1bd421f416582ce17d4076c1fb01d901f62ee87f70bba124403e816509d2)) (q (ReplayFast.packedGroup 6 0x1c603885090a0e01bc0cd808f1e2e028c0b087b0811f2dec3d840718a12089c2cd8f6f0a0d0096012893305da23d403885090a0e06240cd831b1122128c6c286650b861ac42308df280e30bc403885c5056a170c230802505da23d4448806f05ea023c0134071804a13945fe82f1007a3c5c3d88eed022d00961768e3112860bc427a88f51122029427282f5007a026c04e80250172258c4a889230efa1cc4038402589ca0bc401e809b013a0bd42d585a91aa213d44488e311f2e0d4c01285d510a2056c05b89a3032a143a052c2f11e2e170c7cb85090a0e028c28a4025814a267427181bf004a02ac6e48f270a1d02ae0b380e306ae281430740a58d8a04a405a8ba3134902766ed8ead02ae02ca04dcf97068212042878117045a2d745cd408f9266102405f8e231b11009e4a188f10fce1de404780270312143c2e1831b08c205f403b8d5110522432013c921129209cc01e88f104b6250c6c286630cba177437686690cde253c73285d50ba222844a382f90ad20b7414c8c61022623444a080270402376c6f3408f9286026c243406d807a0c142ea40099e0a00f473280a50011009e5318ef50971002617682cf011e022463b803d06a63a3c2848979038216a42738009004e17540ab8a6300d9009e1838026811f31dc01e82ed06a6023c04e8307037616a420f841d032a142204ec2cf038202242ea8026811f129c01ec2ed00de0bd477980ab1d1e142428785a901e200f47f48855045d00f6055850900de3a3c28785a901e2128c01d809d0b2a166c2b4822b099e17cc0db8dbd0112142426d8e8f011e3c5c49c82cf020e06cc01e408f8a1e0c6c747808e81e3050c00940ab844e165c05584e30b0603c42678ef681e3089c2cd80ab09c601cc282822d01c30f5c20040ab813a141c2d7822700de165c0ce809d06a61514369830f09a615e40df8073033e022410c817680e70d4c0df80730432029604480e0813b03c426880f10cfa33542e783530b5606fc17680a30a1205746b380fd014a3dc41588f97013902962d582cd04e2086405583c5014903f61a9867d037e01cc10c84fb009a02ac0a980fc81e316ac051850702de054c6de815d01e20b3416a85711ee23e5c3d840f18b5617141e280f082df3c142d580a30a0e19dc2e282cd1ee20ccc14f84ed080205ba0bbcc77059e124c2328979001207ec67640eb80fa1f9a071c7e10c8a16c461b408f8432023a05dc58501c62242047c08918ee0b3c4bc808f001203ac05d817f11b503864bc8c771d4a0b3c070800882d722446c288f481c3236c0d787f48177220c0d787d2804b251c47c8961017605ac46c85dd07b625ec3c082f5004902ee4a388f902d605dc12d89610cbe1a6c6c28d89031202e405d893919f61e0448a89271bae0fc428787ef12ea0c6c07082f5138a3c9442c417792c223e4385803312f235442ee87ef122a25ec414805b05ea1e020b5ce8300ed04be21e80d11c5904366e18a7881ef13d450a81ec80f3144c19f407780ee03dc49d40779d9201dc10c8eca80ef1f9408689351d9201dc02d820100f23b2a086cec900ea222c0c784f500ee24dc086852f0fc9043608688cf00ee24dc26e8ec909fa01d436c8df5111504367658f43111613d403b89370fca019c36c86671b0a23bc177855f04f900c602d8fe5011201d416685c5006219f44bc84a3001216340d788da820f0b3c097408f80ea11842e182cf08ce023c00440eb92f2205c3ec880f106a05dc3e9408f92f2023c0d7846311c9038e03e87c8810b24cc44888f5017e05aa02dc075006226442f94051908a2192018c7ad050d00b663b82d500b500960168413006200947188051157a1162028c02d1bca01d4016878f059e3f940448107082619f47dc8031004a1e9c02887d50802093c0758aad1f0101465f08dc30f3207c2012c02d082601d40bd8dcb01c63f146f4848d004900c601684130d96038c49c402d805a24e47d385ab0b5217a40c280750b22059c6e58d5901c6282416a82c901ca03f2016c02d020e3dd2016c02d067624e432b8f22805b00c401681070802061448d84991cc205ca018cf970062031c0618ddd0a121a34283403194fe041c04580851f0d00b603a8fe5020e3e5c1d9802d082a12dc6f7819905ee0b941a38b7f021900b60c28a7f03fa13d42c28fe5020e3e5c1d98401010e00b442881f8805b014429c8db909ea06cc6718ceb17322cf40168ce907ba1ce41df803083fb01d40c282d4832f07cc3838197070e0dbc0fe8a28830b354430681079fca01d404c810705ed01b60c2806c83330b040cc40e3808a017603a89c0806717642f089690f1e00cc45585e10a7213d42ec896900ea224412d85df128616cc2e0850300ba120c071867d12be1fac1498960806716fc4c18f09060214e427a87751aaa1e3c02e81fe802300440194071802201c2091c9850246219a01dc5091d1e00ea0d2cf43034906ae192818f09ea06ac2d185a50a023be418a412f825e25e210dc6271309080e4b98a1b127d071e03a816585d60c1a0a1c24b1e1d03564ae85dd12a101fe03a888f0b8a0ad42e381e51fca080c0b2852d028601fc03a847d01aa1b643338d8511e60bbc13e80bb0ef505964aa81438b8a07946aa85791df63f6a09ac5b90859035671d89e510e22c5c40e407f83ca3f9417a877b01aa) (q (ReplayFast.packedGroup 6 0xb4004804f05f2175425d8fe51e3a19f40cf804500fe0bd43c7817d09c2096c03581151e5901ae071800c809f016c57b867d033e0004022807f005a002402785d50f1e056403582f50caa023c2968cf518360d5c041811502fd01ae00085970ad200b47f28f1d00b6011403f867d00d606543778673036501ae0228fe50335016e01680091fca01b2000cfe5005a002403a805b0002093a029c90917e227b2014c029031e00cc47a893304b609ea019c077019638ca014c7db04b6049c3dc8e290f7900067f28045005a002427a867d00ea1e3c00083050baa12ec06b8032800300b400485c314fe083403a80531fca011427a867d0a16195c18287d510a217cc12b802901d6358402f814b00d6281451e858111822c1411e8077017a00041aa8b4080d701d400680770ec21d7a014c02d00120c1402280530cfa142c2f9825710a21f5432b85c3092a0d8c7f2820b14fe01d42e3812f044e0bd414a806b0bea034c0dd8b6516c607cc5b0809700521c52035c4f50f161e5c22b8419042a1b72030c379011d014e7f2824f00de00b4004865705ea29fc02284f50cfa01d418287d50baa12ec01985c31aa2023c0328379086e065a019c07f033e2bdc78e807d027a014c019817d1e02096c08a870101c605aa029c17d0cb23c02027c02d060a0022026c52f0fd501160168143001100b6176802c8033008400c8a8d0c7500b60168f64806305cc047402d8efe014c1768303005a175432b8fb105fe0862016c0310cfa28dc32b8597060600b47d882ef0d46175417f80c502b2054c25d807f033e3c74270856900ea2bdc027804d1a7235f403d82e901ce05d42d68257008a012405983d70332047c3608a17014d01362268132805b195c1818fb105de17ac01685c30baa0e4c2678fb500c234a43da402d946e00b432a8597011e15a4018867d033e2bdc03a8f0100a204d4006402d80623ec42008393071e0bbc18180750d460ed402685d502b20ba42d684390059013678e80751a72081413685f300d6013c02681cd030a321a0ddca4b146229345208f8314a5002603a8f17001105c603a812a82df1b7454f8418807f00fc0a4854e819f14bc067412f9fca006c33e8075122e12b41cc412b82f604ba093c1911b0a198c32e86ed0cde096c093400980ea04ac7f28008825701d457b812b15ee19f40cf816f0cc61b5409e8dfe82df01d47808af702de13d4135817082df05bc0358d8482e336140b841b798ea2c8c1088c7e83673c1403a8f0102fa096c23782db1e5a035c028413d8a5e04ca095cf01031e04ca06bc12b01ad047e31583a10279044e08f807e806700cc089407d806601f2016c0330059033601980cc810700cc04140a78066029a0cfc03312f1067601984d8833700cc1fb41998066215a0cac03311990616019886881af00cc06b417f806624120bec03311fd05e6019882682ef00cc41d4171806623220b7c0330fbd05ae019881682c314b40474157882a01fa0a1c3050d7904be44481a6825337bc03f4119896201fa08bcead00fd044e3a6876a820f02ac4d340fd981e30640e78a4681e327ac00d89f481d7245c6e640e3881a35042dc8d4281ab02f45f184690d3d02ee00e882a816f063c694808f0a8e016453b400d89ea02ec071894501aa252c3f380b711a23d0c44680eb001a3b844a780f112921c043bf88f081e303544a58ee11fca253a075c0d5129619f477140b7816e1f9c06a894b1dc609cc14a867d00a6251c166817e81c702ec00d894b01ab178c4a140bb90e6253205bc88d00ea3b8a01ac29f06b900ae0158035149102d60a7814a806700cc78440b391121542055c335068e3dc2052c533011d028e242808e805f0694017409d8646023a03fc1e51cda006c4a9807f01a9026e49980bf1121023e48d817100361ff2044c0771e3a02242e285c302ce115c03a876701a23b7423082b5112a13dc047827d16c219941b38eb50d6219f421587f11ab2101c2978f9d025d023e0c787f0811301d444a87830182115c068816716e900ce2df808f1e3a023c04d808900661c2c36885390b7e01d471d8f010bc2262a04dc793011e16fc4c1808900db01d402dc06d00b5023e2df83a680fb13742708a02801300240184073844603a4462811880e31da40b540258ff606f200dc01b004a093a01ec28f0b89009e55c8be901de314a00dc5c3004a00c42cd859700360e3472c803c80370094038859b0062165c039801b00fa00f41e5802680fb00940bc401b804a14ac012801b132200c42cb85831bae366c1af85151a6d01ce78b80718b3601c4039838d092a0d0420040738a1e0a2c2e2407185d63d0c266859b1b860094018848f0b8a0c1c179828b02ce11343f083f50bea294c6258377188d00f66cd8582804f3de42c1401b8036355c7cb8a010695009617a81670b8600f4176806f004e0094113850f071a1ec2012c585004a01c42e182ed00de03ac0138dc306a6138c0df8a79004a07dc01e80710b8601bc24a82ed004e0e3428782f109ca138c039403d80e20bb40138d5109ca0bc401e809b0801009e17a806f00e213942e2809d068a00f44ce808f0a1e0ad41a984e3037e170c0128585092a0d040b3829700fa009c05d409d811e143c03884e506a6138c0df85c3004a161433b839105ea059c178803d052e03aa047c2270b35) (ReplayFast.packedGroup 6 0x5c415a80a3021609cc20485db0036170c230842b0d66199c2ee810305da068c3b48b7c819300b40648677001904060f481dd1456359c5be40ed8cee00b2071c02d1aa203265d78ba7023604040768bad00be2e82055c02d01a6225c078801b1125028e2ee85c7112206943f580ab019205940518c8d196e072c67b40a3834a0bac1838dbf0145032614581708157171c0d282eb1545028e5528c8d03c633da031c0e3014624ca029c05301de055c0558063087102ae016849102ce3f2c0c2805b005a1244031c1851f96059c3fb80a500460164530402f805e05c2029c02d05ea014c093849105e6018c094805f0fee01640c94063805a049c248815705e604a43fb801b1bda2ccc1a3812304a2018c16681770156375c2d7812d02261432031c4f50285014e17a80c9018e0bbc077802d0fee018c02c889b10ce24040c581930036048c4c280d300a5064e44d87f710ce062c0d1897301e229da0c6c059155106163cc8e61025105fe76f80011d8d05f607c800c81df354401640a9815205f404780ee82fb2ae4559849f1485024605e8163012105e6024805c82ef372c0bd8fc4816b286405a80eb01da29ba077c0ef148905ce17682ef03bd00de05f81d9006d00f601e802c82e31714016416f8df614bc1fa416b805a354400d83fe8287018c02c8a92812b03e40ab80950026025408c413d81ae112208cc157023101160698044826b02541ea406f8b5201bc3ce8de6825b0ecc053409189be0c940484125866e0afa08dca2b175e04145d340f99c6200b2077cabf093e2b1205dc125158d02d66168a6d01de2f3a057c0b101ca02bc2d740a99596201452340a5814a314462c810514b502960528115011e2982052ca57021a3152026c1f30e0e043404780a8804700b4011801b0259008e016804d014a008c06f80b50b8a35442e18437026200d420080f902363e5205ac023014a037c02681351d52196c29b80bb07a23aa408d80b504c904d606f8885009900ae50981050055037e5bd802c804700b47b78022813f170c016402380461012013c6dd1e7a0fca011c02d009a2a845bd824b0046029c0ac8118804700b402685c31a522a841258e3102ce10dc5bd8001014a14441e380df02aa10040978331052a150c011809f1dd203c42fa80270266296452b86f9146104ce0828a1c804f009c0828a5e825f00b42e285c303c20b3206fc02d009a170c2e281e1086e2dec0528401059a00d42a1866d01be0aea052c33d06861002026c04d033e0294097800102ee067407e833b15ed04be026812d0a610296026819f0bba029419d8af70a5e05e2052c5dd009a067c07e8178809b04bc05285dd009a2582052c12f014a00044bd852f0fed04be052801b024b000477440a5814a04b47b781250fe603c44ff412d867626e2052c5851ede029479e83ff0682064a093c1570875049605280fd0fe5047e04a82d680ff025403f408f86de023a08ec36b011d04561b8808e821b0e1c047410586ee023a080c373011d016602c808e81fb14ec04740f18a8e023a076c369011d03ae1c0808e81c711fc04740d786ae023a069c54b011d032e24e8424818b12741db407f896a01fa053c4b700fd025e25c807e812b0eb403f4089824a01fa041c4a900fd01f61d5807e80f7133c03f406f884601fa036c4f5037101ae147818c80a713d4082401980360062028c0f1033d013e0008b82808f13d414c404589ea040201fc4e31e3d00b67828001130500ae0db802b1656083c598402b83ae084a004cdc30b85000633e8075005a13d4022807f1fca013c00d8009112a00fc17a8001011200aa000c67d005a13d47f2804f0036002401f82f50002166c02885c31b86059c22b8d51011e03b47f4843102e208ba01fc075112a25b43f8886112ea23ec0338e451ef900ae02989bc801300b402785c300360004022807f09ea19f403a802b0012068c6ac82f50b36059c36e810d007d002653f802b009e006c3f6806b008e00b4004804f0b8a170c00d80011fca011433e8075089a3f4c70f82a3054e0bd42ea84530a163544219808f0e0e01b429d8fd480db01641ca8a6480d7011c016804f0b86006c000804500fe13d433e80750dba00fc0e28fd3037e125c38687951aa210c402dc0ed011d011e02785c30002370c2cd403f8e961f3c41181eb0fb900ae53f80010b3600b400484f5009e00ac02d801b00ea068c2e285c3000219f451c82a31fa600fc22985d4807f00b402785c31b8613d4015805b003601d40d18001008a19f401f80cd011e013c01680090b8619f42e28547003601d40d1800114720a9c6e1804708661c1a02dc0750f6e1f1409387da807f170c230807f00ea142c014844d0f8900ae17a802d0012013c2e285c30002166c53f8dc30b2e15a400d8fe5008a01fc33e80750b8e2144015818906ce3ad46ac8d33077200fc2fa805b13ba30045fb8a4117e60e8c04a8bfe80b70a542368c07187218f408e403f89ea29e411184190f2e14bc38080fd025a1dc2015c0010b3601440168009009e170c53f8dc3041a006c7f280450cfa01d42c2822f00de3fa401f83050faa00ac51c850b019a023c0b780ec805717d40768707144a06a427c802b149208c41244051805a00247f28d6d0de617ca027cfe5005a13d478e805b15ee013c163817d024e0142027c0751e02)))) (q (q (ReplayFast.packedGroup 6 0xeca014c09f025e17743fb806902ce001403281a500c610c47e9807904aa00a422640798b3601be17a824e80d304bc3fb800500ca059c0d2840500360bd412781a3010211340d68e1f028e00ac425884f10fa016407e80f680a7059c09d8116809f1774029404d809a013c0f94015802a004a023c009008e17744b040478ad201ba012c0f10be90026016807900ee01a407e80470ada14440048897017e016410b851900ca2a245178f37037d002603c801b00ee01a42e385691dd2027402c801b01fa14442ca8009004a2ac475981be80f301a407c800d01ae03f402c8065157501a6023856d0ad201a42ee896480d303bc1e4809f08c2006c03b85dd12be224449184dd0a5e03fa023c047034a1db2012c0590049011e03482950ade15b428885c70ad202144be87f305d60c1c10d88fd008e19ac36880790f8607044b784f3162e218a042c2950b8e022c2e4808480d301a40b4408b8ad23a12042c51103860bb4183807880d309cc14a80c8803b0074034408389ea025a03dc4f5012101ce27a80d4806b00d40b8406b80d605c202fc4f50205004627a8010809713d40b64049815a05c2022c4f50c3900ee27a8274807313d41fd403789ea3b32019c4f504f9001e0d281c6800b29fc01d8171006e027c0248167000a0bbc6e18151019a101417a820700be069401981a3030e012c68e8e85029e00d40038f9e806f059c17a809f0092001401b83fd092a059c02f814d029e29fc6e18033034a0bbc10381a3049e054c22f841d028e385c01583d70f6e3b1c05b8ee8806f29fc772400582e2017c0d2809f009205440a6814f14fe370c01984610802100c06680ed154200d47cf8ed5000a07bc01b8039008900de27a8ec7006e3b247738fad001901be0c08526809307bc127805f003a0122031c39900c1017e0b8814502cd0176111807301d207a40e940578146013e027808f021a28a2027ca2f022a2ea2024c59b1dc901060478105158900ae01580a080772a84772403989ea3ba44918325010900de27a85dd1d8e3ba476d8ee70022219a019c033034a3faa019c17100360b3400e8ee4804313d4790401d813e1e3c089802100be007401980e300761132019c4f50226008402f801d006e00e43ea804905de0694230800104aa1134027840705ea010405580331d6101260d2816701a2012201cc0e30071012600081a5009206d43ca85410e0d01260418b75143e078c5b0403982e2044c010805f003a1134151807b0ba900de0b880210862007402f8113000200dc2e9824703a100de0b880010546074200ec021034a00742188029820e04aa00ec029004201240d28495071a00e42d48313006e0ce475a81a7019604c4116801c806f13d40108495007200a4176831b034a0c4c046806f024e00dc0c48032807301240d2817b034e14141978f7e806f069408d4029804206940bc8dcb0b5a10c44e78057034a008402f800104a2044c11180290135008603180cd022601740008251006e00841cc80d9007216ac2f940398226018c010800100ba09441cc8a7f019a00dc6b0808b034a00e206cc17114fe35840d2804f054616a42ea8159029600e679b8eff007102ae0d28394806f06940b380d1006e077c3a88b7516ce02ac0ee8b6080bb017403180211e4502ae6b3870c80bb018c06681a505ea03440b381130a1e0174071808316ce2d840ee8b74810700040d2879702123b4c36e405d834a0004094402980ee02fc758402180c6033408981a50052034417782f502e213d40d28f370172038c23080010dea28e402781bf080e395c020805d0cca178c758802104f90176358842b00ed01060d28891126601c47108318805305c427a80e300c629fc06684610002069402082a3009e17542d4805d05de05640a58fbf08060bd419c807b1a46159c05d8edd00523b7a02ec06301c6010402785a9001203340898001034a141c02e808300ee1e5c08480bf03b5020e0d280e314fe002400081290e1901760b881a50546175402785a90a0e0d9c75a80cb00f5010653f8009019a044c0d28a790446020c020855f0f2d01060898a3914fe022c02082f500b9020e2d685f280c70004202806500c101566cd81071bad013e0b882a3048e174a022c0cd126500de27a8077010603440278037031609f433285f10d623ae400680ed00b2018c0888ecd063202742d286dd003601141f9403789ea059c068808300ee013c10685f50fd61d1401b80ed001a39e409b86b303120e5431a852902721f8a01bc4f500ee1fac23d81d90c3e043c06c8b75026600da027c20d09ea1f140b388910f2e11ec5ba80ab01da003471785dd0d66226c31280010222094402a870c803b04d400e804e812f02fc74f407f89821314551809700fe3ea40ba408381ea02f403b40218b16079a00ec021003a032c04183d4825311c404d4127813623d4448840b126501c623c8070824712f426289688237000475841138002042e3f985e30fd500b62ee87ea803300640164009801200b200dc01b00590236046802c8007000c0164101891e00b2071c00104a9032678b802c80d301a40b840a381922ebc05180e300021fdc080824f171d038e0648baf04a2038a064cbaf0192042c071c0e3171d042e0648254821304242fa40e38202098a064c00101460bd40b38fcb16e1028e01680c901c6) (q (ReplayFast.packedGroup 6 0x9742d380448033008c001809f001e00040808011001a001c1798fca800f008c0008011034a2374005807305e61e22002c0250a2214bc0d781c31511000e007803105e6002c0028007003600c4175806500ea069458a83f502de000c02c8ab100661dbc013801880670bcc0184005803600c4175806500ea0694002803507ea1bec55180f100b229840b18032806b00c41798007804a006c018800700ca016401a816701e21b7452940358062001c032818c80670bcc3b7403180460042001c003041100be001806a804f000c4d04011800605fc03b80bb004a063c007809f000211840088027013a03c4025860e804f000c03b80ed001a157c204842b004e1aca008c011001e00bc0378654805f000c05d82ef02fe00940c78077013a03c417a803b01062132010c02112ee000411940218b0a003a008c00f002202ec00e817f0062027c55084610042248c017877c8043000c03b85dd0f1224b44c0807b0fed004617a80030176007403b8011064a080c2ee8922802300c404f8aa108c200840084031805208ca017c00300ee03040d587ea8023000c4b1873100ee05fc42d8191006e00e400881f50ef90086001807702fe17744338191004100a6014802b804602ea014c00b02fe02fc0bf802500ce05fc012818f0db2009e3338032804b042c000855a8047006c0074019817a28ba00ac00300ee11a40064013844600f4226400f803a3b92005c0770007000c00582ed049d000e0098035000603e4077802f004a002c00a8aa1001e110411b843f12d609bc09085af06fa34f2007c0150046000c0778aa1003600a401a8043004a10040438063014a00640d0800e80470bb4005401580160bb40148043000603bc20280a5002a018c0098035004a002c07c8da70062077c01581830046081436e802709d6064478f80af03a9008e00180250046002a018c0250006002c0598023807e3faa009c0ef1cc2027c077843700c610140018035013e10dc72c804301de03e4017805b0dba002c0b980150322003401282ed0166231c0008aa101ce3f2c0098119098a01e200ac0f901de00bc0bf400f83be0814015400381de0194077800301f2003c00e83c70082048c006400f81de1014077800f008605540188049014a008c00a80f2801f03e40018001078e03bc021803100920294007802318ba315c24f8c06809303e40018001078e002c177801b01de003420c86dd0246035c0b08d108063002c1778001003603bc001804301f2012402d841902c21b72001c0ef01f2000c08c800b005e00c4200811f080900c600181170086018c018843700d1000e012800b05da013c053801d02be05740288003019a0e6c1ce88cb065a3c6420181750aba3a12001c4010062018402680031e310146005809500fa039c772404f8112002a026c0cd00860ffc00a80608087010c005402580160094021c2ef02cd009604f8433019a055c06f80f9003a00a401a8043009e009402440438052037c031403585de002a014c09f019a019200ac43701160132005c01d01de002c0b38034801704bc00580430052014432e86b5013e118407c8015078e25a403281a502fa048c227805303461da464b810514e9014e04c816a806b04bc00580430052014432e8969034a224447a801501f2250c20685b71f46136c01a89d902d501460d2805f00e202e4027c7cd02d500d60d2889100ca03e40d18769004a30c40278048805303e400a812f078e069400588910086019401481ef05ea00d43e680250092037c095804f186231740918d6a809f1b7405b85f480930f1c00681231a22341c08e8aca806b1004021402580ca008c02d80250db900a6005812f11ea0694448825b12d2027c00a80b9086e10cc02f865d0d6a07bc032805b013e118407c82f5001a00a409185b7027a106200ac157025e019400580f9002a045c0aa800d0fd600d402c8562806b1fac078804912be00d45d14015825e002c0d28891009e010c0ab806501f20054202815d00b6006c09580b5072a0bd42fa818f0db9010e021818500a2027c030843700a605740264053813e0614030843700d2045a028c043009f054c029404381f20194021812302f9010e1e3804180860104685810d1571012607880fd01a60142021cd151596045468840298bea00d42d78ba309d61b7422b80f100d9002e014800b008600a4027800b01f21e64024802303ee0f1c5308c5d097e01643fb40498f3200a400581f70149010e03281f700b5002e027809f005204bc032804300ae015402483cd029610cc06180c70015012607c800f034a05ac45985cb06ce0bd40558048801703e400783c7034a026417a81a3015601242e586050015012602480b480ab003c02a813f087d01560aa8065001e069420b805505ea068c05580b480af010c097809f00ca00a4040815500ae0214045c0230e0d0216200814107ad015e21b80568103010c04f8401010210dc0a483d6810304bc0d280290086027c17a84050036068c1278597080203740a58d83087e19d42d481310b06159c6918a39043d01e664b8a7501d6323a02bc1a501260382021c09f00ca018c21b8029014a010c07c804f00ae02040a0807881030f1c07d80a880f301a40a54043825e027c032802900c610dc021806982aa013202ac05501320312021c311086e052c02183cf00aa) (ReplayFast.packedGroup 3 0x242e3801302aa056c7e3814f05d60394058815d002e007c0578d3f006e03ec62f8c4b005e317201bc029034a00242e38bb5173e2ecc017c07f05f5004e0118005005a00a40098037039200e4383802f143100e601482f302cd00de22d8ca08027001412181e9039e004c05c80fb00ba053c61c40358052009401682f1004600242ee895f024a216a013c029034a070a012c003004a00a403a81a5004e002c46e878901da00347e58072804f00941798028804b00c403a897a803303b400140058046000c04f8101001e000400c800b002200340d285b7081217744af88d5000a2584550801b92c6137c1758aa311ea))) (q (ReplayFast.packedGroup 2 0xc2ee800101da003400380331f950026001845b0ca9001601180110006003c00080ed034a001400588dd001a0bcc7e580730f1100160018005001e06940158aa1000203b4005800d0b6e10242ee801b11a900160108023005206940128035005a001429788d6800b000c0118005004a009c0768029034a) (q (ReplayFast.packedGroup 1 0x1fac00c8015001a06c406d809f07260e440078009008e248c1928f1115f2033c5f286af12c215d43768f5912c500466b08004800f06940184001801e) (ReplayFast.packedGroup 0 0x7400180050062008c003800b002200044af896911aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20133 : (runProg 6 (evenMask 217) (s20133,get4 s20133 0) p20133).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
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
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h32 h64 h76 h79 h84 h87 h94 h96 h99 h112 h116 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s20133 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5140 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1067,Z5855,Z1067,Z1067⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z7301,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,Z3375⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5314 u32 32) u96 96),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1316,(R Z6811 u99 99),Z1316,Z1316⟩,⟨(R u12 Z2258 12),Z7518,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3633⟩,⟨⟨(R u12 Z560 12),(R (R Z5520 u32 32) u96 96),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1592,Z6920,Z1592,Z1592⟩,⟨(R (R Z2585 u54 54) u58 58),Z7808,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3837⟩,⟨⟨(R u65 Z853 65),(R (R Z5649 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1834,(R Z7093 u116 116),Z1834,Z1834⟩,(R (R Z2876 u87 87) u103 103),(R (R Z4986 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5171 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1105,Z6734,Z1105,Z1105⟩,⟨(R u121 Z2126 121),(R Z7386 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3434⟩,⟨⟨(R u1 Z389 1),Z5369,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1370,Z6848,Z1370,Z1370⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7586 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3677⟩,⟨⟨(R u79 Z637 79),(R (R Z5599 u32 32) u96 96),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1724,Z6949,Z1724,Z1724⟩,(R (R (R Z2660 u99 99) u116 116) u123 123),(R (R Z4263 u32 32) u96 96)⟩,⟨⟨(R Z911 u84 84),(R Z5692 u112 112),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1879,Z7147,Z1879,Z1879⟩,(R u57 Z2945 57),Z5027⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5200,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),Z6764,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z7442 u116 116),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3505⟩,⟨⟨Z459,Z5406,Z459,Z459⟩,⟨(R u12 Z1404 12),(R Z6872 u116 116),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2407,(R Z7628 u116 116),Z2407,Z2407⟩,Z3737⟩,⟨⟨(R u94 Z686 94),(R (R Z5617 u32 32) u96 96),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1755,Z7037,Z1755,Z1755⟩,Z2679,(R Z4904 u84 84)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5790,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1931,(R Z7195 u99 99),Z1931,Z1931⟩,(R Z3095 u58 58),(R Z5070 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z5243 u32 32) u96 96),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u121 Z1268 121),(R Z6791 u116 116),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2242,Z7490,Z2242,Z2242⟩,Z3566⟩,⟨⟨Z535,Z5471,Z535,Z535⟩,⟨(R u94 Z1476 94),Z6893,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u57 Z2518 57),(R Z7751 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3789⟩,⟨⟨Z758,(R (R (R Z5633 u32 32) u96 96) u112 112),Z758,Z758⟩,⟨Z1791,Z7068,Z1791,Z1791⟩,(R (R Z2766 u118 118) u125 125),(R Z4945 u112 112)⟩,⟨⟨Z985,Z5826,Z985,Z985⟩,⟨(R u7 Z1987 7),Z7253,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u64 (R u62 Z3276 62) 64),(R (R (R Z5115 u32 32) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5147 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1074 u69 69),Z5866,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u57 Z2086 57),Z7310,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3382⟩,⟨⟨(R Z298 u69 69),(R (R Z5341 u32 32) u96 96),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1322,(R Z6816 u116 116),Z1322,Z1322⟩,⟨(R u12 Z2262 12),(R Z7529 u116 116),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3645⟩,⟨⟨(R u12 Z564 12),Z5573,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1659,(R Z6925 u99 99),Z1659,Z1659⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7823 u99 99),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3854⟩,⟨⟨Z864,Z5661,Z864,Z864⟩,⟨Z1838,Z7107,Z1838,Z1838⟩,Z2885,(R (R Z4990 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5178 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,(R Z6741 u99 99),Z1114,Z1114⟩,⟨(R (R Z2157 u46 46) u58 58),Z7401,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3446⟩,⟨⟨(R u65 Z418 65),Z5378,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1379,(R Z6854 u116 116),Z1379,Z1379⟩,⟨Z2332,Z7591,Z2332,Z2332⟩,Z3707⟩,⟨⟨(R Z650 u69 69),(R (R Z5604 u32 32) u96 96),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1735,Z6961,Z1735,Z1735⟩,Z2667,(R (R Z4427 u32 32) u96 96)⟩,⟨⟨Z915,Z5703,Z915,Z915⟩,⟨Z1897,(R (R Z7156 u99 99) u116 116),Z1897,Z1897⟩,(R u121 Z2961 121),(R Z5040 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5206,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1205,Z6779,Z1205,Z1205⟩,⟨Z2204,Z7458,Z2204,Z2204⟩,Z3519⟩,⟨⟨Z485,Z5429,Z485,Z485⟩,⟨(R u12 Z1414 12),(R Z6879 u116 116),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R Z2426 u15 15),Z7639,(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3754⟩,⟨⟨(R u94 Z695 94),(R (R Z5621 u32 32) u96 96),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1759,Z7048,Z1759,Z1759⟩,Z2684,(R (R Z4914 u84 84) u112 112)⟩,⟨⟨Z973,(R Z5798 u112 112),Z973,Z973⟩,⟨(R (R Z1949 u46 46) u54 54),Z7203,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u64 Z3220 64),(R Z5079 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5261 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1276 121),Z6796,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2246 12),Z7498,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3572⟩,⟨⟨(R u12 Z548 12),(R Z5492 u112 112),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1499 u125 125),Z6897,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2542 121),(R Z7757 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3803⟩,⟨⟨Z811,(R (R (R Z5637 u32 32) u96 96) u112 112),Z811,Z811⟩,⟨Z1821,Z7072,Z1821,Z1821⟩,Z2825,Z4949⟩,⟨⟨Z989,Z5836,Z989,Z989⟩,⟨(R u7 Z1995 7),(R Z7275 u99 99),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3325,(R (R (R Z5119 u32 32) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5157 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1079,Z6716,Z1079,Z1079⟩,⟨(R u57 Z2102 57),Z7332,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3388⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u94 Z1331 94),Z6824,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2282,(R (R Z7550 u99 99) u116 116),Z2282,Z2282⟩,Z3658⟩,⟨⟨(R u12 Z572 12),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R u65 Z1692 65),Z6932,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,(R (R Z7830 u99 99) u116 116),Z2613,Z2613⟩,Z3864⟩,⟨⟨Z882,(R Z5673 u112 112),Z882,Z882⟩,⟨Z1859,Z7124,Z1859,Z1859⟩,Z2897,Z5010⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5184 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1132 7),Z6749,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2164,(R Z7409 u116 116),Z2164,Z2164⟩,Z3455⟩,⟨⟨(R u65 Z428 65),(R Z5383 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1392 u123 123),(R Z6861 u116 116),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7595 u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3713⟩,⟨⟨Z657,(R (R Z5609 u32 32) u96 96),Z657,Z657⟩,⟨Z1743,(R Z6985 u99 99),Z1743,Z1743⟩,Z2671,(R (R (R Z4441 u32 32) u96 96) u112 112)⟩,⟨⟨Z938,(R Z5736 u112 112),Z938,Z938⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z7168 u116 116),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u57 Z3020 57),Z5053⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5235 u32 32) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),Z6783,(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨Z2212,(R Z7469 u99 99),Z2212,Z2212⟩,Z3534⟩,⟨⟨(R Z489 u76 76),(R (R Z5434 u32 32) u96 96),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1444 u76 76) u84 84),Z6885,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u79 Z2446 79),(R Z7703 u116 116),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3776⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1763,Z7055,Z1763,Z1763⟩,Z2690,Z4921⟩,⟨⟨Z977,Z5805,Z977,Z977⟩,⟨Z1963,(R Z7213 u116 116),Z1963,Z1963⟩,(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z5085 u84 84)⟩⟩,⟨⟨⟨Z262,Z5288,Z262,Z262⟩,⟨Z1282,Z6801,Z1282,Z1282⟩,⟨Z2250,Z7502,Z2250,Z2250⟩,Z3595⟩,⟨⟨(R u12 Z552 12),(R (R Z5512 u32 32) u96 96),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6902,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u121 Z2550 121),(R Z7769 u99 99),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3818⟩,⟨⟨(R u1 Z825 1),(R (R Z5641 u32 32) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1825,Z7077,Z1825,Z1825⟩,Z2848,(R (R Z4966 u32 32) u96 96)⟩,⟨⟨Z996,(R Z5842 u112 112),Z996,Z996⟩,⟨Z2041,Z7293,Z2041,Z2041⟩,Z3337,(R (R (R Z5123 u32 32) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5165 u84 84) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z6724 u99 99),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2119 121),(R Z7351 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3427⟩,⟨⟨(R u7 Z342 7),(R (R Z5350 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1363,(R Z6841 u99 99),Z1363,Z1363⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z7566 u116 116),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3671⟩,⟨⟨(R Z623 u15 15),(R (R Z5595 u32 32) u96 96),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u65 Z1704 65),Z6938,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2632,Z3881⟩,⟨⟨Z907,Z5685,Z907,Z907⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z7135 u116 116),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,(R (R Z2928 u118 118) u128 128),Z5017⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5190 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1141 7),(R Z6757 u99 99),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7421 u116 116),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3498⟩,⟨⟨Z440,(R Z5397 u112 112),Z440,Z440⟩,⟨(R u12 Z1397 12),(R Z6866 u99 99),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R Z2347 u125 125),(R Z7603 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3719⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5613 u32 32) u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1750,Z6995,Z1750,Z1750⟩,Z2675,(R (R Z4461 u32 32) u96 96)⟩,⟨⟨Z943,Z5766,Z943,Z943⟩,⟨(R (R Z1923 u69 69) u103 103),Z7189,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,(R u57 Z3032 57),(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z5239 u32 32) u96 96),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u57 Z1239 57),Z6787,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2236 u99 99) u123 123),(R Z7481 u116 116),(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,Z3548⟩,⟨⟨Z493,(R (R Z5438 u32 32) u96 96),Z493,Z493⟩,⟨Z1461,Z6889,Z1461,Z1461⟩,⟨(R u64 Z2464 64),Z7742,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3783⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z5629 u32 32) u96 96),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1787,(R Z7061 u99 99),Z1787,Z1787⟩,(R (R Z2744 u54 54) u61 61),Z4931⟩,⟨⟨Z981,Z5815,Z981,Z981⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7225 u116 116),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u64 (R u62 Z3265 62) 64),(R Z5100 u84 84)⟩⟩,⟨⟨⟨Z269,Z5301,Z269,Z269⟩,⟨(R Z1312 u58 58),Z6805,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2254,(R Z7510 u116 116),Z2254,Z2254⟩,Z3610⟩,⟨⟨(R u12 Z556 12),(R (R Z5516 u32 32) u96 96),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1553,Z6909,Z1553,Z1553⟩,⟨Z2576,(R Z7792 u116 116),Z2576,Z2576⟩,Z3825⟩,⟨⟨(R u65 Z845 65),(R (R Z5645 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1830,Z7084,Z1830,Z1830⟩,Z2856,(R (R Z4982 u32 32) u96 96)⟩,⟨⟨Z1044,(R Z5848 u112 112),Z1044,Z1044⟩,⟨Z2053,Z7297,Z2053,Z2053⟩,Z3353,(R (R Z5131 u84 84) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5141 u84 84) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5858,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),Z7302,(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,Z3376⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z5325,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1317,Z6813,Z1317,Z1317⟩,⟨Z2259,(R Z7520 u116 116),Z2259,Z2259⟩,Z3641⟩,⟨⟨(R u12 Z561 12),(R Z5552 u112 112),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u79 Z1595 79),Z6922,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7810 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3839⟩,⟨⟨(R u65 Z854 65),(R (R Z5650 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1835,Z7096,Z1835,Z1835⟩,(R (R Z2877 u87 87) u103 103),(R (R Z4987 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5172 u84 84) u112 112),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u94 Z1107 94),Z6735,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u121 Z2128 121),(R Z7393 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3437⟩,⟨⟨(R u1 Z392 1),Z5371,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1372,(R Z6849 u99 99),Z1372,Z1372⟩,⟨(R (R Z2318 u46 46) u61 61),Z7588,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3689⟩,⟨⟨(R u79 Z638 79),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1726,(R Z6952 u99 99),Z1726,Z1726⟩,(R (R Z2661 u116 116) u123 123),(R Z4343 u112 112)⟩,⟨⟨(R Z912 u84 84),Z5693,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1885,Z7149,Z1885,Z1885⟩,(R u57 Z2946 57),Z5034⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5201 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1182,(R Z6772 u99 99),Z1182,Z1182⟩,⟨Z2189,Z7449,Z2189,Z2189⟩,Z3506⟩,⟨⟨Z473,Z5407,Z473,Z473⟩,⟨(R u12 Z1408 12),Z6874,(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2412,(R Z7630 u116 116),Z2412,Z2412⟩,Z3738⟩,⟨⟨Z689,(R (R (R Z5618 u32 32) u96 96) u112 112),Z689,Z689⟩,⟨Z1756,Z7038,Z1756,Z1756⟩,Z2680,(R Z4905 u84 84)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5793,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1937,Z7197,Z1937,Z1937⟩,(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z5244 u32 32) u96 96),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u121 Z1270 121),Z6793,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2243,Z7491,Z2243,Z2243⟩,Z3568⟩,⟨⟨(R u79 Z538 79),Z5476,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u94 Z1478 94),(R Z6894 u99 99),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u121 Z2535 121),(R (R Z7752 u99 99) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3799⟩,⟨⟨(R u12 Z771 12),(R (R (R Z5634 u32 32) u96 96) u112 112),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1818,Z7069,Z1818,Z1818⟩,(R (R Z2767 u118 118) u125 125),Z4946⟩,⟨⟨Z986,Z5827,Z986,Z986⟩,⟨(R u7 Z1990 7),Z7267,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u64 (R u62 Z3278 62) 64),(R (R (R Z5116 u32 32) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5148 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1075 u69 69) u87 87),Z5868,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u57 Z2089 57),Z7322,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3384⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z5342 u32 32) u96 96),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u94 Z1325 94),Z6817,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2270,Z7531,Z2270,Z2270⟩,Z3647⟩,⟨⟨(R u12 Z565 12),(R (R Z5588 u32 32) u96 96),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R u1 Z1663 1),Z6926,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7824 u99 99),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3859⟩,⟨⟨Z875,(R Z5665 u112 112),Z875,Z875⟩,⟨Z1839,Z7114,Z1839,Z1839⟩,Z2888,Z4997⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5180 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u94 Z1116 94),Z6743,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7402,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3447⟩,⟨⟨(R u65 Z421 65),Z5379,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1389 u123 123),(R Z6856 u99 99),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2334,Z7592,Z2334,Z2334⟩,Z3708⟩,⟨⟨Z652,(R (R Z5606 u32 32) u96 96),Z652,Z652⟩,⟨Z1736,(R Z6975 u99 99),Z1736,Z1736⟩,Z2668,(R (R Z4431 u32 32) u96 96)⟩,⟨⟨(R Z916 u84 84),Z5707,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1902,Z7158,Z1902,Z1902⟩,(R u121 Z2962 121),Z5045⟩⟩,⟨⟨⟨Z87,Z5207,Z87,Z87⟩,⟨(R Z1206 u32 32),Z6780,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2207,(R Z7459 u116 116),Z2207,Z2207⟩,Z3522⟩,⟨⟨Z486,(R (R Z5431 u32 32) u96 96),Z486,Z486⟩,⟨Z1424,(R Z6881 u116 116),Z1424,Z1424⟩,⟨Z2439,(R Z7641 u116 116),Z2439,Z2439⟩,Z3756⟩,⟨⟨(R Z700 u110 110),(R (R Z5622 u32 32) u96 96),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1760,Z7049,Z1760,Z1760⟩,Z2685,(R Z4915 u84 84)⟩,⟨⟨Z974,(R Z5799 u112 112),Z974,Z974⟩,⟨Z1951,Z7204,Z1951,Z1951⟩,(R u64 Z3221 64),(R Z5080 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5267,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1277 121),Z6797,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2247,(R Z7499 u116 116),Z2247,Z2247⟩,Z3574⟩,⟨⟨(R u12 Z549 12),Z5501,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6898,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u121 Z2544 121),(R Z7761 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3805⟩,⟨⟨(R u1 Z814 1),(R (R Z5638 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,Z7073,Z1822,Z1822⟩,Z2826,Z4950⟩,⟨⟨Z990,(R Z5838 u112 112),Z990,Z990⟩,⟨(R u7 Z1996 7),(R (R Z7276 u99 99) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3326,(R (R (R (R Z5120 u32 32) u84 84) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5158 u84 84) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1082,Z6717,Z1082,Z1082⟩,⟨(R u121 Z2112 121),Z7337,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3390⟩,⟨⟨(R u7 Z339 7),(R (R Z5346 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1338 u122 122),Z6829,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2289 u112 112),(R Z7559 u116 116),(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3661⟩,⟨⟨Z599,(R (R Z5592 u32 32) u96 96),Z599,Z599⟩,⟨(R u65 Z1694 65),Z6933,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2619,(R Z7844 u116 116),Z2619,Z2619⟩,Z3866⟩,⟨⟨Z884,Z5678,Z884,Z884⟩,⟨Z1862,(R Z7126 u116 116),Z1862,Z1862⟩,Z2914,Z5011⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5185 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1135 7),Z6750,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2166,Z7412,Z2166,Z2166⟩,Z3456⟩,⟨⟨(R u65 Z430 65),Z5386,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1393 u123 123),(R Z6863 u99 99),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7596,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3715⟩,⟨⟨Z663,(R (R (R Z5610 u32 32) u96 96) u112 112),Z663,Z663⟩,⟨Z1744,Z6988,Z1744,Z1744⟩,Z2672,(R (R (R Z4443 u32 32) u96 96) u112 112)⟩,⟨⟨Z940,Z5741,Z940,Z940⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z7170 u116 116),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R u57 Z3021 57),Z5056⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5236 u32 32) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),Z6784,(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨Z2216,(R Z7471 u99 99),Z2216,Z2216⟩,Z3545⟩,⟨⟨(R Z490 u76 76),(R (R Z5435 u32 32) u96 96),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z6886,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z7728 u116 116),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,Z3778⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R (R Z5626 u32 32) u96 96),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1764,Z7058,Z1764,Z1764⟩,Z2719,(R (R Z4924 u32 32) u96 96)⟩,⟨⟨Z978,Z5806,Z978,Z978⟩,⟨(R (R Z1971 u110 110) u118 118),Z7216,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z5086 u84 84)⟩⟩,⟨⟨⟨Z265,(R Z5292 u112 112),Z265,Z265⟩,⟨Z1288,Z6802,Z1288,Z1288⟩,⟨(R u12 Z2251 12),Z7503,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3596⟩,⟨⟨(R u12 Z553 12),(R (R Z5513 u32 32) u96 96),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6903,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u121 Z2551 121),(R Z7774 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3821⟩,⟨⟨(R u1 Z827 1),(R (R Z5642 u32 32) u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1826,Z7078,Z1826,Z1826⟩,Z2850,(R (R Z4979 u32 32) u96 96)⟩,⟨⟨Z1032,(R Z5843 u112 112),Z1032,Z1032⟩,⟨Z2042,Z7294,Z2042,Z2042⟩,Z3339,(R (R (R Z5124 u32 32) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5167 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6731,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2121 121),(R Z7368 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3428⟩,⟨⟨(R u7 Z343 7),(R (R Z5351 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1364,Z6843,Z1364,Z1364⟩,⟨(R (R Z2294 u76 76) u112 112),Z7568,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3672⟩,⟨⟨(R u79 Z626 79),(R (R Z5596 u32 32) u96 96),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1712,(R Z6939 u99 99),Z1712,Z1712⟩,Z2634,(R (R Z4071 u32 32) u96 96)⟩,⟨⟨Z908,Z5686,Z908,Z908⟩,⟨(R (R Z1868 u99 99) u116 116),Z7137,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128),Z5018⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5192 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1143 7),Z6759,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7425,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3500⟩,⟨⟨(R u12 Z452 12),(R Z5401 u112 112),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1398,(R (R Z6867 u99 99) u116 116),Z1398,Z1398⟩,⟨Z2401,(R Z7610 u116 116),Z2401,Z2401⟩,Z3722⟩,⟨⟨(R u94 Z681 94),(R (R Z5614 u32 32) u96 96),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1752,Z6996,Z1752,Z1752⟩,Z2676,(R (R Z4463 u32 32) u96 96)⟩,⟨⟨Z958,(R Z5772 u112 112),Z958,Z958⟩,⟨Z1924,Z7191,Z1924,Z1924⟩,(R u57 Z3033 57),(R Z5065 u84 84)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5240 u32 32) u96 96) u112 112),Z164,Z164⟩,⟨(R u57 Z1242 57),Z6788,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2239 u99 99) u123 123),(R Z7484 u116 116),(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,Z3551⟩,⟨⟨(R u12 Z503 12),(R (R Z5441 u32 32) u96 96),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6890,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2507,Z7743,Z2507,Z2507⟩,Z3784⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R Z5630 u32 32) u96 96),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1788,Z7063,Z1788,Z1788⟩,Z2757,Z4935⟩,⟨⟨Z982,(R Z5817 u112 112),Z982,Z982⟩,⟨(R u7 Z1981 7),Z7227,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u64 (R u62 Z3266 62) 64),(R (R (R Z5102 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨Z270,Z5302,Z270,Z270⟩,⟨(R (R Z1313 u30 30) u58 58),Z6807,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u12 Z2255 12),Z7512,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3613⟩,⟨⟨(R u12 Z557 12),(R (R Z5517 u32 32) u96 96),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1566,Z6912,Z1566,Z1566⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7798 u99 99),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3830⟩,⟨⟨(R u65 Z847 65),(R (R Z5646 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1831,Z7086,Z1831,Z1831⟩,Z2862,(R (R Z4983 u32 32) u96 96)⟩,⟨⟨Z1046,(R Z5851 u112 112),Z1046,Z1046⟩,⟨Z2055,Z7298,Z2055,Z2055⟩,Z3359,(R Z5132 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5145 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5860,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),Z7303,(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,Z3378⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5327 u32 32) u96 96),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u94 Z1319 94),Z6814,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u12 Z2260 12),Z7522,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3642⟩,⟨⟨(R u12 Z562 12),Z5557,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R u79 Z1598 79),Z6923,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2596,(R Z7813 u116 116),Z2596,Z2596⟩,Z3840⟩,⟨⟨(R u65 Z856 65),(R (R Z5651 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1836,Z7097,Z1836,Z1836⟩,Z2878,(R (R Z4988 u32 32) u96 96)⟩⟩,⟨⟨⟨Z35,(R (R Z5175 u84 84) u112 112),Z35,Z35⟩,⟨Z1108,Z6737,Z1108,Z1108⟩,⟨Z2131,Z7398,Z2131,Z2131⟩,Z3439⟩,⟨⟨(R u1 Z398 1),Z5376,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1373,Z6851,Z1373,Z1373⟩,⟨(R (R Z2319 u46 46) u61 61),Z7589,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3691⟩,⟨⟨(R u79 Z641 79),(R (R Z5602 u32 32) u96 96),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1729,Z6955,Z1729,Z1729⟩,(R (R (R Z2663 u99 99) u116 116) u123 123),(R (R Z4371 u32 32) u96 96)⟩,⟨⟨(R Z913 u84 84),Z5696,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1893,(R Z7150 u116 116),Z1893,Z1893⟩,(R u57 Z2947 57),(R Z5036 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5204,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1195,Z6774,Z1195,Z1195⟩,⟨Z2194,(R Z7451 u116 116),Z2194,Z2194⟩,Z3508⟩,⟨⟨Z476,Z5408,Z476,Z476⟩,⟨Z1409,Z6875,Z1409,Z1409⟩,⟨Z2413,(R Z7632 u116 116),Z2413,Z2413⟩,Z3739⟩,⟨⟨(R u94 Z690 94),(R (R Z5619 u32 32) u96 96),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1757,Z7042,Z1757,Z1757⟩,Z2681,(R (R (R Z4908 u32 32) u84 84) u96 96)⟩,⟨⟨Z971,Z5794,Z971,Z971⟩,⟨(R (R Z1945 u46 46) u54 54),Z7198,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R (R (R Z5075 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R Z5245 u32 32) u96 96),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u121 Z1271 121),Z6794,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2244,Z7496,Z2244,Z2244⟩,Z3569⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5479,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u94 Z1479 94),Z6895,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u121 Z2538 121),(R Z7753 u99 99),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3800⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R (R Z5635 u32 32) u96 96) u112 112),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1819,Z7070,Z1819,Z1819⟩,(R (R Z2769 u118 118) u125 125),Z4947⟩,⟨⟨Z987,Z5828,Z987,Z987⟩,⟨(R u7 Z1992 7),Z7271,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3318,(R (R (R Z5117 u32 32) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5150 u84 84) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1076,Z6713,Z1076,Z1076⟩,⟨(R u57 Z2095 57),Z7326,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3385⟩,⟨⟨(R u7 Z335 7),(R (R Z5343 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u94 Z1326 94),Z6818,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2271,Z7534,Z2271,Z2271⟩,Z3649⟩,⟨⟨(R u12 Z566 12),(R (R Z5589 u32 32) u96 96),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u1 Z1666 1),Z6927,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z7825 u99 99) u116 116),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3861⟩,⟨⟨Z877,Z5670,Z877,Z877⟩,⟨Z1855,(R Z7116 u116 116),Z1855,Z1855⟩,(R u64 Z2895 64),Z5000⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5181 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 Z1119 94),Z6744,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7403,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3451⟩,⟨⟨(R u65 Z422 65),Z5380,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1390 u123 123),Z6858,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2336,Z7593,Z2336,Z2336⟩,Z3710⟩,⟨⟨Z653,(R (R Z5607 u32 32) u96 96),Z653,Z653⟩,⟨Z1740,Z6978,Z1740,Z1740⟩,Z2669,(R (R Z4435 u32 32) u96 96)⟩,⟨⟨Z917,(R Z5718 u112 112),Z917,Z917⟩,⟨Z1905,Z7163,Z1905,Z1905⟩,(R u121 Z2963 121),Z5046⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5222 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1207 u32 32),Z6781,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2209,(R Z7461 u99 99),Z2209,Z2209⟩,Z3524⟩,⟨⟨(R Z487 u76 76),(R (R Z5432 u32 32) u96 96),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z6883 u116 116),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u79 Z2440 79),(R Z7683 u116 116),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3763⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z5623 u32 32) u96 96),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1761,(R Z7051 u116 116),Z1761,Z1761⟩,Z2686,(R Z4919 u84 84)⟩,⟨⟨Z975,(R Z5800 u112 112),Z975,Z975⟩,⟨Z1954,Z7205,Z1954,Z1954⟩,Z3231,(R (R Z5081 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5278 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1279 121),Z6798,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2248,Z7500,Z2248,Z2248⟩,Z3579⟩,⟨⟨(R u12 Z550 12),(R (R Z5509 u32 32) u96 96),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z6899 u116 116),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u121 Z2547 121),(R Z7764 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3806⟩,⟨⟨(R u1 Z817 1),(R (R Z5639 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1823,Z7074,Z1823,Z1823⟩,Z2830,Z4951⟩,⟨⟨Z994,(R Z5839 u112 112),Z994,Z994⟩,⟨(R u7 Z1997 7),(R Z7285 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3328,(R (R (R Z5121 u32 32) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5159 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1088,Z6719,Z1088,Z1088⟩,⟨(R u121 Z2115 121),Z7338,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3424⟩,⟨⟨(R u7 Z340 7),(R (R Z5348 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,Z6835,Z1341,Z1341⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z7562 u116 116),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3663⟩,⟨⟨Z609,(R (R Z5593 u32 32) u96 96),Z609,Z609⟩,⟨(R u65 Z1695 65),Z6936,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2620,(R Z7846 u116 116),Z2620,Z2620⟩,Z3868⟩,⟨⟨Z897,Z5679,Z897,Z897⟩,⟨(R (R Z1865 u99 99) u116 116),Z7132,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,(R (R (R Z2925 u116 116) u118 118) u128 128),Z5015⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5188 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1137 7),Z6753,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2171,Z7413,Z2171,Z2171⟩,Z3458⟩,⟨⟨(R u65 Z431 65),Z5388,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1394,(R Z6864 u99 99),Z1394,Z1394⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7598 u99 99),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3716⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5611 u32 32) u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1746,(R Z6990 u116 116),Z1746,Z1746⟩,Z2673,(R (R Z4451 u32 32) u96 96)⟩,⟨⟨Z941,(R Z5754 u112 112),Z941,Z941⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z7172 u116 116),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,(R u57 Z3022 57),(R Z5059 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5237 u32 32) u96 96),Z141,Z141⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),Z6785,(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96)⟩,⟨Z2219,(R (R Z7472 u99 99) u116 116),Z2219,Z2219⟩,Z3546⟩,⟨⟨Z491,(R (R (R Z5436 u32 32) u96 96) u112 112),Z491,Z491⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z6887,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2459,(R Z7734 u99 99),Z2459,Z2459⟩,Z3780⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z5627 u32 32) u96 96),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1771,Z7059,Z1771,Z1771⟩,(R (R Z2740 u54 54) u61 61),Z4927⟩,⟨⟨Z979,Z5809,Z979,Z979⟩,⟨(R (R Z1974 u110 110) u118 118),Z7217,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z5087 u84 84)⟩⟩,⟨⟨⟨Z267,(R Z5296 u112 112),Z267,Z267⟩,⟨(R (R Z1310 u30 30) u58 58),Z6803,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u12 Z2252 12),(R Z7505 u99 99),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3608⟩,⟨⟨(R u12 Z554 12),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z6905,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2556,(R (R Z7780 u99 99) u116 116),Z2556,Z2556⟩,Z3823⟩,⟨⟨(R u65 Z840 65),(R (R Z5643 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1827,(R Z7080 u116 116),Z1827,Z1827⟩,Z2852,(R (R Z4980 u32 32) u96 96)⟩,⟨⟨Z1038,(R Z5844 u112 112),Z1038,Z1038⟩,⟨Z2047,Z7295,Z2047,Z2047⟩,Z3351,(R (R (R Z5125 u32 32) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5168 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1103,Z6732,Z1103,Z1103⟩,⟨(R u121 Z2123 121),(R Z7375 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3430⟩,⟨⟨(R u7 Z344 7),Z5359,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1365,Z6844,Z1365,Z1365⟩,⟨Z2295,Z7578,Z2295,Z2295⟩,Z3674⟩,⟨⟨(R u79 Z629 79),(R (R Z5597 u32 32) u96 96),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1715,Z6941,Z1715,Z1715⟩,Z2635,(R (R (R Z4139 u32 32) u84 84) u96 96)⟩,⟨⟨Z909,(R Z5688 u112 112),Z909,Z909⟩,⟨(R (R Z1869 u99 99) u116 116),Z7142,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,(R u57 Z2940 57),Z5019⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5195 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1146 7),Z6760,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2186 u122 122),Z7429,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3501⟩,⟨⟨(R u12 Z453 12),Z5404,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u12 Z1402 12),(R Z6868 u99 99),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2402,(R (R Z7616 u99 99) u116 116),Z2402,Z2402⟩,Z3733⟩,⟨⟨Z683,(R (R Z5615 u32 32) u96 96),Z683,Z683⟩,⟨Z1753,(R Z6999 u116 116),Z1753,Z1753⟩,Z2677,(R (R Z4467 u32 32) u96 96)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5775,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1925,Z7192,Z1925,Z1925⟩,(R u57 Z3034 57),(R (R Z5066 u84 84) u112 112)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R Z5241 u32 32) u96 96),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u57 Z1248 57),Z6789,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2240 u99 99) u123 123),(R Z7486 u116 116),(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,Z3563⟩,⟨⟨(R Z519 u15 15),(R (R Z5442 u32 32) u96 96),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6891,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),(R Z7749 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3786⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R Z5631 u32 32) u96 96),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1789,Z7064,Z1789,Z1789⟩,Z2761,Z4936⟩,⟨⟨Z983,(R Z5820 u112 112),Z983,Z983⟩,⟨(R u7 Z1984 7),(R Z7246 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u64 (R u62 Z3267 62) 64),(R Z5109 u84 84)⟩⟩,⟨⟨⟨Z291,Z5306,Z291,Z291⟩,⟨(R (R Z1314 u30 30) u58 58),Z6808,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2256,Z7513,Z2256,Z2256⟩,Z3620⟩,⟨⟨(R u12 Z558 12),(R (R Z5518 u32 32) u96 96),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R Z1579 u15 15),Z6918,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7799 u99 99),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3833⟩,⟨⟨(R u65 Z849 65),(R (R Z5647 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1832,Z7090,Z1832,Z1832⟩,(R (R Z2874 u87 87) u103 103),(R (R (R Z4984 u32 32) u96 96) u112 112)⟩,⟨⟨Z1049,(R Z5852 u112 112),Z1049,Z1049⟩,⟨Z2068,Z7299,Z2068,Z2068⟩,Z3372,(R Z5133 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5146 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1073 u69 69) u87 87),Z5864,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2083,(R Z7305 u116 116),Z2083,Z2083⟩,Z3380⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5340 u32 32) u96 96),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u94 Z1320 94),Z6815,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u12 Z2261 12),Z7525,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3644⟩,⟨⟨(R u12 Z563 12),(R Z5570 u112 112),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R (R Z1601 u87 87) u96 96),Z6924,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7815 u116 116),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3841⟩,⟨⟨Z859,(R (R Z5652 u32 32) u96 96),Z859,Z859⟩,⟨Z1837,(R Z7105 u116 116),Z1837,Z1837⟩,Z2884,(R (R Z4989 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5176 u84 84) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u94 Z1113 94),Z6738,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2136,Z7400,Z2136,Z2136⟩,Z3443⟩,⟨⟨(R u65 Z415 65),Z5377,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,Z6853,Z1375,Z1375⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7590 u99 99),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3696⟩,⟨⟨Z644,(R (R Z5603 u32 32) u96 96),Z644,Z644⟩,⟨Z1734,(R Z6957 u116 116),Z1734,Z1734⟩,(R (R (R Z2664 u99 99) u116 116) u123 123),(R (R Z4423 u32 32) u96 96)⟩,⟨⟨(R Z914 u84 84),Z5700,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1894,(R Z7153 u99 99),Z1894,Z1894⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5038 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5205,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1203 u32 32),(R Z6777 u116 116),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2198,(R Z7454 u99 99),Z2198,Z2198⟩,Z3512⟩,⟨⟨Z484,Z5413,Z484,Z484⟩,⟨(R u12 Z1410 12),(R Z6876 u116 116),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2418,(R Z7636 u99 99),Z2418,Z2418⟩,Z3741⟩,⟨⟨(R u94 Z692 94),(R (R Z5620 u32 32) u96 96),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1758,Z7043,Z1758,Z1758⟩,Z2682,(R Z4911 u84 84)⟩,⟨⟨Z972,(R Z5796 u112 112),Z972,Z972⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7200 u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3211,(R Z5078 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5246 u32 32) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1274 121),Z6795,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2245,Z7497,Z2245,Z2245⟩,Z3570⟩,⟨⟨(R u12 Z547 12),Z5486,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u94 Z1481 94),Z6896,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u121 Z2541 121),Z7754,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3801⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),(R (R (R Z5636 u32 32) u96 96) u112 112),(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112)⟩,⟨Z1820,Z7071,Z1820,Z1820⟩,(R (R Z2770 u118 118) u125 125),Z4948⟩,⟨⟨Z988,Z5830,Z988,Z988⟩,⟨(R u7 Z1993 7),(R Z7273 u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3319,(R (R (R Z5118 u32 32) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5155 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1077,Z6715,Z1077,Z1077⟩,⟨(R u57 Z2100 57),(R Z7330 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3386⟩,⟨⟨(R u7 Z337 7),(R (R Z5344 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1328,(R Z6822 u99 99),Z1328,Z1328⟩,⟨Z2276,Z7543,Z2276,Z2276⟩,Z3651⟩,⟨⟨(R u12 Z569 12),(R (R Z5590 u32 32) u96 96),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u1 Z1672 1),Z6928,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z7828 u99 99) u116 116),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3862⟩,⟨⟨Z879,Z5672,Z879,Z879⟩,⟨Z1857,Z7123,Z1857,Z1857⟩,(R u64 Z2896 64),(R Z5005 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5182 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1125 u118 118),(R Z6746 u116 116),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7406,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3454⟩,⟨⟨(R u65 Z427 65),Z5382,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1391 u123 123),Z6859,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2339,Z7594,Z2339,Z2339⟩,Z3712⟩,⟨⟨Z654,(R (R Z5608 u32 32) u96 96),Z654,Z654⟩,⟨Z1741,(R Z6980 u116 116),Z1741,Z1741⟩,Z2670,(R (R Z4439 u32 32) u96 96)⟩,⟨⟨Z926,Z5727,Z926,Z926⟩,⟨Z1914,(R Z7165 u116 116),Z1914,Z1914⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z5052⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5234,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),Z6782,(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96)⟩,⟨Z2210,(R Z7466 u116 116),Z2210,Z2210⟩,Z3531⟩,⟨⟨(R Z488 u76 76),(R (R Z5433 u32 32) u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1442 u84 84) u96 96),Z6884,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u79 Z2443 79),(R Z7695 u116 116),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3775⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z5624 u32 32) u96 96),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1762,Z7054,Z1762,Z1762⟩,Z2689,(R Z4920 u84 84)⟩,⟨⟨Z976,(R Z5801 u112 112),Z976,Z976⟩,⟨Z1957,Z7207,Z1957,Z1957⟩,Z3257,(R Z5082 u84 84)⟩⟩,⟨⟨⟨Z247,Z5283,Z247,Z247⟩,⟨(R u121 Z1280 121),(R Z6799 u99 99),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u12 Z2249 12),Z7501,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3589⟩,⟨⟨(R u12 Z551 12),(R (R Z5511 u32 32) u96 96),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z6900,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u121 Z2548 121),(R Z7766 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3809⟩,⟨⟨(R u1 Z823 1),(R (R Z5640 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1824,(R Z7075 u99 99),Z1824,Z1824⟩,Z2836,(R (R Z4953 u32 32) u96 96)⟩,⟨⟨Z995,(R Z5841 u112 112),Z995,Z995⟩,⟨Z2030,(R Z7288 u116 116),Z2030,Z2030⟩,Z3333,(R (R (R Z5122 u32 32) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5163 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6720,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2117 121),Z7340,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3425⟩,⟨⟨(R u7 Z341 7),(R (R Z5349 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,(R Z6837 u116 116),Z1358,Z1358⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z7564 u116 116),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3665⟩,⟨⟨(R Z620 u15 15),(R (R Z5594 u32 32) u96 96),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u65 Z1703 65),Z6937,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2623,Z3875⟩,⟨⟨Z899,(R Z5680 u112 112),Z899,Z899⟩,⟨(R Z1866 u99 99),Z7133,(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),Z5016⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5189 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1139 7),Z6754,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2177,Z7420,Z2177,Z2177⟩,Z3472⟩,⟨⟨Z436,Z5392,Z436,Z436⟩,⟨Z1396,(R Z6865 u99 99),Z1396,Z1396⟩,⟨(R (R Z2346 u110 110) u125 125),Z7600,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3718⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5612 u32 32) u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1749,Z6993,Z1749,Z1749⟩,Z2674,(R (R Z4459 u32 32) u96 96)⟩,⟨⟨Z942,Z5759,Z942,Z942⟩,⟨(R Z1922 u69 69),Z7188,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u57 Z3030 57),(R (R (R Z5060 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z5238 u32 32) u96 96),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1235,(R Z6786 u99 99),Z1235,Z1235⟩,⟨Z2222,(R Z7477 u116 116),Z2222,Z2222⟩,Z3547⟩,⟨⟨(R Z492 u76 76),(R (R Z5437 u32 32) u96 96),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1447,Z6888,Z1447,Z1447⟩,⟨Z2463,(R Z7739 u116 116),Z2463,Z2463⟩,Z3782⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z5628 u32 32) u96 96),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1773,Z7060,Z1773,Z1773⟩,(R (R Z2741 u54 54) u61 61),(R Z4930 u112 112)⟩,⟨⟨Z980,Z5812,Z980,Z980⟩,⟨(R (R Z1975 u110 110) u118 118),Z7223,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R Z3261 u125 125) u128 128),(R (R (R Z5089 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨Z268,Z5300,Z268,Z268⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z6804 u116 116),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2253,Z7508,Z2253,Z2253⟩,Z3609⟩,⟨⟨(R u12 Z555 12),(R (R Z5515 u32 32) u96 96),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R u94 Z1547 94) u96 96),Z6906,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2560,(R Z7789 u116 116),Z2560,Z2560⟩,Z3824⟩,⟨⟨(R u65 Z843 65),(R (R Z5644 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1828,Z7083,Z1828,Z1828⟩,Z2853,(R (R Z4981 u32 32) u96 96)⟩,⟨⟨Z1041,(R Z5845 u112 112),Z1041,Z1041⟩,⟨Z2052,Z7296,Z2052,Z2052⟩,Z3352,(R (R (R Z5126 u32 32) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5170 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u94 Z1104 94),Z6733,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u121 Z2125 121),(R Z7377 u99 99),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3433⟩,⟨⟨Z387,Z5365,Z387,Z387⟩,⟨Z1369,(R Z6846 u116 116),Z1369,Z1369⟩,⟨Z2310,Z7584,Z2310,Z2310⟩,Z3675⟩,⟨⟨Z632,(R (R Z5598 u32 32) u96 96),Z632,Z632⟩,⟨Z1723,Z6942,Z1723,Z1723⟩,Z2652,(R (R Z4203 u32 32) u96 96)⟩,⟨⟨Z910,(R Z5691 u112 112),Z910,Z910⟩,⟨Z1871,(R Z7143 u116 116),Z1871,Z1871⟩,(R u57 Z2941 57),(R Z5022 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5198,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),(R Z6762 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7435,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3503⟩,⟨⟨(R u12 Z456 12),Z5405,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1403,Z6869,Z1403,Z1403⟩,⟨Z2404,(R Z7625 u116 116),Z2404,Z2404⟩,Z3735⟩,⟨⟨(R u94 Z684 94),(R (R Z5616 u32 32) u96 96),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1754,(R Z7032 u116 116),Z1754,Z1754⟩,Z2678,(R Z4595 u112 112)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5789 u112 112),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1928,Z7194,Z1928,Z1928⟩,Z3071,(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R (R Z5242 u32 32) u96 96),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R u121 Z1265 121),Z6790,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2241 u99 99) u123 123),(R Z7488 u116 116),(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,Z3564⟩,⟨⟨(R u79 Z531 79),Z5462,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6892,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),(R Z7750 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3787⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1790,(R Z7066 u116 116),Z1790,Z1790⟩,Z2764,(R (R Z4939 u32 32) u96 96)⟩,⟨⟨Z984,(R Z5821 u112 112),Z984,Z984⟩,⟨(R u7 Z1986 7),Z7252,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u64 (R u62 Z3275 62) 64),(R Z5113 u84 84)⟩⟩,⟨⟨⟨Z292,Z5308,Z292,Z292⟩,⟨(R u94 Z1315 94),Z6809,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u12 Z2257 12),(R Z7515 u99 99),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3632⟩,⟨⟨(R u12 Z559 12),(R (R Z5519 u32 32) u96 96),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u79 Z1591 79),Z6919,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R Z2584 u58 58),(R (R Z7801 u99 99) u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3835⟩,⟨⟨(R u65 Z851 65),(R (R Z5648 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1833,Z7092,Z1833,Z1833⟩,(R (R Z2875 u87 87) u103 103),(R (R Z4985 u32 32) u96 96)⟩,⟨⟨Z1056,Z5854,Z1056,Z1056⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z7300 u99 99),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,Z3373,(R Z5136 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20133 ok20133)
