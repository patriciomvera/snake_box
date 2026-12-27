import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s22768 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112157702848576) (lf 90117) (lf 90117)) (node (lf 11216124826914795126800) (lf 936825693676011532) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1843297) (lf 3506547)) (node (node (lf 81000834017446539126980612) (lf 9150566961834990714964) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 42336097181763) (lf 7674728321559367811092) (lf 42336097181763) (lf 42336097181763)) (lf 199018786078762) (lf 128652189450304)) (node (node (lf 810733704834072708) (lf 693635708220506120) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 44535388921925) (lf 6789149501329412243482) (lf 44535388921925) (lf 44535388921925)) (lf 3293443) (lf 1035913683047809052)) (node (node (lf 6510092321) (lf 891806189405683720) (lf 6510092321) (lf 6510092321)) (node (lf 14295916739) (lf 7674728331454972461094) (lf 14295916739) (lf 14295916739)) (lf 3391803) (lf 8412634130898297126964))) (node (node (node (lf 1335431) (lf 1117010363385823296) (lf 1335431) (lf 1335431)) (node (lf 1387139475112755220) (lf 5682272796012252938260) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 15772475619) (lf 9060614155)) (node (node (lf 1187975) (lf 1053965465624068192) (lf 1187975) (lf 1187975)) (node (lf 8412670172895966150788) (lf 7231844335302459260950) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1067481769849749676) (lf 1026932874287022156)) (node (node (lf 2214764553) (lf 765694402843820040) (lf 2214764553) (lf 2214764553)) (node (lf 130306155323589) (lf 7453250305681208459296) (lf 130306155323589) (lf 130306155323589)) (lf 3326221) (lf 9150638988642703196188)) (node (node (lf 10773348923200854310916) (lf 1044936275599491080) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14832804037) (lf 7674737340853250474026) (lf 14832804037) (lf 14832804037)) (lf 3260747) (lf 9150566944242804670516))) (node (node (node (lf 4630618117) (lf 1053968763756265536) (lf 4630618117) (lf 4630618117)) (node (lf 8120639541) (lf 7674539170375017906196) (lf 8120639541) (lf 8120639541)) (lf 1099008067021611204) (lf 1008900883591462956)) (node (node (lf 10805715085) (lf 134705744510984) (lf 10805715085) (lf 10805715085)) (node (lf 1035945575395639430) (lf 7674593214670058078230) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1859795) (lf 119856096477274)) (node (node (lf 15944730714125) (lf 87963346403336) (lf 15944730714125) (lf 15944730714125)) (node (lf 5302214727) (lf 7674737335355692335136) (lf 5302214727) (lf 5302214727)) (lf 3440925) (lf 94565516771372)) (node (node (lf 1400875) (lf 5534689831825006821388) (lf 1400875) (lf 1400875)) (node (lf 16711950551) (lf 7674728341350577111096) (lf 16711950551) (lf 16711950551)) (lf 3408215) (lf 126450682822714))) (node (node (node (lf 1140924421) (lf 123152819290184) (lf 1140924421) (lf 1140924421)) (node (lf 1441187618644951072) (lf 6789149498030877360148) (lf 1441187618644951072) (lf 1441187618644951072)) (lf 66527500755045) (lf 1116991672695062580)) (node (node (lf 10403111059) (lf 666609712007053320) (lf 10403111059) (lf 10403111059)) (node (lf 1663051) (lf 7674728322658879438870) (lf 1663051) (lf 1663051)) (lf 2007261) (lf 7822194192156302082076)) (node (node (lf 121506572181645) (lf 111055640756232) (lf 121506572181645) (lf 121506572181645)) (node (lf 101553901283135817486237712) (lf 882806686598234148) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3309867) (lf 1116991671687921716)) (node (node (lf 130303739125901) (lf 6272568601973985820684) (lf 130303739125901) (lf 130303739125901)) (node (lf 14832853205) (lf 909835982688829510) (lf 14832853205) (lf 14832853205)) (lf 3359079) (lf 136347495825466)))) (node (node (node (node (lf 155659) (lf 1008922871206674496) (lf 155659) (lf 155659)) (node (lf 3959857203) (lf 7453250294686092181516) (lf 3959857203) (lf 3959857203)) (lf 15101305041) (lf 3408249)) (node (node (lf 112710479093893) (lf 9150621005030519259220) (lf 112710479093893) (lf 112710479093893)) (node (lf 55531042086981) (lf 8560181044298291658772) (lf 55531042086981) (lf 55531042086981)) (lf 15906726059) (lf 136348770959424)) (node (node (lf 7822230220957683957892) (lf 792714901499052040) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1495239061920104516) (lf 7305739400187512029210) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3514795) (lf 8412634117704157593628)) (node (node (lf 15033704604) (lf 1044928579017981960) (lf 15033704604) (lf 15033704604)) (node (lf 14430134419) (lf 8560199068592405823526) (lf 14430134419) (lf 14430134419)) (lf 3547567) (lf 8265096207105371308084))) (node (node (node (lf 1597579) (lf 1053962166686400576) (lf 1597579) (lf 1597579)) (node (lf 9002857885867424759956) (lf 6493929535256949604372) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 15772442787) (lf 85771235622940)) (node (node (lf 113259362467974) (lf 1117018059967430756) (lf 113259362467974) (lf 113259362467974)) (node (lf 56629748359235) (lf 720658410059857942) (lf 56629748359235) (lf 56629748359235)) (lf 15705358542) (lf 963886877550231636)) (node (node (lf 1261038684136980488) (lf 891795194289242120) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 121509793800333) (lf 7231952427191074488352) (lf 121509793800333) (lf 121509793800333)) (lf 3260687) (lf 918828887084318764)) (node (node (lf 1324114368157466630) (lf 107758448312328) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1761367) (lf 7231952435987167510576) (lf 1761367) (lf 1761367)) (lf 3490125) (lf 8486529193584326639668))) (node (node (node (lf 10000375941) (lf 1117021358502264896) (lf 10000375941) (lf 10000375941)) (node (lf 16711622837) (lf 6789122476433113088020) (lf 16711622837) (lf 16711622837)) (lf 65427854647335) (lf 98965106720820)) (node (node (lf 14027071633) (lf 1103492970118201376) (lf 14027071633) (lf 14027071633)) (node (lf 57729259987013) (lf 7231916392896497319958) (lf 57729259987013) (lf 57729259987013)) (lf 2040053) (lf 1117015861950873696)) (node (node (lf 88521223397525) (lf 882793492458504200) (lf 88521223397525) (lf 88521223397525)) (node (lf 14027448519) (lf 909815091967901728) (lf 14027448519) (lf 14027448519)) (lf 3195173) (lf 918828889500385324)) (node (node (lf 1053936882281627786) (lf 6124985642184786214924) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 16644833494) (lf 891813887597920312) (lf 16644833494) (lf 16644833494)) (lf 3162463) (lf 1026932871938015290))) (node (node (node (lf 106507) (lf 126451354222664) (lf 106507) (lf 106507)) (node (lf 5033746499) (lf 6494019607249497178132) (lf 5033746499) (lf 5033746499)) (lf 66527500755017) (lf 9329049658)) (node (node (lf 14161240211) (lf 76968229961736) (lf 14161240211) (lf 14161240211)) (node (lf 99740291233317385788735498) (lf 7674737329858134196246) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1810621) (lf 8264952078723155656732)) (node (node (lf 8117414157133615939724) (lf 765703198936973320) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 123709085556881) (lf 936857579513495588) (lf 123709085556881) (lf 123709085556881)) (lf 3211569) (lf 963869282075672628)) (node (node (lf 1062952877965025450) (lf 7453160222693544607756) (lf 1062952877965025450) (lf 1062952877965025450)) (lf 15101305037) (lf 3391851) (lf 119852807815232)))) (node (node (node (node (lf 548899) (lf 116555749425216) (lf 548899) (lf 548899)) (node (lf 1466531) (lf 7305739392490930634764) (lf 1466531) (lf 1466531)) (lf 1859683) (lf 3539321)) (node (node (lf 7526974222789667537028) (lf 8412724223781565628506) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 125908377247941) (lf 8560226080294565445652) (lf 125908377247941) (lf 125908377247941)) (lf 15772246187) (lf 123154362794056)) (node (node (lf 14429642899) (lf 909808493555515400) (lf 14429642899) (lf 14429642899)) (node (lf 121510062301387) (lf 8560181047596826542106) (lf 121510062301387) (lf 121510062301387)) (lf 3260681) (lf 9150539909450900865052)) (node (node (lf 2886000675) (lf 909823886718533640) (lf 2886000675) (lf 2886000675)) (node (lf 1744981) (lf 7231952432688632627242) (lf 1744981) (lf 1744981)) (lf 3260743) (lf 9150539922645040398388))) (node (node (node (lf 7158066364012550996100) (lf 1035951066443415616) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1515687) (lf 7453160227091591118868) (lf 1515687) (lf 1515687)) (lf 1603338648727339076) (lf 1008892087498440732)) (node (node (lf 3288473613) (lf 134700240912392) (lf 3288473613) (lf 3288473613)) (node (lf 98530627489893313900199942) (lf 882787994900398102) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 974947) (lf 1117009264881107028)) (node (node (lf 120407060603027) (lf 1044917583901540360) (lf 120407060603027) (lf 120407060603027)) (node (lf 8707800064226900869260) (lf 828750298675085344) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3227927) (lf 918828887084367916)) (node (node (lf 15503515811) (lf 108857959956488) (lf 15503515811) (lf 15503515811)) (node (lf 12618104422856248672278) (lf 7305793455477668479024) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3342673) (lf 9150620987438333214772))) (node (node (node (lf 1105927) (lf 116555749425224) (lf 1105927) (lf 1105927)) (node (lf 172627285393434) (lf 7674566191972782178324) (lf 172627285393434) (lf 172627285393434)) (lf 15638257863) (lf 954862086377865268)) (node (node (lf 1812111379) (lf 1103490772705525816) (lf 1812111379) (lf 1812111379)) (node (lf 57729259986953) (lf 7231952421693516349462) (lf 57729259986953) (lf 57729259986953)) (lf 8121147495) (lf 126452897808486)) (node (node (lf 103914386186389) (lf 87967238717448) (lf 103914386186389) (lf 103914386186389)) (node (lf 1695943) (lf 909818389160312868) (lf 1695943) (lf 1695943)) (lf 3211559) (lf 9150539918246993887276)) (node (node (lf 26941055131685) (lf 7231790286609372577804) (lf 26941055131685) (lf 26941055131685)) (node (lf 1558297154224275482) (lf 936849883871707192) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3342687) (lf 1008926169741606970))) (node (node (node (lf 1155211) (lf 136347495825480) (lf 1155211) (lf 1155211)) (node (lf 15235326147) (lf 7674638249566820237332) (lf 15235326147) (lf 15235326147)) (lf 66528037642313) (lf 112159246352448)) (node (node (lf 5704491029) (lf 828739301008310280) (lf 5704491029) (lf 5704491029)) (node (lf 129206375243971) (lf 909809594409762838) (lf 129206375243971) (lf 129206375243971)) (lf 991297) (lf 85766202408988)) (node (node (lf 2214846487) (lf 891803990382395400) (lf 2214846487) (lf 2214846487)) (node (lf 123159329751184) (lf 7453277330577507614758) (lf 123159329751184) (lf 123159329751184)) (lf 3424565) (lf 1035926877187342388)) (node (node (lf 1062952877965025420) (lf 6493947545257412608012) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 14832738461) (lf 3285391) (lf 128649974579264)))) (node (node (node (node (lf 1204357) (lf 1026938369496236096) (lf 1204357) (lf 1204357)) (node (lf 31339638464533) (lf 7453376395475658784780) (lf 31339638464533) (lf 31339638464533)) (lf 15504023779) (lf 3383707)) (node (node (lf 385055) (lf 9150612001129799385178) (lf 385055) (lf 385055)) (node (lf 1026937276964839618) (lf 720658406167543830) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 15906726061) (lf 136348770959432)) (node (node (lf 3825393685) (lf 693636807732150280) (lf 3825393685) (lf 3825393685)) (node (lf 130305886871749) (lf 7231871362397781671968) (lf 130305886871749) (lf 130305886871749)) (lf 3195149) (lf 9150593952646429409308)) (node (node (lf 55528894275619) (lf 891813885987192840) (lf 55528894275619) (lf 55528894275619)) (node (lf 186922681532436) (lf 7305793452179133595690) (lf 186922681532436) (lf 186922681532436)) (lf 3457353) (lf 9150548929844295155764))) (node (node (node (lf 2483101701) (lf 1035953265466703936) (lf 2483101701) (lf 2483101701)) (node (lf 1368215) (lf 6789095454835348815892) (lf 1368215) (lf 1368215)) (lf 130307766132933) (lf 1116978478823964700)) (node (node (lf 5435957257) (lf 134702522892296) (lf 5435957257) (lf 5435957257)) (node (lf 127008023044291) (lf 6789149499130388987926) (lf 127008023044291) (lf 127008023044291)) (lf 679987) (lf 117656804786262)) (node (node (lf 119857170497674) (lf 891797393312530440) (lf 119857170497674) (lf 119857170497674)) (node (lf 1695823) (lf 7674728328156437577760) (lf 1695823) (lf 1695823)) (lf 3195163) (lf 1035922479140831276)) (node (node (lf 127555698294950) (lf 1044946171204288520) (lf 127555698294950) (lf 127555698294950)) (node (lf 14430036119) (lf 7674755358550294872112) (lf 14430036119) (lf 14430036119)) (lf 3473749) (lf 116553870213178))) (node (node (node (lf 581639) (lf 1008926169741606984) (lf 581639) (lf 581639)) (node (lf 12684992669) (lf 792714901499183124) (lf 12684992669) (lf 12684992669)) (lf 15503777959) (lf 1026919680415924276)) (node (node (lf 10134659219) (lf 1103496271203270726) (lf 10134659219) (lf 10134659219)) (node (lf 57729796874249) (lf 828744801116946454) (lf 57729796874249) (lf 57729796874249)) (lf 1693419988264484920) (lf 136348502524016)) (node (node (lf 121506840682645) (lf 96760244764680) (lf 121506840682645) (lf 121506840682645)) (node (lf 62127843418185) (lf 936842186350477348) (lf 62127843418185) (lf 62127843418185)) (lf 3326247) (lf 1026915280557473836)) (node (node (lf 1351106279510458404) (lf 666609716973174796) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 120960977551514) (lf 8560181070686570725444) (lf 120960977551514) (lf 120960977551514)) (lf 3424613) (lf 1117015860944044090))) (node (node (node (lf 1155085) (lf 1026932872743518284) (lf 1155085) (lf 1155085)) (node (lf 14161633475) (lf 7674674278363839266836) (lf 14161633475) (lf 14161633475)) (lf 16712016101) (lf 119856096297024)) (node (node (lf 117110136283283) (lf 936825693675814920) (lf 117110136283283) (lf 117110136283283)) (node (lf 8634004080183119200394) (lf 7453205266386399789082) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3162371) (lf 85766739329052)) (node (node (lf 6375596055) (lf 1044926379994693640) (lf 6375596055) (lf 6375596055)) (node (lf 6107603027) (lf 7674674288259443916838) (lf 6107603027) (lf 6107603027)) (lf 3178809) (lf 1035926877187407924)) (node (node (lf 1450033) (lf 7305631306099873546252) (lf 1450033) (lf 1450033)) (lf 105784551419033653416149022) (lf 3359091) (lf 963882476215304256))))) (node (node (node (node (node (lf 155653) (lf 1117004865827602496) (lf 155653) (lf 155653)) (node (lf 11879686289) (lf 6789149493632830849036) (lf 11879686289) (lf 11879686289)) (lf 6510338129) (lf 3539315)) (node (node (lf 95118293082253) (lf 1008922872280514644) (lf 95118293082253) (lf 95118293082253)) (node (lf 46734412161093) (lf 7453376399873705295892) (lf 46734412161093) (lf 46734412161093)) (lf 1630361895557480490) (lf 9060614208)) (node (node (lf 954848892909928580) (lf 720657306387382280) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 44535388921869) (lf 7453250302382673575962) (lf 44535388921869) (lf 44535388921869)) (lf 3318163) (lf 85769423683612)) (node (node (lf 123705863938193) (lf 909820588183601160) (lf 123705863938193) (lf 123705863938193)) (node (lf 14295916691) (lf 7453376409769309945894) (lf 14295916691) (lf 14295916691)) (lf 3522875) (lf 8486421107193269551156))) (node (node (node (lf 1597575) (lf 1008926169741606976) (lf 1597575) (lf 1597575)) (node (lf 103915996995733) (lf 5903633724897170210836) (lf 103915996995733) (lf 103915996995733)) (lf 15504007363) (lf 136348502523915)) (node (node (lf 1695889) (lf 1117015860944175200) (lf 1695889) (lf 1695889)) (node (lf 1026937276964839556) (lf 7305631311597431685142) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1925351) (lf 1035940073541779532)) (node (node (lf 3825475605) (lf 792716001010696200) (lf 3825475605) (lf 3825475605)) (node (lf 114912724033677) (lf 7231916398394055458848) (lf 114912724033677) (lf 114912724033677)) (lf 3162383) (lf 1116978477548830748)) (node (node (lf 10773348927599370608644) (lf 891820483057057800) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 14832803989) (lf 7674755355251759988778) (lf 14832803989) (lf 14832803989)) (lf 3342667) (lf 8486511179185817124916))) (node (node (node (lf 2483200005) (lf 126451354222656) (lf 2483200005) (lf 2483200005)) (node (lf 8120705081) (lf 720657306655916052) (lf 8120705081) (lf 8120705081)) (lf 1892455) (lf 1026915282100977708)) (node (node (lf 11879456909) (lf 1103463281961631756) (lf 11879456909) (lf 11879456909)) (node (lf 1035945575865442438) (lf 6494019608349008805910) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1859763) (lf 1117012563684425818)) (node (node (lf 18143888187405) (lf 747685501624123400) (lf 18143888187405) (lf 18143888187405)) (node (lf 6375989323) (lf 891800693458386976) (lf 6375989323) (lf 6375989323)) (lf 3490077) (lf 7822338316140471222316)) (node (node (lf 58827831877675) (lf 5682263784414951669772) (lf 58827831877675) (lf 58827831877675)) (node (lf 16711950549) (lf 882806688343162936) (lf 16711950549) (lf 16711950549)) (lf 3490135) (lf 7516717114))) (node (node (node (lf 4899020805) (lf 1035953265466703944) (lf 4899020805) (lf 4899020805)) (node (lf 1597507) (lf 7305658332095684329492) (lf 1597507) (lf 1597507)) (lf 57731273498697) (lf 1116991672963498036)) (node (node (lf 12013723795) (lf 675616911396012040) (lf 12013723795) (lf 12013723795)) (node (lf 58829979623499) (lf 882787996645490710) (lf 58829979623499) (lf 58829979623499)) (lf 2007229) (lf 774704905331245084)) (node (node (lf 6936696433977169445004) (lf 114354578292744) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 101553901350691461298487312) (lf 891813885987192868) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3375405) (lf 98960878862388)) (node (node (lf 103915728511117) (lf 6493929530858903093260) (lf 103915728511117) (lf 103915728511117)) (node (lf 14832853197) (lf 936857580453101638) (lf 14832853197) (lf 14832853197)) (lf 3408231) (lf 112155286896704)))) (node (node (node (node (lf 286731) (lf 1026937269984591936) (lf 286731) (lf 286731)) (node (lf 1482931) (lf 6789194529629104635916) (lf 1482931) (lf 1482931)) (lf 15101304993) (lf 3449251)) (node (node (lf 112711552835717) (lf 1117009263874408532) (lf 112711552835717) (lf 112711552835717)) (node (lf 117111747289283) (lf 7674755343157132083220) (lf 117111747289283) (lf 117111747289283)) (lf 130307900137643) (lf 112159246352456)) (node (node (lf 954862087519248516) (lf 828743699054886920) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1495239061920104460) (lf 7453313352777456877594) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3178761) (lf 8265096193911231774748)) (node (node (lf 15033704592) (lf 828759092217905160) (lf 15033704592) (lf 15033704592)) (node (lf 14698569923) (lf 6789194546121779052586) (lf 14698569923) (lf 14698569923)) (lf 3162439) (lf 8412670159695316156468))) (node (node (node (lf 1335443) (lf 119854284357696) (lf 1335443) (lf 1335443)) (node (lf 1098979476296319124) (lf 6789077440436839301140) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 8634112179769926238370) (lf 954848891969896476)) (node (node (lf 1187857) (lf 1117019159479058534) (lf 1187857) (lf 1187857)) (node (lf 56630151028807) (lf 8560009908611962896406) (lf 56630151028807) (lf 56630151028807)) (lf 7584161873) (lf 1026937272333533268)) (node (node (lf 1269787) (lf 909809593067159560) (lf 1269787) (lf 1269787)) (node (lf 130305886822541) (lf 7305739403486046912544) (lf 130305886822541) (lf 130305886822541)) (lf 3293455) (lf 94565516656684)) (node (node (lf 1324114368627269638) (lf 1044942872669356040) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 52232641470535) (lf 7305739412282139934768) (lf 52232641470535) (lf 52232641470535)) (lf 3178833) (lf 1026919678603984948))) (node (node (node (lf 13221601413) (lf 136347495825472) (lf 13221601413) (lf 13221601413)) (node (lf 2039993) (lf 7231844334202947633172) (lf 2039993) (lf 2039993)) (lf 13208400238713586335814) (lf 98965375156276)) (node (node (lf 14027202705) (lf 1103483074916057126) (lf 14027202705) (lf 14027202705)) (node (lf 40136939708425) (lf 7305703369191469744150) (lf 40136939708425) (lf 40136939708425)) (lf 2007269) (lf 1117015862219309152)) (node (node (lf 88521223397517) (lf 891800691847462920) (lf 88521223397517) (lf 88521223397517)) (node (lf 1712335) (lf 8560199065293870940192) (lf 1712335) (lf 1712335)) (lf 3227941) (lf 8265096202707324796972)) (node (node (lf 128654404575370) (lf 6272559594774731063308) (lf 128654404575370) (lf 128654404575370)) (node (lf 16644833492) (lf 8560181064089500958776) (lf 16644833492) (lf 16644833492)) (lf 3244383) (lf 1008922871206674490))) (node (node (node (lf 221195) (lf 1117019159478976584) (lf 221195) (lf 221195)) (node (lf 13356277955) (lf 7453250299084138692628) (lf 13356277955) (lf 13356277955)) (lf 66528037642341) (lf 136348770959418)) (node (node (lf 7748434236364146507923) (lf 747674506507681800) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 120410416455883) (lf 891795195900248086) (lf 120410416455883) (lf 120410416455883)) (lf 134156258083004) (lf 8412526031313100505116)) (node (node (lf 8117414155484147122316) (lf 792724797103849480) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 123159329751244) (lf 6789167522324991524902) (lf 123159329751244) (lf 123159329751244)) (lf 3309873) (lf 981883680853590068)) (node (node (lf 1062946280693907596) (lf 7674521151578461880332) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 15101304989) (lf 3441003) (lf 123151745351744)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117009263874179136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466515) (lf 7453313345080875483148) (lf 1466515) (lf 1466515)) (lf 6913040483) (lf 3187075)) (node (node (lf 7527046280383705464964) (lf 1008926170815397978) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 117111747289221) (lf 5903651740395191353366) (lf 117111747289221) (lf 117111747289221)) (lf 1062978719843958954) (lf 125353386082376)) (node (node (lf 117657878806662) (lf 936830091722391560) (lf 117657878806662) (lf 117657878806662)) (node (lf 130306155323595) (lf 7674755346455666966554) (lf 130306155323595) (lf 130306155323595)) (lf 3293449) (lf 963856089681149980)) (node (node (lf 11476983971) (lf 936845484885409800) (lf 11476983971) (lf 11476983971)) (node (lf 186922681647172) (lf 7305739408983605051434) (lf 186922681647172) (lf 186922681647172)) (lf 3293511) (lf 8265105214304626065460))) (node (node (node (lf 1089541) (lf 1053965465221333056) (lf 1089541) (lf 1089541)) (node (lf 1515671) (lf 7674521155976508391444) (lf 1515671) (lf 1515671)) (lf 1603338648727339044) (lf 1035913685262712860)) (node (node (lf 5435957261) (lf 134700912082952) (lf 5435957261) (lf 5435957261)) (node (lf 98531217785703672605851654) (lf 891795194289356822) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 974899) (lf 981902375571374166)) (node (node (lf 85772310036618) (lf 720660604922314760) (lf 85772310036618) (lf 85772310036618)) (node (lf 8707854109071898132620) (lf 8560118000500578123808) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3277079) (lf 954857684640202796)) (node (node (lf 15637815463) (lf 1044943972181000200) (lf 15637815463) (lf 15637815463)) (node (lf 12618104419007622332438) (lf 7674728336952530599984) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3375445) (lf 1053941276368257076))) (node (node (node (lf 73735) (lf 1117009263874179144) (lf 73735) (lf 73735)) (node (lf 1414162721943142426) (lf 720657310548230164) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 15638257831) (lf 963869285364187188)) (node (node (lf 5570207763) (lf 1103496270263746616) (lf 5570207763) (lf 5570207763)) (node (lf 57729796874309) (lf 7305739397988488773654) (lf 57729796874309) (lf 57729796874309)) (lf 8121147479) (lf 126453166243942)) (node (node (lf 103914386186381) (lf 1044923081459761160) (lf 103914386186381) (lf 103914386186381)) (node (lf 1712209) (lf 828755793682972708) (lf 1712209) (lf 1712209)) (lf 3227943) (lf 981879284283686956)) (node (node (lf 26941055131661) (lf 7305577262904345001996) (lf 26941055131661) (lf 26941055131661)) (node (lf 1558295504352788506) (lf 8560226100085774745656) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3514795) (lf 119854284357690))) (node (node (node (lf 1269899) (lf 8412670172889455689804) (lf 1269899) (lf 1269899)) (node (lf 13624729795) (lf 7231952420594004721684) (lf 13624729795) (lf 13624729795)) (lf 136904835916005) (lf 112159514787904)) (node (node (lf 5704687637) (lf 882782497342062600) (lf 5704687637) (lf 5704687637)) (node (lf 129207314784459) (lf 8560199059796312801302) (lf 129207314784459) (lf 129207314784459)) (lf 925793) (lf 1008892084880883740)) (node (node (lf 6375612447) (lf 909818389160312840) (lf 6375612447) (lf 6375612447)) (node (lf 123159329734800) (lf 7231952430489609371686) (lf 123159329734800) (lf 123159329734800)) (lf 3473717) (lf 1053941275965259828)) (node (node (lf 3288719403) (lf 6789095450437302304780) (lf 3288719403) (lf 3288719403)) (lf 8265136760400524181660) (lf 3408241) (lf 7516782656)))) (node (node (node (node (lf 1335429) (lf 1035945568885194816) (lf 1335429) (lf 1335429)) (node (lf 1387139475112869924) (lf 7674737324360576057356) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 15772459235) (lf 94567060045835)) (node (node (lf 647215) (lf 9150621008329054142554) (lf 647215) (lf 647215)) (node (lf 954875284410613892) (lf 6125039690877872898070) (lf 954875284410613892) (lf 954875284410613892)) (lf 15906676941) (lf 954875280248963148)) (node (node (lf 2214780937) (lf 720658405899026440) (lf 2214780937) (lf 2214780937)) (node (lf 112713566560397) (lf 7305658338692754096160) (lf 112713566560397) (lf 112713566560397)) (lf 3244301) (lf 1026906484464451612)) (node (node (lf 55528894341157) (lf 909828284765110280) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295916741) (lf 7453367404769078444074) (lf 14295916741) (lf 14295916741)) (lf 3490121) (lf 8265123228703135580212))) (node (node (node (lf 4630585349) (lf 1053967664244621376) (lf 4630585349) (lf 4630585349)) (node (lf 101167016493206) (lf 7231817312605183361044) (lf 101167016493206) (lf 101167016493206)) (lf 1099008067021611234) (lf 94567328645164)) (node (node (lf 3288604689) (lf 134703462531080) (lf 3288604689) (lf 3288604689)) (node (lf 127008023109831) (lf 7231871356900223533078) (lf 127008023109831) (lf 127008023109831)) (lf 1666396739890462770) (lf 117657073221718)) (node (node (lf 1286173) (lf 909811792090447880) (lf 1286173) (lf 1286173)) (node (lf 5436465227) (lf 882793494203629600) (lf 5436465227) (lf 5436465227)) (lf 3244315) (lf 1053936877918748716)) (node (node (lf 15570698406) (lf 114355518177288) (lf 15570698406) (lf 15570698406)) (node (lf 118211594469526) (lf 909823888060923952) (lf 118211594469526) (lf 118211594469526)) (lf 3490133) (lf 119852807749690))) (node (node (node (lf 1237127) (lf 1035947767908483144) (lf 1237127) (lf 1237127)) (node (lf 103915929829532) (lf 891794094777729044) (lf 103915929829532) (lf 103915929829532)) (lf 1044962122311188646) (lf 1035926879402246196)) (node (node (lf 10403094675) (lf 1103509465343000646) (lf 10403094675) (lf 10403094675)) (node (lf 12101532530700077023300) (lf 8560117995003019984918) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 16712016057) (lf 136348770959472)) (node (node (lf 103914654638221) (lf 101158828146696) (lf 103914654638221) (lf 103914654638221)) (node (lf 62128917192777) (lf 828759092217905188) (lf 62128917192777) (lf 62128917192777)) (lf 3162411) (lf 1116987273641852972)) (node (node (lf 1351104630041640972) (lf 8559955859918876213260) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 990912328639266970) (lf 936856480941473860) (lf 990912328639266970) (lf 990912328639266970)) (lf 3457381) (lf 125351842578490))) (node (node (node (lf 42334217805837) (lf 1117004865827897420) (lf 42334217805837) (lf 42334217805837)) (node (lf 15235375299) (lf 828743701605318676) (lf 15235375299) (lf 15235375299)) (lf 136355080093924) (lf 123154362794048)) (node (node (lf 117108525670533) (lf 76972122275848) (lf 117108525670533) (lf 117108525670533)) (node (lf 8634058124478226456714) (lf 765696601867190298) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3187075) (lf 954848888547180572)) (node (node (lf 1318945) (lf 792726996127137800) (lf 1318945) (lf 1318945)) (node (lf 6107619411) (lf 828753597209968678) (lf 6107619411) (lf 6107619411)) (lf 3211577) (lf 98963563282484)) (node (node (lf 62126769446957) (lf 7453205258689818394636) (lf 62126769446957) (lf 62126769446957)) (lf 12913153249393756454942) (lf 3391859) (lf 1008918473160097856))))) (node (node (node (node (node (lf 286725) (lf 963886874261880896) (lf 286725) (lf 286725)) (node (lf 11879678096) (lf 7453232280287582666764) (lf 11879678096) (lf 11879678096)) (lf 53332689952801) (lf 3252619)) (node (node (lf 112710479126669) (lf 1026937270790029396) (lf 112710479126669) (lf 112710479126669)) (node (lf 55530505183301) (lf 7674737328758622568468) (lf 55530505183301) (lf 55530505183301)) (lf 15906726115) (lf 9329049664)) (node (node (lf 954862087519248530) (lf 81366276538376) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 42336231399437) (lf 7453277323980437848090) (lf 42336231399437) (lf 42336231399437)) (lf 3350935) (lf 1116978477548437532)) (node (node (lf 10805805200) (lf 936842186350477320) (lf 10805805200) (lf 10805805200)) (node (lf 14698602707) (lf 7674737338654227218470) (lf 14698602707) (lf 14698602707)) (lf 3350935) (lf 918833287546896436))) (node (node (node (lf 1204363) (lf 1026940568519524416) (lf 1204363) (lf 1204363)) (node (lf 103916265447573) (lf 675621310382129172) (lf 103916265447573) (lf 103916265447573)) (lf 15504007331) (lf 810733703893778460)) (node (node (lf 1695883) (lf 1035953266137808996) (lf 1695883) (lf 1695883)) (node (lf 1630279) (lf 7453205264187376533526) (lf 1630279) (lf 1630279)) (lf 1925327) (lf 112159246647372)) (node (node (lf 3825377289) (lf 828744798566531080) (lf 3825377289) (lf 3825377289)) (node (lf 121510062301325) (lf 7305703374689027883040) (lf 121510062301325) (lf 121510062301325)) (lf 3211535) (lf 7822230229749414133804)) (node (node (lf 1324083581831888902) (lf 909834881834975240) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 14295802005) (lf 909820589526040618) (lf 14295802005) (lf 14295802005)) (lf 3391821) (lf 1008905280094470196))) (node (node (node (lf 4630683653) (lf 1117019159478976576) (lf 4630683653) (lf 4630683653)) (node (lf 1405189058732695604) (lf 6125039689778361270292) (lf 1405189058732695604) (lf 1405189058732695604)) (lf 57731273252903) (lf 1116987274648551468)) (node (node (lf 14026940557) (lf 1103492969447112726) (lf 14026940557) (lf 14026940557)) (node (lf 8486466157489704943750) (lf 7305676347593705472022) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1728691) (lf 123154362925152)) (node (node (lf 1279039888305635348) (lf 792721498568917000) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 6375989319) (lf 8560181050895361425440) (lf 6375989319) (lf 6375989319)) (lf 3522845) (lf 8043699245025388494892)) (node (node (lf 90068884478223274941366282) (lf 5903624713299868942348) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15034138836) (lf 7453376419664914595896) (lf 15034138836) (lf 15034138836)) (lf 3359067) (lf 136347495432250))) (node (node (node (lf 4899086345) (lf 125351842578504) (lf 4899086345) (lf 4899086345)) (node (lf 4765294659) (lf 7453232284685629177876) (lf 4765294659) (lf 4765294659)) (lf 66528037642343) (lf 9328656442)) (node (node (lf 14161207443) (lf 693631310173929480) (lf 14161207443) (lf 14161207443)) (node (lf 99739700883462732043010058) (lf 8560172038198548529174) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1941725) (lf 9150359765465805717532)) (node (node (lf 8117288054694580748428) (lf 6308528136) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 101553901350691461298454544) (lf 909828284765110308) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3522861) (lf 918833285130879028)) (node (node (lf 130304007577741) (lf 7231799293808627335180) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832853149) (lf 8560226107782356140102) (lf 14832853149) (lf 14832853149)) (lf 3457383) (lf 116553870278720)))) (node (node (node (node (lf 548875) (lf 1035944469373550656) (lf 548875) (lf 548875)) (node (lf 12148170915) (lf 7453277316283856453644) (lf 12148170915) (lf 12148170915)) (lf 15101206689) (lf 3473785)) (node (node (lf 112711552966797) (lf 1035945569556414550) (lf 112711552966797) (lf 112711552966797)) (node (lf 125907840311491) (lf 909808494898135060) (lf 125907840311491) (lf 125907840311491)) (lf 15772442827) (lf 112159514787912)) (node (node (lf 5838725143) (lf 882786895388639240) (lf 5838725143) (lf 5838725143)) (node (lf 1495239061920055308) (lf 7674674281662374150170) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3211529) (lf 8412670146501176623132)) (node (node (lf 2617548835) (lf 882802288551657480) (lf 2617548835) (lf 2617548835)) (node (lf 14698569875) (lf 7305703380186586021930) (lf 14698569875) (lf 14698569875)) (lf 3211591) (lf 8486457135990288580660))) (node (node (node (lf 1597587) (lf 1117012562409111616) (lf 1597587) (lf 1597587)) (node (lf 1098981675319574676) (lf 7231799298206673846292) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1876069) (lf 954848892238331932)) (node (node (lf 1140957193) (lf 1117021358502314090) (lf 1140957193) (lf 1140957193)) (node (lf 56630687899719) (lf 765694402843934742) (lf 56630687899719) (lf 56630687899719)) (lf 62129454063665) (lf 1035944471588290644)) (node (node (lf 50031738724379) (lf 936831191234035720) (lf 50031738724379) (lf 50031738724379)) (node (lf 8707854109071898132676) (lf 7453313356075991760928) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3326223) (lf 1116987273641410604)) (node (node (lf 1368227) (lf 909835981346619400) (lf 1368227) (lf 1368227)) (node (lf 52232641372183) (lf 7453313364872084783152) (lf 52232641372183) (lf 52232641372183)) (lf 3211601) (lf 9150611980239078457396))) (node (node (node (lf 13221666949) (lf 112157702848584) (lf 13221666949) (lf 13221666949)) (node (lf 16711622837) (lf 7305631310497920057364) (lf 16711622837) (lf 16711622837)) (lf 15638257891) (lf 98965106786356)) (node (node (lf 1204243) (lf 1103492970520854566) (lf 1204243) (lf 1204243)) (node (lf 57729796874311) (lf 7453277321781414592534) (lf 57729796874311) (lf 57729796874311)) (lf 2007253) (lf 1035953267681312868)) (node (node (lf 103914654638235) (lf 909815090625380360) (lf 103914654638235) (lf 103914654638235)) (node (lf 13893198023) (lf 8560226086891635212320) (lf 13893198023) (lf 13893198023)) (lf 3309861) (lf 8412670155297269645356)) (node (node (lf 128654337392778) (lf 6493920523659648335884) (lf 128654337392778) (lf 128654337392778)) (node (lf 1794139) (lf 7674755362948341383224) (lf 1794139) (lf 1794139)) (lf 3277151) (lf 116555749425210))) (node (node (node (lf 352267) (lf 128650377510984) (lf 352267) (lf 352267)) (node (lf 13624713411) (lf 7305703368091958116372) (lf 13624713411) (lf 13624713411)) (lf 62129454227529) (lf 9060286528)) (node (node (lf 1220629) (lf 765688905285599240) (lf 1220629) (lf 1220629)) (node (lf 129206509478091) (lf 8560181045397803286550) (lf 129206509478091) (lf 129206509478091)) (lf 991345) (lf 810733702350274588)) (node (node (lf 8117414157133615890572) (lf 828753594659684360) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1008921229322190992) (lf 7453250308979743342630) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3375413) (lf 1008905279020466228)) (node (node (lf 8707709976289488486540) (lf 693631310845132812) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14832804045) (lf 3457387) (lf 125351037042752)))) (node (node (node (node (lf 1106053) (lf 981902372551442496) (lf 1106053) (lf 1106053)) (node (lf 1482805) (lf 7674674273965792755724) (lf 1482805) (lf 1482805)) (lf 7181475939) (lf 3219847)) (node (node (lf 7527046286980775231620) (lf 9150593986731289870426) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 125907840311429) (lf 7231817313704694988822) (lf 125907840311429) (lf 125907840311429)) (lf 15906726117) (lf 9060614216)) (node (node (lf 2214780949) (lf 81370168852488) (lf 2214780949) (lf 2214780949)) (node (lf 114912724082829) (lf 909815090625413152) (lf 114912724082829) (lf 114912724082829)) (lf 3326217) (lf 8265123215508996046876)) (node (node (lf 12013887651) (lf 96763331870728) (lf 12013887651) (lf 12013887651)) (node (lf 186922681647124) (lf 7453313361573549899818) (lf 186922681647124) (lf 186922681647124)) (lf 3342663) (lf 8412679166894570913844))) (node (node (node (lf 872488965) (lf 123152819290176) (lf 872488965) (lf 872488965)) (node (lf 1466535) (lf 675621314274443284) (lf 1466535) (lf 1466535)) (lf 1603338648727093284) (lf 85770967580700)) (node (node (lf 2214731785) (lf 134701314785288) (lf 2214731785) (lf 2214731785)) (node (lf 98531217821735768226848774) (lf 909809593067274262) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 811091) (lf 1026938371845161046)) (node (node (lf 119857237680266) (lf 828746997589819400) (lf 119857237680266) (lf 119857237680266)) (node (lf 8707854107422429315212) (lf 7305793446681575456800) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3490073) (lf 981879282807078956)) (node (node (lf 15637881009) (lf 936859778536783880) (lf 15637881009) (lf 15637881009)) (node (lf 14430134471) (lf 7453376415266868084784) (lf 14430134471) (lf 14430134471)) (lf 3391829) (lf 1116991671688364084))) (node (node (node (lf 188423) (lf 981902372551442504) (lf 188423) (lf 188423)) (node (lf 12685058221) (lf 8560009907512451268628) (lf 12685058221) (lf 12685058221)) (lf 15504007367) (lf 1008905281637974068)) (node (node (lf 1812127763) (lf 1103490773510832196) (lf 1812127763) (lf 1812127763)) (node (lf 44535120437257) (lf 7453313350578433622038) (lf 44535120437257) (lf 44535120437257)) (lf 7986798679) (lf 1117019160485757030)) (node (node (lf 88521223348365) (lf 91262015537160) (lf 88521223348365) (lf 88521223348365)) (node (lf 62127843434569) (lf 891806189405683748) (lf 62127843434569) (lf 62127843434569)) (lf 3260711) (lf 8412724198492798189612)) (node (node (lf 24741897609229) (lf 7453151215494289850380) (lf 24741897609229) (lf 24741897609229)) (node (lf 120960977617098) (lf 7674737355146901635140) (lf 120960977617098) (lf 120960977617098)) (lf 3375461) (lf 1117012562409111610))) (node (node (node (lf 1400971) (lf 954875278705459276) (lf 1400971) (lf 1400971)) (node (lf 14161600707) (lf 7305739396888977145876) (lf 14161600707) (lf 14161600707)) (lf 15638257893) (lf 116557292929088)) (node (node (lf 46732801187861) (lf 891789696731021320) (lf 46732801187861) (lf 46732801187861)) (node (lf 129207314768067) (lf 8560226081394077073430) (lf 129207314768067) (lf 129207314768067)) (lf 925761) (lf 85769423634460)) (node (node (lf 2080595991) (lf 936839987327189000) (lf 2080595991) (lf 2080595991)) (node (lf 1728595) (lf 7305739406784581795878) (lf 1728595) (lf 1728595)) (lf 3506485) (lf 98963563216948)) (node (node (lf 3288719399) (lf 7453178237092054122508) (lf 3288719399) (lf 3288719399)) (lf 53332690034775) (lf 3457393) (lf 136347495497792)))) (node (node (node (node (lf 1597573) (lf 1053959967663112256) (lf 1597573) (lf 1597573)) (node (lf 1387139475112869908) (lf 7674755338759085572108) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 15369789635) (lf 112159246352395)) (node (node (lf 81605370723245044590002182) (lf 1117012562409291866) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1026932878448541828) (lf 6493974572352735019030) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 15906676909) (lf 963882479503720524)) (node (node (lf 3825475607) (lf 82465788182536) (lf 3825475607) (lf 3825475607)) (node (lf 121509793849485) (lf 7453232291282698944544) (lf 121509793849485) (lf 121509793849485)) (lf 3260685) (lf 9150611967044938924060)) (node (node (lf 10773132750418740527108) (lf 936849882931986440) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14295916693) (lf 7674728333653995716650) (lf 14295916693) (lf 14295916693)) (lf 3162443) (lf 8486484157588052852788))) (node (node (node (lf 1409392645) (lf 125351842578496) (lf 1409392645) (lf 1409392645)) (node (lf 1515577) (lf 7305604288900155785236) (lf 1515577) (lf 1515577)) (lf 1099005867797004484) (lf 954857688062918700)) (node (node (lf 5436088337) (lf 134703730999304) (lf 5436088337) (lf 5436088337)) (node (lf 963883583311200390) (lf 7305658333195195957270) (lf 963883583311200390) (lf 963883583311200390)) (lf 2007267) (lf 1117010364392734806)) (node (node (lf 18143888236565) (lf 936833390257324040) (lf 18143888236565) (lf 18143888236565)) (node (lf 5436465223) (lf 8560172043696106668064) (lf 5436465223) (lf 5436465223)) (lf 3277083) (lf 94565516705836)) (node (node (lf 15570763942) (lf 1044949469739221000) (lf 15570763942) (lf 15570763942)) (node (lf 15101255893) (lf 7305793459875714990136) (lf 15101255893) (lf 15101255893)) (lf 3539285) (lf 123151745286202))) (node (node (node (lf 1368199) (lf 119854284357704) (lf 1368199) (lf 1368199)) (node (lf 35737953509409) (lf 909808493555646484) (lf 35737953509409) (lf 35737953509409)) (lf 1908841) (lf 98965107114036)) (node (node (lf 12013707411) (lf 1103496271471706186) (lf 12013707411) (lf 12013707411)) (node (lf 12101532530700077023240) (lf 7305793441184017317910) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 136905574121656) (lf 6641602571436743295004)) (node (node (lf 121506840682637) (lf 107756703219720) (lf 121506840682637) (lf 121506840682637)) (node (lf 62127843385361) (lf 909823886718533668) (lf 62127843385361) (lf 62127843385361)) (lf 3195179) (lf 98960341942324)) (node (node (lf 103915728511147) (lf 5903633720499123699724) (lf 103915728511147) (lf 103915728511147)) (node (lf 120410617757850) (lf 8560226106682844512324) (lf 120410617757850) (lf 120410617757850)) (lf 3506533) (lf 1117018059967332410))) (node (node (node (lf 80999653353768227677749252) (lf 8265123246295321624660) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8338874188302428700867) (lf 7305793440084505690132) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1925227) (lf 125353386082368)) (node (node (lf 117110136348821) (lf 1044912086343319560) (lf 117110136348821) (lf 117110136348821)) (node (lf 8634058124478159274122) (lf 792718200034066458) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3195139) (lf 981870486714056732)) (node (node (lf 4362346525) (lf 828755793682972680) (lf 4362346525) (lf 4362346525)) (node (lf 14430150867) (lf 8560118003799113007142) (lf 14430150867) (lf 14430150867)) (lf 3277113) (lf 1116991671688036404)) (node (node (lf 62125695672337) (lf 828739301008506892) (lf 62125695672337) (lf 62125695672337)) (lf 12913153249393488019486) (lf 3424627) (lf 1026932871938015296))))) (node (node (node (node (node (lf 548869) (lf 981901273039798336) (lf 548869) (lf 548869)) (node (lf 1466419) (lf 6789167508031340363788) (lf 1466419) (lf 1466419)) (lf 6510338081) (lf 3375481)) (node (node (lf 112711552868493) (lf 9150611997831264501844) (lf 112711552868493) (lf 112711552868493)) (node (lf 55531042054213) (lf 891794096388620308) (lf 55531042054213) (lf 55531042054213)) (lf 15906726091) (lf 136348502523968)) (node (node (lf 954862087049461892) (lf 747678904554258440) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 44535388872717) (lf 7231952423892539605018) (lf 44535388872717) (lf 44535388872717)) (lf 3482023) (lf 85769423749148)) (node (node (lf 123156108116112) (lf 93464796938248) (lf 123156108116112) (lf 123156108116112)) (node (lf 14430134467) (lf 7674755353052736733222) (lf 14430134467) (lf 14430134467)) (lf 3408193) (lf 9150503893848021368884))) (node (node (node (lf 1335435) (lf 1035947767908483136) (lf 1335435) (lf 1335435)) (node (lf 1098981675520925874) (lf 6124994653782087483412) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 15772442819) (lf 810733704162213916)) (node (node (lf 1695879) (lf 9150621013826612281444) (lf 1695879) (lf 1695879)) (node (lf 47833655337027) (lf 7674566193072293806102) (lf 47833655337027) (lf 47833655337027)) (lf 1892559) (lf 1117004867103031372)) (node (node (lf 3825475593) (lf 882787994900283400) (lf 3825475593) (lf 3825475593)) (node (lf 130306155323533) (lf 7453277327278972731424) (lf 130306155323533) (lf 130306155323533)) (lf 3244303) (lf 9150395803058917769260)) (node (node (lf 10847144907794593103878) (lf 936856480001851400) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9003002017000365523092) (lf 8560199070791429079082) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3457357) (lf 9150593965840568942644))) (node (node (node (lf 4630814725) (lf 128650377510976) (lf 4630814725) (lf 4630814725)) (node (lf 1515701) (lf 6493974571253223391252) (lf 1515701) (lf 1515701)) (lf 56631493189671) (lf 1116987274916986924)) (node (node (lf 11879587985) (lf 1103490771094913056) (lf 11879587985) (lf 11879587985)) (node (lf 44535120453701) (lf 7453250300183650320406) (lf 44535120453701) (lf 44535120453701)) (lf 134155586912434) (lf 123154631360608)) (node (node (lf 1279039888305586188) (lf 828750296124751880) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14027448523) (lf 7674755349754201849888) (lf 14027448523) (lf 14027448523)) (lf 3178789) (lf 8265060173910305767468)) (node (node (lf 94569476931722) (lf 666609713080860684) (lf 94569476931722) (lf 94569476931722)) (node (lf 16644751572) (lf 7674737348549831868472) (lf 16644751572) (lf 16644751572)) (lf 3473755) (lf 7516782650))) (node (node (node (lf 9740205138888510980100) (lf 1117018059967332424) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 5033730115) (lf 7674593213570546450452) (lf 5033730115) (lf 5033730115)) (lf 62129454243913) (lf 128652189450298)) (node (node (lf 12013756563) (lf 720652908340805640) (lf 12013756563) (lf 12013756563)) (node (lf 99740291179273090748661770) (lf 7453376400973216923670) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1941693) (lf 810733699129049116)) (node (node (lf 8117414157133615939732) (lf 127550328438792) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 123709085573325) (lf 891820483057057828) (lf 123709085573325) (lf 123709085573325)) (lf 3178801) (lf 954862082686713908)) (node (node (lf 846773498580123788) (lf 7305586270103599759372) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 15101305045) (lf 936859779476357194) (lf 15101305045) (lf 15101305045)) (lf 3359083) (lf 117653516124224)))) (node (node (node (node (lf 286739) (lf 1053958868151468096) (lf 286739) (lf 286739)) (node (lf 12148170899) (lf 7231952416195958210572) (lf 12148170899) (lf 12148170899)) (lf 123709823778976) (lf 3506553)) (node (node (lf 6346382602072256233604) (lf 1117010363386036310) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 125908377182403) (lf 936830092662407188) (lf 125908377182403) (lf 125908377182403)) (lf 15772442795) (lf 117653516124167)) (node (node (lf 10256777031044682629126) (lf 891794094777597960) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 114912724082885) (lf 7674728324857902694426) (lf 114912724082885) (lf 114912724082885)) (lf 3227913) (lf 954848890426392604)) (node (node (lf 2885984291) (lf 891809487940616200) (lf 2885984291) (lf 2885984291)) (node (lf 8043744303020015894674) (lf 7453277332776530870314) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3227975) (lf 954862084565925940))) (node (node (node (lf 1597603) (lf 1026943867054456896) (lf 1597603) (lf 1597603)) (node (lf 1515699) (lf 7305586274501646270484) (lf 1515699) (lf 1515699)) (lf 57731139018789) (lf 963856091224653852)) (node (node (lf 2214731789) (lf 134700106678280) (lf 2214731789) (lf 2214731789)) (node (lf 56630687883331) (lf 792716001010810902) (lf 56630687883331) (lf 56630687883331)) (lf 1657386792259289136) (lf 116557561593940)) (node (node (lf 85232590831888008332066826) (lf 82469680496648) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8117504253868195217548) (lf 7674674284960909033504) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3522835) (lf 94562832351276)) (node (node (lf 1892519) (lf 936857579513495560) (lf 1892519) (lf 1892519)) (node (lf 12618104422856248672326) (lf 7674674293757002055728) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3244369) (lf 1035926877858742324))) (node (node (node (lf 107762072780933) (lf 1117004865827602504) (lf 107762072780933) (lf 107762072780933)) (node (lf 172627285393450) (lf 7453205263087864905748) (lf 172627285393450) (lf 172627285393450)) (lf 128108608643271) (lf 954862086109429812)) (node (node (lf 1543675923) (lf 1103492970789290026) (lf 1543675923) (lf 1543675923)) (node (lf 44535120453641) (lf 7674638250666331865110) (lf 44535120453641) (lf 44535120453641)) (lf 2007221) (lf 1117018061242564708)) (node (node (lf 86322065875085) (lf 936836688792256520) (lf 86322065875085) (lf 86322065875085)) (node (lf 1695947) (lf 828753594659684388) (lf 1695947) (lf 1695947)) (lf 3162407) (lf 954857686519414828)) (node (node (lf 1417261) (lf 6789068428839538032652) (lf 1417261) (lf 1417261)) (node (lf 52232909840411) (lf 909828286107435064) (lf 52232909840411) (lf 52232909840411)) (lf 3318163) (lf 1117009263874179130))) (node (node (node (lf 614411) (lf 1117021358502264904) (lf 614411) (lf 614411)) (node (lf 14161584323) (lf 7453277320681902964756) (lf 14161584323) (lf 14161584323)) (lf 66527500738633) (lf 9328721984)) (node (node (lf 3557007381) (lf 792710503452475400) (lf 3557007381) (lf 3557007381)) (node (lf 120410282221763) (lf 7674755344256643710998) (lf 120410282221763) (lf 120410282221763)) (lf 991329) (lf 9150395794262824747036)) (node (node (lf 2214846491) (lf 882796790993436680) (lf 2214846491) (lf 2214846491)) (node (lf 114912791199888) (lf 6789194543922755797030) (lf 114912791199888) (lf 114912791199888)) (lf 3391797) (lf 1026919677798383668)) (node (node (lf 1062952877763674252) (lf 6272586616372495335436) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 14832803997) (lf 3539307) (lf 126450682888256)))) (node (node (node (node (lf 1138821) (lf 1008923970718318656) (lf 1138821) (lf 1138821)) (node (lf 31339638579237) (lf 7305793435686459179020) (lf 31339638579237) (lf 31339638579237)) (lf 7181492323) (lf 3416479)) (node (node (lf 253969) (lf 1026940569324912730) (lf 253969) (lf 253969)) (node (lf 125908377182341) (lf 7453178242589612261398) (lf 125908377182341) (lf 125908377182341)) (lf 15906726093) (lf 9329049672)) (node (node (lf 1543675913) (lf 1044916484389896200) (lf 1543675913) (lf 1543675913)) (node (lf 121509793849541) (lf 6789149504627947126816) (lf 121509793849541) (lf 121509793849541)) (lf 3178765) (lf 9150566931048665137180)) (node (node (lf 15235113123) (lf 882806686598234120) (lf 15235113123) (lf 15235113123)) (node (lf 1531270608053633044) (lf 7674674290458467172394) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3408201) (lf 963869283820683316))) (node (node (node (lf 1409359877) (lf 1117015860944044096) (lf 1409359877) (lf 1409359877)) (node (lf 1466519) (lf 8559964871516177481748) (lf 1466519) (lf 1466519)) (lf 128108474425541) (lf 1116978478555529244)) (node (node (lf 3288473609) (lf 134701985955848) (lf 3288473609) (lf 3288473609)) (node (lf 98531217821735768159698950) (lf 936831191234150422) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 811059) (lf 1035945571099918422)) (node (node (lf 981870491076804746) (lf 882790193923571720) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 8707854109071898083468) (lf 7453367399271520305184) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3162395) (lf 1026915279751872556)) (node (node (lf 12349472934) (lf 111056983244808) (lf 12349472934) (lf 12349472934)) (node (lf 14430134423) (lf 7674737344151785357360) (lf 14430134423) (lf 14430134423)) (lf 3424597) (lf 4832362554))) (node (node (node (lf 319495) (lf 117655261069384) (lf 319495) (lf 319495)) (node (lf 12685058205) (lf 765693303332306964) (lf 12685058205) (lf 12685058205)) (lf 127008828350631) (lf 1026919680147488820)) (node (node (lf 82814444134824463330082835) (lf 1103509465208782916) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 57729259970569) (lf 7674674279463350894614) (lf 57729259970569) (lf 57729259970569)) (lf 2039929) (lf 1117019160754192486)) (node (node (lf 103914654638229) (lf 93461307228168) (lf 103914654638229) (lf 103914654638229)) (node (lf 53331750395977) (lf 909820588183601188) (lf 53331750395977) (lf 53331750395977)) (lf 3309863) (lf 1008900882047959084)) (node (node (lf 26941055082509) (lf 7674512144379207122956) (lf 26941055082509) (lf 26941055082509)) (node (lf 120960977617050) (lf 891820484667686980) (lf 120960977617050) (lf 120960977617050)) (lf 3391845) (lf 123152819290170))) (node (node (node (lf 1663115) (lf 8412697194487219961932) (lf 1663115) (lf 1663115)) (node (lf 15235342531) (lf 7453313349478921994260) (lf 15235342531) (lf 15235342531)) (lf 16712016103) (lf 117656804573248)) (node (node (lf 117108525670547) (lf 909804095508938760) (lf 117108525670547) (lf 117108525670547)) (node (lf 8043708269824413548682) (lf 6789122479731647971354) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 794689) (lf 1116978477548388380)) (node (node (lf 6375596059) (lf 91265773649928) (lf 6375596059) (lf 6375596059)) (node (lf 5839167571) (lf 7453313359374526644262) (lf 5839167571) (lf 5839167571)) (lf 3522869) (lf 1116991671687970868)) (node (node (lf 3154468903) (lf 6789122472035066576908) (lf 3154468903) (lf 3154468903)) (lf 52232909938767) (lf 3482023) (lf 954875276826345536)))) (node (node (node (node (lf 1204359) (lf 117655261069376) (lf 1204359) (lf 1204359)) (node (lf 1387137825643986964) (lf 909804096851623948) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15369789603) (lf 117656804573195)) (node (node (lf 1187979) (lf 1026943867859796064) (lf 1187979) (lf 1187979)) (node (lf 1026937276495052932) (lf 6789122477532624715798) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 15906480301) (lf 1008918475777507404)) (node (node (lf 3825393673) (lf 747680004065902600) (lf 3825393673) (lf 3825393673)) (node (lf 130305886871693) (lf 7305676353091263610912) (lf 130305886871693) (lf 130305886871693)) (lf 3293453) (lf 9150620974244193681436)) (node (node (lf 10773348927599370608674) (lf 101161378447368) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 117112149942421) (lf 7453376411968333201450) (lf 117112149942421) (lf 117112149942421)) (lf 3195211) (lf 981883682330198068))) (node (node (node (lf 2483134469) (lf 1117018059967332416) (lf 2483134469) (lf 2483134469)) (node (lf 4362543157) (lf 7453178241490100633620) (lf 4362543157) (lf 4362543157)) (lf 1099008066820260036) (lf 963864887317676076)) (node (node (lf 5436219409) (lf 16442441736) (lf 5436219409) (lf 5436219409)) (node (lf 1035941177349128326) (lf 7453232285785140805654) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2007251) (lf 1008926172627337306)) (node (node (lf 18143888236557) (lf 84668703784968) (lf 18143888236557) (lf 18143888236557)) (node (lf 6376005711) (lf 7453376406470775062560) (lf 6376005711) (lf 6376005711)) (lf 3326235) (lf 1116987273641459756)) (node (node (lf 15570763952) (lf 127550328913928) (lf 15570763952) (lf 15570763952)) (node (lf 16711868629) (lf 7453367412465659838520) (lf 16711868629) (lf 16711868629)) (lf 3359063) (lf 125351036977210))) (node (node (node (lf 1630343) (lf 1117012562409111624) (lf 1630343) (lf 1630343)) (node (lf 4362543137) (lf 936830091722522644) (lf 4362543137) (lf 4362543137)) (lf 62129454243941) (lf 98965375549492)) (node (node (lf 14161191059) (lf 1103509466014089296) (lf 14161191059) (lf 14161191059)) (node (lf 12101532530700077006856) (lf 7453367393773962166294) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 2007277) (lf 7527046286976412385308)) (node (node (lf 103914386137229) (lf 108856349065224) (lf 103914386137229) (lf 103914386137229)) (node (lf 101553310987325458780586000) (lf 936845484885409828) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3244331) (lf 1008905279020417076)) (node (node (lf 103915460059277) (lf 675616912335618060) (lf 103915460059277) (lf 103915460059277)) (node (lf 15101305051) (lf 7674755370644922777670) (lf 15101305051) (lf 15101305051)) (lf 3539301) (lf 1117019159478976570))) (node (node (node (lf 81000833945388945089052676) (lf 981901274516242516) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1613893) (lf 7453367392674450538516) (lf 1613893) (lf 1613893)) (lf 199018786078794) (lf 125353654517824)) (node (node (lf 117110136283269) (lf 675621309442588680) (lf 117110136283269) (lf 117110136283269)) (node (lf 1679437) (lf 909811792090529818) (lf 1679437) (lf 1679437)) (lf 3227907) (lf 1008892084880932892)) (node (node (lf 6509830173) (lf 882798990016725000) (lf 6509830173) (lf 6509830173)) (node (lf 14698586323) (lf 7305793449980110340134) (lf 14698586323) (lf 14698586323)) (lf 3359035) (lf 8265060178308352278580)) (node (node (lf 11215908654132681342992) (lf 909804095509135372) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 12913148743045081579550) (lf 3473779) (lf 1035940071326974016))))))
set_option maxRecDepth 524288 in
private def p22768 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x86603681d1031e156a100c219140a2d4405881d303e601b40c781c50ab6314c2b484f5040131260ad815d09d530c6138826f098d08666188218987f05dc19f8c50987b05dc2ce4c318466324455f8a65022e25ca10ccb7704322d4260bc32b09d5086610c8c9114c908660f981d10086063c10c81c5033a30462a5855e96af0de414183928c33157c2a98c828c2f2d5c0d246158aa606922adc1f30ab5155e03485568a9f01a42a7461380ae30c2305c057187d18160578c3c8c07017c60845058682141227dc05909f5180605c8c7e8bff0d0c62445f787e2305a2f8c05f191117b619e8c788bcf01a463d45d983ee3132033c05300cd069602b81a4810301a404041c580da0712097c06b025d0ace02c82b280fb01a403e42e780de0b9a158c05905610ade02c82b6856b016415a41a980ae06a20d5c0570355043e02a810e85cb01bc172407f80d201fa174c06f05d1150630585408ba7182c2ec45a58c2e1692009c6050025152e302854a8b3b184c63644f98c2613e22c4c6130b39035e2c480d68b0716242c145778b1215da2b2c5890ac915162c485448b87174c2e145bb8ba616ea2d4c5d30b51166e2e9859a8a87174c2a145e58bee17b22f0c5f70bc9169e2fb85a68b3317dc2cc45db8bee176a27fc61909fd174630c85e68b9f18642f045858b0a17422d8c5850b6115362e7854c8b9b17c42e6457d8be215f227ec61509f9152630a85488977180c25d45f98c0212ea297c5ff097513fe2fc84ba81af14bc06b401389fe004a27ec4fd002513e627c80129907015c6414bf780be2fda17bc07705ed02560388094812701c4049443b899610ea115c4cf045508b6267822c85f301dc17c41cd80ea07320e3c075038d072603a81c8857f017c15f409180e20242047c071011d044e02d81128883132c220443d899610f221fc4cb087d0e9e26683a68453133c1144227899e089a26ec4c909b904ce0398132826f01cc09b42c180be0b02161c05f05850af602f82bc981b09cc6064c9182aa324264cc32709d5156e2ad81c496af06345ab4c97884e00c264ac49709d5324e20d8492992303040c24c8f893613aa0b2c1d516b9058e0b284e902c5321624f81e88ac307142b085cf0a3e321403e4c8d83a607444ff4c8b893e0cb2162c05f058931ae0648370985f03241b745a38b0a168a29bc6130a6d155e0fa80b1185e074c635452980d202c40eb803f00f9140600985010aad069e02b81a6813b14a404e4c8981960d24054454f8a9e02022c7c05f0b1d321e2c5850a8a0b014c037850518ed321609d81848bf7112c2fd85e28807100c1b24c3f987e0272641c1f7185d167e30a859e98fb01d405442fb80ee0bea2c7c3b90225149e20183fa8a47027429185270c261814285858f18fa0ac217ec07705f9320602e80a898ff0b541af4c7d800e019a63dc035010131de19d805304d231da63cc05318ef0b3c1594c7583ee3152296c52d013931ce04e85230c26142c0334c71874a0f2a637c50f0b5d31b6291809c986330c40d345fb8c2e17ec25d4c6b80fa317e62f855698d310341b84c3f987e06aa61cc013013a30e427e4c678b9e15822cac5850b29153e2a7809c8a4b149404e4c658a1e146a2c0c6170b01318e2d885850a4131862b08c5f8b9e147a281c5030b6114062e785008a5714ac04e45b58c2e16d262ec2090439159e10482508ab7156c2b381fe98b7082410d45f5818217d262cc34b0151310e1048c4298af184c2ad4c55813a30fc61745538c0a154a287c6050a1d310602a809d1882043a621c21b0bfa09422bfc6190afd15762ae8c430401146630a8518986b12ec61a85d4989b01b402b8191189a07142a88c538c2a157261fcc3f0aa530f60b7813f013a01fc2a7c5230c26145a282c5950a070274282852c89f7153c2ab84fb0a06142c2c98c3c98a3149c04e4c3d987a019a627c6050b1d31360c881a6989705540c24c4984d20eb415b4c4781923116206818a988718542b445318c0a14c2620c531187f1814293456b8a0615aa61ec007056517d603881550be914f62f8853c986f30dc2a74c3b8c26153a29cc6150a71162e309858a9873185429245a18a7a17c42d0413580e604d2299c5330be2155261bc6130a1530d630c85f8839701d40e54c338a06155a2f4c6170bd130c62ab809d0a0614aa09cc073027130be0c881a48273038409c45f58092023a283c5070be930b603981388bfb17f42bf4c2b810a0cda614c12d028915be30b856e984f133c61343af89aa0ab41d74c27841608a22fec6190ad916de1bc83948a8317f425d45358a82182c2db45098a1214d2612c5b30b8b18642e245bf8c3216fa611c21d0aea14242dd8394984330742634c1f8a8215c63058570983b00ac016842a86e7125c1f182f306590dae1b580a306e5306e1bb839298330064016829a982f0fa40c44c0184e630022b3c6130acd30562c88c138be214ca608c2bf089f113c2634c0f814a029c0184c0d80be0d3415e4c0b89b60f2a604c0df071d301e1f483328b93184c2e44c0587d20cda601c0c70409300603b834d05ed2ffe267844097f301dc1368bf897fb0d245fdc05f04d60afa5fcc30f068e0bda5fbc34905792fd61f88bf384b213aa5f8c3f109d5175e30b85d697df0fa42754bed85c60f4a5f5c381070600c25f4c2ad05b5) (ReplayFast.packedGroup 6 0xac2502c013018e28145a8cc45170d28164b98013193e29946528a05018e061409d8b51006a075403e851b0a1e019c0da82d9171132960638c4a993f049408b8c9d96ee08cc55f4c9b820631fe12b822698cf17341fe45d9839e110c2ec4c6182b613aa626c349057d30fe08383ef02d130460f28c9e97fb05ac12c8c02941b04ec09f8a0d16412eee1a882be9773082c1134bad83ee28625c7c33f0b392dc627986da96bb030c1024b2785b22bca582c4970925258609f816512c12bfe0b7817515492b360fb819100da015c30c49f593ea059457f4a6f80b602a2506c0c70309185e2fa804902c2078c30b48c5831e071460881a08c2f0794275455d84ca0ac20f5c1cf0409004e00981eb16e22c145c78bad00ae07dc0358991024e047c0928b27159a29bc64880d9141a044c0568c8317760ee4619817718fe2ed21aac3450c25080602d8c5883d7004c100805703ea07ac5818b9500d6260c05b811f024a2b1c53580d902260ee45d28b9f02ee0d5229ccc31053d0d561a2852b1866185a10cc237098d07ae10081f50322329400981eb13ea2c2c10c8ca7024e24ea10ccc91147e049449d41eb83d605bc05d806d040207d402b801304320484093811b14ee2b5406c811307722f3c12ecc830a722f1210cc99b0176097410c896080270d542ae8b71171e004c5068b7103ee2c14593813f015e2d740b2c1d518c1004e5c78191160a01ac0fb8a0d132202b401a8233159a05d406a8013027605942b04013832207dc02b8189030a10340518bb91776286419f850b18a2184c033801308860aa413182bf1769158601a80ad189915761aa82010aba32744628561023627fa589c209049d15860fa8191162600d42b04b138466046c4f448c5918a260a55ac30700fd231605d81f511ee074c09f8c6112c1158605d813f03a631322aec20103ea0d544628b0313ea2be40c881d3016207142af8c670a1e147c49d803500ce179c2ae83590ac2032458948c5840207d402b835503d6282459080b1130623144ffc233158d23160358175022e29ac6238a09006a2e8c4ff859d0a16019c16a82d9059e2e6c5d38b9f009a09ac1d28c0b05360a7c24d8c06840308045b6435586aa26444628b27023608cc56648c584663244566811714dd0d561aa8983064a29ac1198ac71922046c59043f782be13aa192c233022e2b1a0b0c0c502c20c940484355987e32741aa80c5187e02ec1a9820107ee326c024823302362ff457984db118a06440f981c50bb2157c221854b08f610b455a803903412ff61198049018a0d4c5fe88c5839e023c049815f02c223125fec19103e607142ec855d0abe110c22284670a1e2b9c0338bfd00762b7a653c1eb15f10d5661f8355193b24ec119811b152d0d5661f820107ee05bc05d819100ae08cc08d8aef156a07cc03681d1007207142ae855f18a6143c292835500cd326e090811b046628c264cc33f15e1322626484ea987f07ac49d8af9192228fc1198117152d27fe19f8ba487ef07ac10089ff018a26d405d816f0322015c0f9806d07ee18624ffc20103d630fc45e8049017605bc0c8805703e601b44ff89b5191214ac63381c5039e023c049815f02c23262644c9ff136a08cc49580d512c20ce40c8805703e601b40e885d9038a110c2af89b7068a26b45fe89a5057e011c131801293ff064402b81f300da0fdc2958c6713fd30fe4888115143f08cc49549ff993607121fbc33f136d07ae100819100da27fc05b81eb193a07ac4ff820107ee032405b819103e6329c50f81d3006a07142ae855f18ce143c28f806706b2179a50fc05700da320c50f8553187d28660c88a7e87ef07ac4ff820107ee02dc0c8805703e601b42b08caf1426047c4f480d90226320c1dc8a1f1866322450c4caf8322015c0368233031627a40ba840d143a287c19f86198a5630cc0d243f783d627fc10081910ac227541fb8117046627a22b0c0b703e601b40e980350ac10fde4ea8125142507ae4ff80b70402015c0f9806d03d6328c596823307ee2a940628175168e320c61986190a55328e0368ca3149e015c08f8aa501b2044c1dc8b4919062cfc0bb8539986631fa1fbc1eb040227fc6518a4f04662a9406a8175009202dc0c8805703e601b464185510aaa30cc29c8c53182614ac0e2810f039e023c09d83f69947045c0928aa504662cb21fbc12f07ee2d225b2c3ed09d529765a38619867e2d220f5c9ff0402030430c8c4b016e297409281eb16c929766518a5c995b143c0334cab867e2a3230cc19103e61864654c50b14ff30ec0d24619818206140aa818b081a29fc08b861903a208cc55a4619832207cc30c4a7f816e297454581d100721764033844305aa0b3c53f8a8319430d445fd49ff840232844ff80b111ed329e0c881f3143a32960e98618994332844a64ca3832207cc0e886198c320712650cca1017e26d40608c44994308044b081eb832207440f58218993f0c9c0494c9d93f6074c64e4c8d86a202a24ffc191191a15740c884f500da08642ad81d313fd32762ad81eb89ea15720f3c1eb09ce079a2aec1f30aba071264dc1d112c132260bb8c7f868a14aa462c8c519322bba63dc5c30bf108061008b1d12e602ec63d8b7704ba08645a84c7b8466046c55f4c79818a0c8c0494c6d893207b2630c03f031e313603e8c610389)) (q (ReplayFast.packedGroup 6 0x321e0a38535072d31be4b68b7305962dd262ac4150866299653285de96db2db43354c45988a27ac18089e4988b0c0c1828ae0987f07dc2ce4c23823e269a5efc07700ea03a40388029002e125c5ef4c118bf22ff62dd839297cf0fc41994be1949228e409f89ce93e30f7c4f84bdf853e0cd25e7c5db0ae52e7e20a843293e301dc03983d893db01c403a8073025a01ec4f689f103a227ba328c2e308fd18b603b807307c22e7a313c62701e203bc32846278c4e03cc3164ba7882a070c1718482974b0de40798c229747087457ec5770b792bee0388025002e01cc61f816293db01c403a807313da2bec0e98afc973f0dfc1ed4b71889a131a365cb710d952e6e2ed84308c2f0d0430b4b878b0609425c1c37106652db62768668832b06540cb84c696a301b40f9852a969729ac12c809089f3015c0c684f8969302c405d88e6968f06340ce4b2d818e02a258ec3e9063213aa58acbf907ae0e8420483ca96170d4416142af81aa05d402a852518a2310427e8553055e069a350c46f08d621a2349c46508d21184432468b8d261a2c14386a08d270a24141869296072c0c42484ed108d2c0e27884f511592bfe27a889c95f311dc15f4af1819203044eb427784ee115415f4ae783ae255a566c1d303aa2562563cc6f06c107160f9818f03a207122e9c34d0ba508a6105825704512afe1de829a83cb07940618092954b104c2194a9786ee0e52546c38507ad042e06d8132820b042c00c81048ba709cc15f42a38862174c2f54299853200741514a6b818a024a532c577043512d62da85d7086212d41c94a5d86fe0e9a51fc291074d287e260843a8ba3082c11545638ba2158a50ec291087d28662fe8c5c941b0f8c17983d4940b107c01849ff883e107401849fb86fe0f524fac183015125ce104825292c30d3c25448dd86f20f4a2c9c0570b26313c6198c510016069a467c071018202a2466c4e709d20cb2464c3e307b5231613582bc917b012c048486f85f60bf41368c048b1b14642c6461784d20b44159c2b30be3321c03345d9828601f22b0c3eb02d914061a584a8885f0e141ea43f781c204ca1aac38507be0f52192c0db029204ca0f5c0b300820c1c04040e9892a324a030c133026a03a41ea4013802601845b6898303d62c84093811b13fe2e5212ec50b00cd07ae4c181eb172a047c0928ac714d6036408983a907720edc5d28b9f068a32945048035064a02b412e4325818e0b3c6228ba284bb233c033850b0b160ad4158844504c609945d38b9b046e01341d284c7086e0a7a0f5c98303d6097446780b9015a2e8c30b8a0884bb260c58181eb194a282401a80c7141a062c0da8205174e073c03e851b0a1e103403382d9174507ae4c1832514d5058628081a680c3004c43781eb0156097405a80b900c202b41aa8b4713f601c40b08b2d023e08045524161919a01240b08c11119207dc0da8b4b162a0fdc0478091039e0c8c462842f166d0d566228a1d06aa312c58e435591ba08cc5778117151617d40aa81e503c6062420584ea84bb0d540f5801304ba2814055894d015e23dc0248abe86ab07ac0558c4504bb07ac12e80bd136909764a681eb002626d405980ab030a062c1f588f702b622f450f41eb92c207ac12e8af9024e046c2b0425d83d6258443781f700ae01b400989f512e629941aa80d90466044c5e78b2d077205cc12e435595fe032c0fb835502362bc450c8acd0a2e0ce41a28ae70be208141b78071039e0bfc2f389e886ab2bfc53280cb03ee06440368b2d036a2b341aa83390be200a415f85d9040910a62148c9692e729944fa81f700ae01b44b980d90466044c5e78b2d179a0ea40b98a3e92e72bfc52e811b12e62b3252eca5d159929960fb81271945293e527833f068a2f7a527cbe7067a2f8251fc33f080a28c6633809c93eb27d4466c233119927d64fa812502422cb24faca4f024e29da466c8cd154a048451848cd822e046c52741eb92c221bc00981eb119a28fc0fb80c7030a04ec0aa89f4919b049408b8561961608cc54b41eb80262334009886f12c2299406381f7032206140c5815502ae15840f58a8d00b603640898237076e0ef411381070036005c00e80a9180607bc25284a7093a137c593c42b098d2a364b98af102ee2b320f5c0c7030a04ec08f81eb1425158653281f7018e061409d8155032232bc0f5c1eb0ac1299646680c714ca06140c583eb151a2ff258eca8b024a2f32546cb1d00e229bc19c8acd02ee2f3c0928a8c963b2c7456a812514612c7608f811714ed29960fb823314ca2bbc51880371432142c03381b5164d29960ba8117151632ac5664a1f89d60794102497399322bba4b0c86f002625cc4a68a05127629940fb8a1f12c2032c55fc8bd18220584065820503c613aa532c16f03ee015c03689b5136e0cfc62a4a1f809225864b088f6940b25344888123022a28121aacb4b167e2d24222817706a925ce00988cd12e5281650f899a92e721bc4da893b136e05dc19f8acc90df25cc4378b1d024e046c64e427584ee09d4263486f92e6004c43780b9170e23360638c4490df004c0638973193e29945028b77023e2afc06c811307722e0c43782cf16a121be4b98a0516ee047c55f8013193e299406c8113076e031c46682370316061426383eb0782055c275848510de090c3f84b898b2a) (q (ReplayFast.packedGroup 6 0x54112815702012a3e1f4829a8ad315242b442ab83ea06340eb82aa946b028400a8d208557153c04082ab0a36154c0d3496980ba07d40f98968936f00840e781c7130e23a40e888ec930f074c573491583aa25ea45fc023002a1334265829e82e328d448a805f004600545478aeb081a10244cf89b112a205c44df82c915c505c60b881b5132905c602d892f02e202ec05380a106de01744bb88bf00a2007c00a802117e226a44db84eb044a040409d825902be23ec0e380410aae261a4dbc2ff00ba25dc0fa805f136201440108b43093e125c19389b7039223ec1a089870082074c2a74bf1874a2fc2575ca8f122a008c00a8aeb13760b1c571cae313512fc65f88d3898e30cf40288c7112fe01b40fb859d0a2e34ac68e80a70142008c00a849b093a024c17c895d11e626940ea8303010134ae24a8d1c98e3008463881c9092a122c68e806f134931c624e81e11a3a01a44794bf1874a2f6a355c01f002a133c3554be3803e0054010822519d204041d28259038e25fa543cbe3099e2a1a5f1c19103ee01b402d801f002a041c08084cd074a13ac4938151055e24da355c4cd020d1a6e4da830511f11a2e345869b050a1aaa575ca8f00be26c2547ca3515d62a3a5a1c0a701420c4c1b74aeb85960b5402f805b17c61034575811b16852f8e02f8be2951f28d4547891497b7008c00a829f09360a6a5ebcb35059e2ce2571c3a515c52cee011801515c70a7c14d849b1a712a3e011801f002a2a3c1d2829f0536041c08184cb09362fc2547c05f00b62a3c1678bd6951f2f6c2068ae302362cea543c22509d5190612c8640946b31c4364c6550d9213b4362469f8d3e0d643624915922a017c5434915922a28d466282cf0142016c519811b1a5528d648a82cf1469294e23a829e946b016c5478a35081a294a6a2c0a701420dba6a1c05d120e07d46a0c1b5121134fe36686d498e310046384d318592269a65fccbf056d31c663880a701420dc46984d3d883210ea366c46908de1b3269dc1d70a9d34e600f8015020e040c69ac4cf17e134c668f89ba9a5b07d4028861898e3347c32a805b1a5a31c469882cb1a6a34de662811b15c134d632a8c711a67029c050837119c22ce2698c0a70142017c698837119c22d02562c05f00b6014408d89e71596155c5624d31814e028402f805b06e2046c5744d2f86e22a42696cd1f198a2a3a695c18b14a134a60da8a709a4f2b4408d8b289a4b2f1c691c2cb178134860af808e9547017c02d8aa3022e293251fc37d07da28fa68fc35b0caa331a68ec47b036a110c4c6895d1a37063465e4d1984d20b92351c69d055a1a8a682cd0511ce05044994d05828604f44724ccf833610d2663c4ef0db11a46050818b19d51876034806f0c3a23c418d899a8cab02846678d1309b61a4432a8cc70316341416782c7132e0e946754d0589b6334a663c05f004600546828999198e341a682c023002a0b3c1638d048cf7341c4cc4655999e1a4433d8cd1047e19741ad86548cf719ec1ad86829a2f017c4cc82cd1341345602f8917059a243a159c011000a0aca689c24b09b9344602f805b12620b344944d0f82362d12686c05f12a60b344a54d0b882610c2684c2d515b9341e16782d51779341666389969a07016c4cb8119124d33f602f8cfd1a030b3c67fc2d514f933f602f8cfb921e0b1c4864ceb80b633aa2c6c58d00fd0d86279836099f30b3c16689be99ef0b3c5e44cf5893a13aa679c5bb19df03cc1cc4cd184923342532ca65154933ae54f8ceb19de242c678c11d11fd33be02d812319db04544924ceb80b62a7c48d89030232251a674c01f002a040c12b8106953f2a7c093811b024228aa54fca9f1492047c5114a9f822e049454f4533834e14cc08746338cb62fc43194ce7925a04544894ce5892a0be2671c125022e2b5a598c11b16613386050818a94a7045c08d8a5299bf016c4978951022a245266ec371129d333e1258cce99b7046c0908a3297e3095c5f84cd987ca13aa66bc0f31982335657e8c5c99a7017c02d8ad31332046c5954cd180ba016c105823a999f029c05083710316016c6668ad7133a046c5974ccd80b63334496811d129d3336093811f154d332e02f805d1993106422d4cc788f20a7a348c69109ee19b263dc4d518f60eba662c0a7198702841b84cc181e62a5a65fc1f50b2532f60fa861289f713ec0d34cad86be32b42d74cbb981e0afa65cc0a3031532de13682f6996b03440a0812e996705d406a810e8a5701540bc852a996309ec2634caf84b205a42b086eb81b630b22e3c34f091a09ec17c44d193ea327a259c5e50b8d12c626884d3096612c427784ed09e21bac2f78583106a207c657882b07be2a3409582510f8532be34188430d0a129c25180a9108e1f0c1278251038604ac096873d0e06096404183eb13ea05a2375c835103e1bac34188430d0a129c25180a9108e1f0c23f848105c60b840e188010e7a0fa41b48087093e0cca375c8431056128c1aa884705c211fa315c62b01de03cc386462b8dd603c43c54625995e1894079862a995f03c4077864e9957016c08980250151321e03d8c86994f0df42634ca5850e328e20a8430993f0fac2074c9d870a0f542e983ba99330a142378430992f0bcc19a45a988c6104c21883090b521772151c415054611fa649c41708fd) (ReplayFast.packedGroup 6 0xfac1e5431f8a060b54007805f0a56235418f8191031a2da405380a100be00841b7849f092e07245aa48d580be016c5178a850c46352a295c50305aa003c15b805f1a4a188c669431f8a060b5c16a800f00be016c18f8aed17ca188c687431f89b6140c01d800f02e2029c050805f00b600840da831f11aa2d0c1b782ff093e126c24b8327039211ec31084430a562b2c5928b8d176a05e405a81f70686184a295c05f00b602dc0fa81a70aa230cc28c852b156619dc4f3452b8a56046c1a18b3e91ab139402f805b081e16461e58a2307910c7e28182d5001e017c3118b69176e140c16a805b001e017c3118ae9007605c40538023016e07d42c88443034e154461985190c4214ac1a18a4f090e0be417f831f143619de0eb80808c47103466246218c4213b43114591814e11ec24a84a88a0705c415b800f00be2ef453e85030b222f5416c8677166a102c46a8ae309d62f6419f80b900b62b740bc805d16fe06d45d881f513ca06940c68b6693cb017c02e8b7f03ea01442a98c3318a22d440348b99142e07842fa467780be016c08d8adc8b23017c02d8add19c2046c5eb4503998a017c15b800f00b62b74206811b1669003e15b805f00b60b2c1678a27001e34945158ad0801f289c16882cf059605c41a282b700ba016c0078ae117022a045ee8179075a164430f81b51479003e51382cb056e016c206800f145a046c525400f944e103428183e90802019403182d105960adc0b886ab13ca0eb408d8b3d001e13ac69c8d21077a1b140da863f164607ec33b400f85960adc1688a27081a046c59e805d163205c41d68179068a2d0c59b806f036a003c59149e585fe0d1402e805b00a22aec5728aa102e628a419389e5036a2ac41558ac89453016c02e8abb0d56014400f801509d608946908101146a06d40a889e515922a5403481f50c09289e16782cb056e016c69b8d328a070adc16582cf014e028402d850306de2b82281ca270a0628a416782cb02e20d1415b805d02f20eb430f81b51a8a2e0451ec00f176528ae08d840d165128a616782b7014e028402f836f1a49289e16782cb056e289c05380a106de2a02513c503059e0b2c15b805f00b635145e084db0b220f2c511c39d0775164616782cb056e016c57083a9003e00541de81030b22046c59c459182e20b3c16582b700b62b840bc8bc100ba2e041a28149036a2c3c5d9806b001d140e16882cf05960adc05380a106de2f7215bc171014e028402d8023002a28f415b829b074a140c2c882cf05a228dc5488a2706d91646011801505360e9414e80a70142017402d88ff120e345448b83ad12261114575836d157e34f435b45039456136c0118015056e0a6c1d28171147a029c050805b0a061644167836f14660eb46a345918a06005401182b705360e9451e817100b623fc1d6869d014e02841b786b906b2244a281c01500460adc14d839b00be016c1dd42b797e20ada1b1c05b02e605e448d42b782e228f451582b706c6140c511859105a22a44513c40d023629522c8c3ad02f210041a2805d00a2244c4838917061e111448885ff18ce1642511c171147a28ac15b83630a060eb420083451446244c5368323081a238448180af14b5288e5158171147a0adc1b18503075a05e41a2805d036a288c51383230636299c5388b3b1515289e4eb840d144b046c4e24a2385fe140c0bc81b51446103451280ad006a046c02e8051148a0aac5214a258236291a511ca5f14e1140e17f805b11fe28cc1688323081a28dc4e08a2302e6140c0da8a288a07016c47f80ad006a01745138051055628921b1c2b7147a05c402d8363075a33145194363856e05c451e83451456017402d836305a2140c6628a3314ce05e454489d706362a2c0da8a71167701bc007c1f5016e34b40078c409513331417f8d2914bf02b401a805d14ce01441558a5e8a07029c0508d2e86c7331448942b782e228f41a28a2b00b60b3c16688ff122e0eb415b829106c61004605436394da350c02d88ff02f20bfc0288a8906c602fc6a043638a060d8a544c35d14b529b6034806f11c20c6c4884a5b9a86016c47f817900a228c215bca3d059e28ac16689171a86136c0b8805b11fe0eb40bc805d120e0d140118015053e296c362835d08f6110c2c98905056e063400686128d8b1b141de86b894b728ac51e82cd059e245c26d8a5a947b28ac0b8805f1aa62cec51e8a8494b70d6c6634a3d80be243c02d8a2f1a96017c48782d9151229b402d8a2f02f20cfc05c8051147a31442a98a5a94c705340c24a5b80be01745318a5b150706340d24a3d8142017c00a806900de01ac4e98a83147a052c18d809094db017402f8a6303ea06d45364d5580be016c26083ba9aa733146a98b3b874a2cea6a9c05f081a016c4878d4b145d354600f8c2c9a97046c5264a2b9a9628ac59d4d4b9a96029c0508371081a33aa51cc3cf147128ae6a580a701420e945158c69149128ae02d8a2b0236242a6a5c05f1a960e946a6c90b14ea0b3c53c4d4b9a962cec53c4d4b9a9a0b3c6a543fd8b0a0ff26a6c05f1a99353e25884d89a9b2cec53a4d4b9676242a6a4c4c50775351e33b84f10d7934ae1d686b908e21af246cc8d905aa2352690c01f002a095412c81009a3b06443094435979e10d2575c0a701420c841b74ae78a9e043431f4ae3803e)))) (q (q (ReplayFast.packedGroup 6 0x56c12c88f5038e01a40598c7513011aae02f89af13620cfc205805d12e222ec05080510046005401084db078614845ed829b09d60bfc0c2813b02b6096447a81c700d200f4059807f13021aa661f85168c7b2f6c2754593808e017c02d8929001e10342c8c11512950ade26083a6808f003c02f805b1252028408a818b1295003e053804701420dc400782b700be16444cc8997058e26722c8c2b7001e1aac29084db00be016c02385908a9f017c295c949129e0b1c4a5452180be140c4d189af05a626ca281c6b513560b1c4de431f858e25d2112c8f9058e23ca0b8c98d058e264a023c00f056e05c402f805b00a2008418f8047044a1aa446385031346252c494890f081a23540bc89af19220cfc16988f5136601040598307036a263c0fa854f039e074c4c084890391140e46386a900b6140c4868927129205e41d6840d11aa2b8c35a89a7192214ac4d588f3016631c401f895c8a070b24281840d12a614840da89448a43016c281840d12360eb448182c912a6136c1a288c70d5207d415584eb116e26dc5a4863c855707d402d891b06c60d1402888d905562d0c5a48443129a164c2ff450385920b1c1a2840100a21aac45a894f137a05e41d68c9111f206d44c983fd87fa0a0603481f5016214b2112c047001e0adc02f8999132e251c163840d1339011e200800f056e05c402f8173008e22e44858999132e0b1c4ce8409044a0a0448088f08503148405380a1003e02bc020836f05fe01fc09d813f026624d2112c05f1332016c49283ad068a0ff2023c31f001e0adc0b8805f00a2008435488c7008e268c48782811366241447a80410a0608946908a17036a04ec4c781c70aae2602281c05f1346241447a8041015e05cc0bd840f0a0613aa482c17b116e103c46c84ea8503017c16989af050223d4480c8d909d622de6908a348503017c16989af00b624a40b98051004201a405780410a0613ac1128d21142e04ec0a881c71272260406a81f7032206942a8851909fa0a0403f4503814e028402f805100420dbc17f849f092e0c4c0e489ad13020d0c0fb854f03aa257a023c2b7001e231c0b8817302f60c7c20088b7081e011c1e183bd11b2140c05d83ad0d7a23fe23886c48a07003c15b88c7116e05ec207850311b3029c050832706dd140e46c800f0a0623f246cc047077a05c40bd82b7001e231c45b840f063e05cc05380a1004206d41b7849f092e0c9c0e480bb0a060eb447788ed11d2074431f404782f60adc00788c7116e103c023890d05923514193850311c1011e18f82b7003e0054083804708ba111412683c71aaa10f469f805f00ba116a023c00f02e2016c02383a9075a0f1c26d8930808f0adc0078171063e011c295817b118e22dc207834502e602840108d45093e125c193862103922364102817b00a2190c2968b49015e23ba321c1f50c8523661a2817308020ff2463c01f002a10241f383eb02061aaa45bc171056e003c18f80470d5213aa45ac05b124e22be163892c8d6b0b3469846ab99fa244a354c01f002a133c2668107115d14ae00f80150992136c1e083c3122e26ac3548103050e0a0c1f586b5191e1a72281c00f003e005428184db0786093408389168a0702bc03482b7001e0c7c0b88173068a140c4d581b512ba26340c68d2c8a0705c415b800f063e010416380af008e0d140b980a70142014401085031182245c4de89670a5613ac1b782ff093e125c0e4898903ee07542a74503858e02bc0348173008e02ec1d6834502f6029c0508021036a140c48488b713262564295818d09d60dbc155849f092e110c0e486130c8707dc4bd4503815e01a41a28173080201440fa8a308557029c05084e5081e0dbc24d847a8177029c050805b00a2249c47182c705920104057892d12620dbc0da82ff123a0aac4914047868a05cc02d80510042140c05d892711fe24c41128a171a4204ec0af891d036a071c47180471246155c4904503888a0b244868225142e2f8c0af806d03ee23cc057860a81770eb40bd84e9081e0d1420080a1002a140c32181b516960c5405d822502be285a05dc909122202ec0378a5a8a07139c48b89ab12ce11041128ce91a420ef4281865303361ad2321c643036a139c0108909131a25644778d210a06071c48a464389d2139c05d81f5136e18f448688f312ba2f8c01f8a868c7b139c00f850304b2095450b8133120a2384480818d008e01a415745038c7e35541de843f0c7a0a1c321431f801e0adc0b8805f00ba016c4b8896d123e241c4b7834502f20eb416382c912ea25e4204840d12860c7c6748d21077a28d40da863f136e25aa18fc05d116a029c0508051004213ac1b781b505fe127c24b832712aa25ac0e488eb008e02ec4b48d3a801f017c02e805b001e140c16a831f157a2e14662840d02362c6a18fc50300760b5c007805f00b60c7c46c89e50812103446386ab13f1285e00f8015020127e608d8ad28d57017c02d86ab02362bb2355c40900be016c355811b145d1aae00f801500421aac27582251a42040451a81b50276071c56248c780be014400f8015004229345958b45118e13ac1128d21020228d40da813b13f22c940e38557163d27960538cc311b30c7c28182d705aa003c15b805f00b62f1c54288d917ca136c2958591081e235657184ea8a57007c00a83a30206) (q (ReplayFast.packedGroup 6 0xf2c4a282a9063628fc4a6806f04d2250402382cf00ba250c0fa861d1a1a136c00780cf00860582154c05d128607d40508023002a0a74049842d039e2504021818d034229fc2a341758392011c16682cf117e1874007810d055205d415788fd065618f2157c33d117e017426d82af06560c6421c81b508f623ac47d88e911de23dc2218179031a02fc0fa806f0c250abe19e80a100ba13ac0da81850c7a09640a688eb11d223bc4db88e50086063405f81f50c360aba0bac10d008e0b3416788bf0046005414e831702ea23f218bc0a1002a024c24e863c82eb008c00a829b07360a7430e8047067a0b3c45f805d0872231c1ea81b51aa218f447288eb11d223bc0358175031a02fc69642a9821a0b3c45f80a10046005468688e705520a74049809108722fca154c2cf0552010c4a042a9859e239c18d894d04d201bc02e89431a1a06d44a281f5019e01444a0818d09fa15440d2416180ba250c028847b088605844a041c9808e003c067861d007a0c5c1548531077a1004011801503920a742c984750d460d6436282ad0da1164e16682cf137233e418183ad0d390726059807900d20b3419e82cf06a60174028802105fe301c24f8497039218dc4bc89b9131233e413481f70b2605e4292463780d2017402881b511ea25ac4ca899112f6190c0bc82690c6d23d60288969130e2b9a298cce1059e253418188f48553003c023861d007a0b3c29882a905fe338447acd0d036a2514167805d128602cc30ac61512810aa62988023001e011c30e803d019e005414e842d00d20b3c02e8ce1128634340da8941128a06340fa81d70342151c61d84f90552069a45dc0a70046005418c8ce5053914c60078047016600f403482cd067a0b3c45f80cf014e01740288023080222ec686897919f205e41d6853105ee0be41e6849107f226242e681f7013922ee00780470c3a0c5c1cd83a1016600f416788bf019e017445d88c705fe14c40da83ad132a25dc30a8964918f008c05388bf0142005414e82f708720f5c53184ea9177003c023861d062e0e841a9840e8c2b06340fa86150ced0c5e059803d00f20b3c1a988bf019e008c00a829b1176231c47a84db078e0ea42988317081d14c617f80a1163a061409d814d00fe146c29888ff9966043c0bc893e91eb22fc167802300f222ec00a829b118e0bfc0598069059a0cf4050805d00a200846868979163a33e40bc81850276096403f81c70a2e30fc4c448c78796136c6708d0c91772f6c011801505360d4c05088bb180e0fc41e5818709b6343245dc023002a0a6c5ed833282c306340b046ab881213aa354c06b00d201b400f80210d52239447681c704b204ca354c06b00de028400a815316960c5449d46378b26149218fc05d063e25ba31ac0a1003e13ac102825903c604cc68286370c5e18d41d68471137d1a964a482c9036a254a348c40906e1188645f8620871f0e3c263461d801e03b4675804700b6187449282cf0c46338a30ec00f008e045c34886a50c391a4600780ed19d6011c68182c70c46267230ec8bb001e045c45c80ed19d6011c050805d0c46267419e8d1712b61a440c2810d133e05e446382ff0c3a1aa427586ab036d1aa609d805d12da0144010815b04b223c40e380b300fe1aa44be48c7821a22e40538023002a008414d829d157e0e6c21c869d09d6056c0a6825911e20f5c31f81c706060bdc0ea89829177003c08b804312b51a961d6899e8c432bac05380a1002a0c8c1b68b4b021a13aa2c8c023002a0ca42c84047808e003c02d805f0c42045c56946219176003c02386210d4a00dc02f805b0c46231c08b806511ea2b2a47cc18d03ea235430ac6150a3523d602d805f00ba2af4559818d03ea22fc0508023002a061409d81a50aa2146446a89e70c7a10e4195829c91ab075c03e48c7822e017c02d8ae905b22bb245dc621008e003c311811700be016c6848ae8916f22dc16a82d717c922de5ea82d917b11aae0508023002a081424f849d05391a960da805f00b6338420686a505b2045c57446a580be016c08b8aec8c7b0284670818508163182310c00f0c4203b455180468c43003c09080468c3f100468f459187420a6a1aecd1f0c61054e00f81530265011e02f800f00b62664494804706ba1642245c1430915164e036819109f9122e057807e86bb338402f805b1252100420689af136205e4355835d0c3e1af41e3848b131e06d447f89b28917017c02d892902f20cfc02e897100a207d405f8a3086bb017c206805b125226c40bc89af067e033c1ae83eb077a122c49c806b0c42164c29081b5131e02fc620459380be22ec2c9462180be26bc02e8971117607d44c781b50a42164e45b863c8917017c4d7813b00ba25c445d80510296053447a84eb00d200f40598bdb1346148455a81b50a2e263c0fa859c86bb02840c2410d804600541f38a8e808f017c2c989af008e003c02d892900ba25c44cc88bb014e008c00a8115021a252c20589b1067e1aac45b84eb0916127c24e8499053a0be44d18521135a188418081b508f61a944c7844306ba07d4305448b867e017402f89710142235424581f5118d122e245805d00be25c4028802118a2154c64181c71301122e02f802100da01bc4c089ad0916072246ac0a100be02fc463c205131d22de02e805f12e202840288021030a) (ReplayFast.packedGroup 6 0xc3c471892b007a0d04134848b0a2e162417282e7079a11f46a889190c0a07dc0e689208087011402d805d123e1874023800f067a344430f80bd123a010c0c681b5124607d405d88e302a6072448c8259027a18c205dc61f001e050c0eb864106b902be670805b01da0b3c6628174812f011430e8047001e034c05782d1059600dc20680bb0242025c02d805d003e2a8454d8aab155218840da817713ba2a7454c8a93026604ec47c40bb85a20b2c01b840d00b60174028812115422a6c5558aa90c4206d41a289dd153a01a405681f50a4a14642a48a99031a075c46a80ef033902be069840d00b6011430e8047001e22c448d892f06c602ec35580d10d5202bc47140d1868a016c05080150c422d2c0a9892705fe0c5448c82651256034409e83cf05ca168409740af80b6011406988b1008e187405d86ab081a24bc1b183451236003c00f803d015e050c08689310592249c0b781cf04b209542ec86250266145c1cd83c3123214dc58a8cb5079e24aa0b7c04500b6017448f8047088a0d14050891d1a360814491410d80b6017448f8051036a248c0fa85250a32235448e40bb881a016c49783631236017448f8aeb11b202ea069c05b008a1874023800f00ba0144011801502c205c4496891f067a0b3468884db036a248c05f810d17b622ec21c83bd12560a74037832b093e238c48e803d03ae063432280d30c7d043602d804502e224b430e804702c222fc0868d11001e06d449180bf00ba247c0fa833d0142007c275812903be096412a81850266189448d8919077a04f40b7860b055a18ba0efc04502e2011c0b088bf021a016c49682cd0c3a344426d800f036a248c02e891f123a06342758129008602fc0fa833d00a2008c00a81c911c6075c32280d30c7e2afc1de82ff053e19dc216851b0a9606820e4c1290142016c028801502a6024c04789190636056c068892b123609a40b78c388253016c010806d00d2248447181df038d034e0fa82ad054e134c65e81a709b21544303860f09fa16fc28480d3025205cc1d84171808e01140b0805b0c3a003c0768037059e0b4457a817102eb336c553417189b6016c02e8ac1117e008c00a8ab7031a06d456780b703ea05c421c829d08f60bfc195844313d6069c62f867682e302dc02d805d158202840c2863d027623e44f5416180b622d416582cf15c1033e1f683a6808b003c08b8175001e033c30e804701da017408a82af039207f40b88353081a10244a888b312921a944a18d5504ca0114164894505520aac0fa84eb0d5210fc0b04171801e03b4023861d02ea04540e481fd00be016c0b8822d897e0eea0b8c04702ea05c44d48225858e26ea0b8c00f008e18740ba822d022a07242a780ed019e07f41d48281068a05e418f8521036a05c431e81f5044a01a40588c408503011c1a28179001e04540ba831f0a4218740e480ed03fa0ef41d48401055e01440da817105020ff411242818a42028400a8093093a0784345847b134e25fc4ae8443017e01b468d422d81da033c08a81c903fa153c205831f0a420ef41d482af014e017c02d8023062e139c0da849b092e05c423d81f508860eec2628385045a0bf4312832f029606ac2aa8c1311fd07f615780a700460f1c26683e7074e0dfc140854f0a060b1c19e89a902f20eb4298831703fa125c13482fd134914c635982c7014e028401180150d3a0bdc4d28303079e089449b814b0121140e0538023003e26ec4d38179068a0eb413286b303fa1a7417b89b5079e0c1449e8225029604da0fec31f0a420c5c0da849b093e1ae40b8847b0c7e110c0fe8cbe862f18f46024281814e008c20689510d4a0eb44a286b31aa224cc1e7894d05ee0c5414088e683930abc0e483c8855f136c28183530c460aa41648948839303b405380a103920f2c1be83a707de0fb40c3836d0a9d072626d8cc50a0505d600781150c3a07240ba8047001e0abc00781170c3a0724311831709b611740ba827f008e008c00a82df0b32183467089bb075a14c41de8a528a63353c35e43178a6233840ba827f03921174007811705be1664306805d0c3a188c4ba84db008e26ec1d68317077a1adc35e844909b10c5e086817504fe072422e800f022e0b7c2cc860d00ba187445f862312ea136c02380a10046005414d8bdb062e13ac22484d9030a1ac412b80f30cc114c630e81c902ea011c157800e86330de41c942af81da029c050805d022e250c4a78621036a239c4a2803d16920a041b682ff0c290a0602e894300a2100466f8179068a0eb41fe41c982ea011c00780ed014e028402e81c9022e0aa418c82af050214c44a1894f088a1b54366829106da0ef435b83ad19bd14c602e862312ea111436a84710da10a0608b8319055e0aa41408aeb129e33841de8d2b13750a0601180150502332c14e4281822e0c6422180a70142017c02e845b08420a041de8ce119b90a0645f811706320e8427582af073603b402e8051079214c44a1894f0c420c3c473894d19be18d41a085ff02f225142ca82808a63029c05080230c46061431e814d180e0f5c17e4319917e008c00a829f05362f6c665805d05520c5c22289750c46250a18bc6ad01e603c431942af87861952154c9bd0c46254a0e4c115001d05d60078115008e0b3c007861d01da07240ba8ce11a1a239c26d81b50792))) (q (ReplayFast.packedGroup 6 0xb12516c4191459232617988c894630f7c1eb4229849a137207ec0fd045128b623a843a945313a42074a2380a631ca364c34104d20ac2021c3e1008519762da85968c9b1b2405380a1145228b40c5865d06e2288c3264a2d8142062c36480a7014208fc3418371144619b2515c0b700cd28a645a84f70d91289e1438a8094470d6c6664a1d983e051250dc49105f1285e1658bdc940f045c08a895289f3130c11d425d807213e412e477387c61dca29bc4910a6d14c624e8530940b126c50e42a9892e0aa248ec3e5123927e624e863286630364089432f8662139419749eb87be103a4f3c04d1832040a4f2c17d0a69089e12a822693bb03d462e49bf84aa13aa4ddc04d053526e66148c1f18b926de17583d48a6b0de407883950a6a30a24dac07100ee0cd24d6c07300ee0f6a4cac5d3189a0cb2088c1110475247e038809f123d264e20c898e93231a2411f8662931f06bc320498d83862c4a4c4c04d020d07660e181d8930f2a7c4a38ced121513662bb861109b126161478381074d260e5c58b5303ae281a2c9c593038d25de03b8976923b04c448e4981870a131a4bcc1c3049d077e02081de92ef09b4018496b84122e9213cc27905ed25a6089823a92cf2e444be82cb1725259610584c692b3264c5d982cb176d255641183191011253649e84c6928b08ec4a1c0e5098d083e106820f006124f6108893c9283012c63c493f876e131a490c385124124f610980309277267c5988ad892730e2410984c6926f0d645f44933809a0a6c083820b186124ae1f58c88924b037406f84c692471264275492187ca0f5248fc18b02c50d764fa80a901060d7248ec38d07ad245624c891184b224261f584ea920f0e2c17c4661804a1982189c31309d510d621a821a920b2b8449382cf15b9240620a8c988b2313b42c848ff847e211247ec23f109523ee13582c091f3105423f48f588c622aa475c2870fe5239e27884ed0e7920561bc83771029239627688e389e22042330c017020e198246cc75b03361ed236cc68709ea1b6246ac77709ea1ed2463c81309ea222a45fcaff105922ee336823d001d22d6007866c86cf0da41b380a8896712cc5f648b385160e9a458cc6306bd229e57e839691430a24143884c90c717742dd8318908f13dc27988108c4709343114833813a17341fc462f88da18ba3d9c23f0f11059e09581668f4f1054240477d833631523b9c2eb07b11b5600d802b020d1b4602f8c8c8d9b118c55242df8bba166c16f46c584ea0b1235ec2890c491ae640484f511051ade02481068d6b03cc30946b389aa0ddc6084387870e131a351c2e104fe0cb20b5c6a3009605aa30dc0f30c351ac61418c1a8d5b11a442146a981e616da352c41908790f461bc83d08d47059c0b580c101251a8600d802f05351a7e2658419098d1a7620f843e8d270fc424d801d01120a542f3405180a21df411f87f48d1701c403b809f014a2e0a33bc417090111c623887788cc301cc038816a8bcf179c19a4655866a03141b8464589ae13ba321c26d05f111ce23984dc836306c4320c45b06a20af2185c07b061518fe23c84dc884b1094263463d8092030c047463787da022414983368c6b13dc38c4633883e10ea318c4f10f2118963128ca28c5f0a1c652862597fa1772311c45d09b918861f88c2a8c3f10c4306c60d0bb91876220843b052a281230dcba31981185613c8cb08c27087430685748c1f06bc22d460d8b760e6213dc27b0855181e1a382f88c0b0a2460d45ff84e60d3417c4505850e14122fec35b165d179e17e8347066d13be27784f509e213dc45144ef8bce13bc27688348bcf212c27988368bb3105c24145a98b5213bc278876c8b531e9c27b87768b4300b400e81068b2700ac616459189e2211a2adc3870061155e13d82fc8aab03240b4454f8bfa2c4a2a3c3970b76177229bc34f039a00bc17e453188f21102290c4db128d142660484c68a0b0de446e8c250725140e1c48111077513f6156844a890715042f5848289f70a1c60d44d389a613dc27a88a089a720cc279884689170a5421f446b8e4603d444544618ee613d43d94193832607321fec4f70ee90ec60e6802b02650db622f8a6486c702e4656435d87d632ba18fc0570aad0c5e036855a862b0a142d442b38172141204bc353012d0abe063818a85570b4435a42a987c6325a153c4cd194d0a0601c8b4683fb118435041df81662ad20edc3e917bd0726070858e82eb117c5524171815a179a0b7cba1173a0b2c4c241618336076a0a9c47709b904a6261845a821b106c24a843a81a7131411d40d1869e124425440bb856613ea057c46d08ce11c44534097859e22da028c24304821d8a023c45f08da11ac435404590ce1a4c431404386fe0f5a010c4511775003e02d8045008e025c007802119c2246a010c0a701420dc4167805b19c22a9a007c00f024205ec0108097008a011c00780ed014e028402d8023002a010c471814300a20db40b0892d05360d741d0816c80a3003c022805b0086238c0a1817b0042025c076805106ba3314496405187e205b2021c04500b622c40108097008e33140b0892d0b22187c60b869e8043025c0228047014e0284010827f05960dc445a4021812e338402d8045008e003c05380a100ba014401080af123e246c0948927008624b41b6862105fe) (q (ReplayFast.packedGroup 6 0xd3c285850d13aa162c2c4854900de09a4364828104ba0eac1d682170a5e12ec2f280d705d31e9c1e782e88687238455d8342856b13a427282b513a6017c63e81ef04090ad634889d709d2139447089c70072110c1678a3f13b2081428581ef0b1631f4068805b13aa27041d686c88343063401c8a3f03421534289420180be02a401482be834f2af404dc8e10c1e026c4e4805d138e069c4e980e70805069e52c88e08137026c30784450da2274a04dc8e10c2e016c02e805f13820ad44e489d305a2271c0c6803900ce142c2c58c3b034e026c10041a9835200e455144038806275a30bc60f11c2039c4eb80a9156e0d441a789d30c2e2752564c34b06e1015e02b8112958b274c55dc0570b1d2a0e4e989c703f22a0c4704ab182f22a7252cc35114b206cc55d4a5995623202515c0ab00cd115e20d843e87130e244708c4708ae27124e1c0d100de275222bc11b046627021c4c9cf06a60e245788ac487130e244e743ff84d600821c4c34b06e210345624343823e270215ac0b5138a2adc62389d683ef12640f840e78196316202bc0e713a629644ec8057138205e407389d3075a07dc0668ac9188200ac036806f1396275424881cc84030ad44ec40e786a2238407389d700ae270408d89c515e231a2073c9d9156e00b415f8443057a0e241d48057138207dc06688c302f20cfc620806b0012270c4e480e708ad0386515809d800a069202bc025003e080405480ab0472272402b80e1138601ac07280e303ee00b401588c3098e27640bb8acb13aa0d0c1e7809d0a5a17342d183ff07522b340e689cb1412110c2544acd88fa108417482c104d2274a565c48d1595149e1a889d2840308044eb823913922b3419c805701c2270c03581f7069e27644ea8177079e02742e685268403028c0128200959b2adc4eb88e1016a311c4e24acb85fa0be41f183d69593007c01280ab156e02a41a589d6958b271409388e088af115c26341f783ee2b0611c82311382273c08f88e0821f043c60a86c883ef27240fa89cd004a2b14470801f165a27140fb89cb0056230c0e682131582039454f4ac5939207dc4e5802b094a0732560c48f098d2afe0bc89d8957b06cc4ed4abb8c1e276a55bc0b911c12ad6163855c9567046c63489c4832b06540e640b7816e238215ac3ad05692a7e08d89c0935702e451146178c2e271a255c0c714dd100e19e803905b228fc28a85b101722764255840285cf06cc22988e1139a271c01c82e713a60b3c51f850b18ae162c54189cd095211f40e289cb01a22a7a173c03908a60d4c1a88bfb0a66274423e82d5147e142c62b8589038a272c06889d51356099e19d826705cd14ce1a884a8801700841a8802901510026004800b0a652ac60638aaf955e27124a1c0e312852abe08d8a9c954730dc0334aa195e20cfc4ec4a839432273405f803900ce142c61d8aa1139207d45414aa19432273405f803900ce142c2c5834f153f27644ea86c9075a2a7611c89c0951700e451f46178072185a52cc34513b128fe05c806686cb02fc256836494330b3c4704a0980da34721a3c30f068d21de4e1817713b11f2650c85668f0f0964041816c8e131c2443b88730ffa27943e447658eca090411f88028ecb1d94121878693e727cc5f049e3876a131a4efc9df03aa07444f149df93be074c557472590261c1407a87768dc3096c27546dd8e4a1b8407986dc8e4b03bc078872487e30fc419649ef9a4e049c08f8aa0935726ac545830513ad26ae183830113a90426024810892370134084490381ce04ca340ca9f130e28fc4818119123519ce16782c71355199e21d82988ca3006c017829e8c77105c328407b80f618ea332c49b14b118a61bc80f1072901ee31486810cf219cc33281c300ee01c403a807300f628244f782e3025a199a52cc3ed052226d2325c2410486192a307c60f0d9713c427686848c1f2a6430786ca949313dc36348ef83aa074c52c460f8c1e0294014897b07820af245bc49f17e91b5e22e82d1116d1a6611f817d04962922307c60f08ba344c36b86db08ce1a62367c25915f5183e367845d0832183a476c09f040923a64768acd11d2074447749ed80e201d40f346c393da1b0a54dc3a5053d25ee34484f50db5255e2bf85668d9f11744ab84dd0d9d255e12586cf8d9e1b6c236869891db23b44ab81d712f52a6622e8d128c3b126c30e42b787da0a4415b8a04952b0e2c1ea4a9380ea01dc0744a9183de030c0484a7d918229f446f4a8f89ea1dda544c4ed0ee92a1e121876e94ff132426683c694fb0b3c46d41a9831a06a2538cc35086122f640984ed1021214e42884ed10a50c8e19188bc8b1b02cc36483030b1929b6181836294cf1c4407986ee84a708240e1825294cb08d42634a63899a08ec4a282a70225025602480948ad3127421d44fd88ce13f20ffc0b703e6063c01c81d103fe15a40ce4a4d80a602dc0f9809c93e729344f9814115ed297e24d844094b7036c06f83d694a70fbc1d34a4f848e2ee2526c14313e50d26056806685870d2416149f7850a10c24f9c9f7027a27ca525c0290539291e01a807c81ab03540974a45879a0fea521c1d303e607fa321c195038d0d1e1a38642945f0b3c5174a3d803228f251fc12302f62a7c6788986947b00b414e4a3584b21264495434d81c2044a162c34d04e6) (ReplayFast.packedGroup 6 0x1e412c87d505d21c623eac2590e2e13dc17487048ec3011441244d989b2317238bc0790c8916a603c82550b511c4600b8a4a8de31c0c07787748c6308fc3b04587825a15364ee8c1f0a9909863b585350ecd051e11e86fa80f31bc41de83c11386095438886310e2e03d427889c3047e05f444087d518ba15b42ba856f0afe150c2c38b13028e09840e0807903f2079a440c23f01ea13c437d87cf89ea1f8238bc23f02fa03bc27887cf13722202318c7170c611d8612187608e2f1c5c27887608e2f13c44f287a08e231bc41e0825904aa1c4427886ee8e2309541e08259131e1bc41de89c30e2e13c43884717938a13c438b49c5938a13c437b49c58df613c44df46fb99aa16da378c3bd0782270c12c8255138a1bf44c786fb0de225ac37349c5878227144e3ca890eed27161de89c5138e201c3dc824101de1f2609687c8938f13b441580f50b6e16cc2bf87c304a308240968250938b0ef41e0882d102626fc3e285b7025a255e4ab85b2938709641fb49c198ba05f450e49bf94ce03c40778790936f29545038aaa931f263c37782430dcd263e120823f0e09115614380ba87ef0e1427484e3151a263c1ea834f07ee12341dd84550951269e0d9819303cd26962e383d493230e6457e821e931f0e1454689879206131a4b2cc9d12a30fdc5464137826e0f6a4a2c0c918b119ce166867292670bbc54a492f8162290a496c06d14990d061a08d1884cf0c0413348f585b22a2a470c0cb1591230e19e8ab49167032c10248a587da22ca450c3df136d0d2601a834890ef0f844fd409182aa024243ac149050108a623c82288647031419146d1983224ca358c213128919ee26789648c97192c4c8467783a6291a2c9cc2d0b26036c3c34619985e103406783c48c2f19ec5e342df93ee0a1416f44fb8ab213ea0b3c0ed02cd168e20c8a048b2b1ac414185b90b322fa22adca8519fe243a2accb9b0b71112e20984630895154e144837701e2321a2a6c0f5028910ce2198bcf043d15260e681e68a7f0bcc1ea838d0206013402482a888070e94201453d809a2a6a1d5c3ab13be278210fc209043d14de58b8ab9023625b2297c2491771149e0c486808a470b8c259847e88af125422b451d870a2832289c8a110a20a1443a44bb81de03cc37d44498826135425d4435841210d209bc3d5026d111e4d38303134911166228ade880701342d0829e875701e44ef8aad03ae2b0a1c4c07903a6260a1a1c01b0056040a17ec04d0a710ba623b8d1285cf012c29c42b5866e0f8c17e832e854b070c33b40df81be156a140c0db026d02460608049012102be13a82c08007000c057828108de11a44524281815e22a421680af11e9097601781c684a70df41c0898e84030a2421841fd8526033a0eec43b09ce2ee20d4c255149d069e24f81e703e213a429b8332834b0cdc199826d05f90636016801d020105860b080f101e61bb20b0c70f01de1e3a097c72301de1ed2087c10f14662b5c092892c821f043c489811f14f1043e08c81171339038649d80e11552047c4a840e1824e047449740d7899633d205ec2090336094c0e181610282087a05dc0f5016f33541cc409d899e26fa04dc49d087d01be1798b0480af03140474045893a28b2008c105130d001e19f80b306060f3c097853f0a7a168c28e82e5000e01fa004c0bd171d000e02281fd008e21c2000c001138223845128003018e273400481f500ad00260018009154200444e240098012015e56089c88013271c0c68ca9138e063447080390002270400180ab0146046c4e28af1018e06440d089cd13a2274c02b88c517f60ea422180091979015e00080ba8023238454f80018006000406389c511c2049c11989ce8003015c037809b0002142c61d858b139a08e44e481f500ae0ea44ec8345056200440d2409b91c20b3c04e4001939a08e44e48057075227640fa88e100060d140008173138a2bc450c81a101c2001c5c485588003000c05588e100a60e244eb82cf0a4600040d040038006035c05d406f8772274a001c0031396026c4e9805f18fa026c29340038712275c087809b13a601bc00189c903ea238405b805300da282462884430a1e064465089d0832300ec16a8a3e821f035c4e0833911c2276419f8ab313ad035e04d8ac481772afc4e0409b813602761c489d681370a940378003139207d447080b715060b3c19e80bb0886026c4e580750152016c4e08abf1386014c6288a230aa6027204dc06f054a2a0c04d8abf138229bc03988768137000c4e4819100da0cf4470806f03ea02dc02986188007000c4eb88e1188e2aba001c05d11c20b9c4ed860f05b202a41a889d3069e27644ea8ab1153a0eb408786c90006165428a81a080df2734037809b13b606d41a189ce80df274c037809b13b606cc4e380d7139106861678a3e81af23841c489d7156e0b3c0d4406f8136276c47081a7139206d44e789c700720ad410089d30892111c1c4820513ae073c55b82cf067a068451f89d90a1614342c58c3b0b121524140821703ba0d3c4ea806f04d21b2412e83ab075a14bc25d85e501ae320c17441dd8886230c2548499175a13ac0ee89ca84030d442218200856b13a427288e10136276c4e38039036a273c0d389c9056a0ce41c489d7156e08140e781ef03820d0c4e98449088e0b3c51f81a113b2))))) (q (q (q (ReplayFast.packedGroup 6 0x8f4219c24919ae1dea1b9c6bd1a161eda175c75d0df612e41e0875f09ea1f8c3f3828906ee18142dc85db0aca1fbc25187f115321af2030c3e306e612a41758773065e052c03041478ec21bec219845d0e2e188c2c3885d028e1dea2c3c6230f12117427a8763028f03cc0a344338df61a0c38b866f0b0e1d2c43287f30e821dec0cd820901e608fc219877d08261eda3a5c74b0e5f13d43978763033603cc219841508261fc425187ee8b0f1e6c26488b70cde1f1c3f9877b0b0e1c1a3e3c66f0992127c3e3812d09ea12e43b18bef00f21f9c4ab8cc08f8f132445b84f50df1161e11f817d0b0d19be3cd866f0fe61b644f287068f6f21b425188688cdf003c27a84b90cde0fa436c86f90a6a05ec1b3840e8db309241058c7e8d2b13dc43044b989e61f521c9c4b907251a0e3db879b0eba1a0c3b082e305120c642dc86878bca23e2341c68310da13d43f846838f6e1a0c3f287d90d071a0c251875d05121a1c42e885b0aca17742dd86050fd11a1e3ae82890d06128c3e3875d05121a0c25186d88d07128c34a885300061a0c343828910ba1f2c43447d589ea1faa343c7d50512159443186868fd321541e084f310b11f6627a88508fab13b443547c78f8e21a23e8c86109ee1fca3e3c3190b72176c54c8d0a8db30de436c87d109e613d43f587ef07821f1a3e8c62309ea1fbc3e5c8631a151f1e22f87c709ea08243b147c7882629c427a84d50fcd1ede42684f50fc51e6e42e878989ea1fa23b0c8510ebf13d43f2475d90ca1d2e27a87ec8e2f1f1c36cc4f50f6d1a5642784ed10991a1e276885e8d07219c276886486db066c1b6467d87c60bcc33ac06107b119c61ef84c1091a0f52336c37f099a010c43b848d130d196e2638429801e10a232bc2890fc9194e24d8c048c9f2524091811d121a0cc4493464d9286044a223c44711e519261658b8089fb105c27e41279262049c5554619823e04744a94559899a13ee1f384ea87e70b2c5a040a7850e104c27d405f87e613aa011c4cb092a13aa00fc3e114b9005602f8184801f007c11e800f00460052046c259011a127c0f8405f84b21274495405d8b72104c5cd401f802a13c400f86d880b727bc4cb401f802a334402d805d09ba08ec103801f004713d434a401f88ba003c32683c1078611e423b801f047e196a00fc00f047e194c32b864f06ee1354209828714e1005645d801509ba1d7200ac6830e2e11e433e805f0c9219b445d80a700ba016c011801f002a034c32683c10786041c33a829f01e633ac67e8619144d0a764f78927014304744a4405f9176028402e81b7040a15643a5868704520284102805f093e1d7a02fc67d0cda22d434180a70142017c02d8023002a19c41b7829d050a0d6461189048ebf028410282550c3e34e23aec6870e9713b434147198826115238bc4ed0d0d1596209845f086102f62ea85df0afe15942bb80bc812f025c4de8a1717c919ce3218492812f025c33989b28e2b0c0c0b841f783ce01e40fb8192817f1c5450a80bf14151c5605880b3175d07460e889fc8e1720ac41a83f5103d1bee37d87f309da1fd237dc4f109ea21c2379c6cb12f51ba641f84f511511b9e5f583a6871b0dec403438b871a0e2c0184445988a11144f4830715dd1a6623c8d128137106c04d45758aea20fc11f87ac8cbb0d3c50d406b80d630f231acb591402074c5af461f899a2d922d4c8ef000115d61208a86884310844f1455984aa309a036c06d03e63142291c0cb06e1118e3a584f30e9d1156144860d04010f461bd812d0a450b6e60d865d05b5098612c870509ea1c8a05dc37b07ea31ea03cc25900f21c5c1e880bb04c218d2203c08703cd098603c8717138602ec1e88261080e1f6411f80ef13962252203c4f707a102ee1e884f7138601e412c8255077e0f4413084070e2a21f43e88859047e115405d8890880f0efc20386f30f9603d40c481050d31101e203870b01e608fc37d4407825a03bc11f89c087a309842ba871700f2270c12c83d10f7a208c37f883710620efc404837901ea101c4178479028f051c26e440788261fac23182870ab20e5a1e8c9c304b209842ba871707a220b437e8827077e201c20388250fd2104c07a8463050e187a203c3d11386096438b882d077e201c3dd86fd04c202ee298847904fe137411e80ba87a31c5c1e884f310950f4627983d1077e20421e8c26104b213cc38184f301ea16dc2d985bd0b8a15143e1812d1852101c1e8417f82fe14d2130c07904b2095413085a90eda05f437445a982fe060437342618b5201e44e1825504b20efc13084f70ebe1ba438c879a84c31b9c130875c8e3314d43c441a589d2139c0d245758aea01e4277457593721f5438c876100f22714077857508ee0efc26e8147101115d64408c5d0aea150c0bf8c28938b1d8438c89b90faa271423b84dd047a272e62e85750a8627260be8c28938b1c6407787d4937301e44dc84f70fad26e63de84f30f851f5e27a87d68fab01e412a87d50ebe13dc3ae4881847a054a3eac71900f2270c12a87d50eda0efc0bf82608fab095403c87190ec20efc27b89e50f111d8638c80791386095423b8045077e137411e87610faa220427b87d0910322044dc845509ee21624dcc4f71121220627b887c8ec309543dd876b0fd21d8422a88068fab13dc3cd47198e2e) (q (ReplayFast.packedGroup 6 0x2e6403181a08d1b01dc03883050d1906c60d888848e870a14143874290cb227c14388828143185c3f580a08d2300a414f80710d1601dc04f80a50d220cba431c097074a279a430cb4d059e2d1242ec9b70242046c51b485b9a022a041658a8490b30d1419f89ae8c6b33ec48941ff91d218d416a82cf17622e640ff8b668c6b23a44ac816f03fe18d242bc02d053d21561908d3490a3281c498445388a606da3fac7f512d91f9e48287e710a1214e0bb81791231028629580a1023a21464578928909f0fb419a40ad9356288c0568a14909b115c2c380e8902b0d2c1b747f596ea0b3c5bc4225935208944d847f3809a09aa324c04d053d18665d58ba90596262a093c619024d0aae15586488e8b00b400e81028e53025c03046df8e521d1436f85350e851fb64af8963058e2572324c97512de0b1c4b842ab85560b541678b7e855719245c240978556025a3f5c11f0fce2412050c0a112091f9e16a82cb15d10496092811f145d185e30b87e71a46267230fc49b0c3d1fa6261827c85bf0d6416f460d850e183465247e79a0e0b1c4cb47e3855a17ea3ecccf717a114f6026853d005a040a3eac3590b291f46078873388be1c62290c52112a5199615682da854f18142a282a68c27199414886128d7b1cd439983790d7905161ef8675069e0be40a2802d02651a8e2eb85e919461a8c47c41ef80ea01c40f747cb90221fcc4008b571055195e14286568f8f1c3c263438d902a0e3204ec49d01391ede26b84ed0dae207a3c4c07909d51df624e89088ef703ec07b86048ee70adc50280fb01ee1994302476386b61d1a152c733101a0a943dc475f921213ba30eca050cca187415b427786a209da33bc9f10c8114fe056867687470f8c4994381870222920acc159074604121c4c3e30a7d07e60fc8388801305cc004400782ee001a27ec4d509f91d0627687408d4b11d4352475d839a07ba38bc10b00851c4e5f784ee8e1f13144818a30854301341504685898e30c41cf89ba8113022402744238416091c0d7823b0d0a082c12381af084608ea1bec1af047613b41be86858eba044a1bec20b048e0df41de8a490d091b5e1de84ee8847133c1db8b7103790df61be84cf054e109411584230e0d0e361c688048d5b1c3c54b87128c83129c268463381b6041a309c4c10ec6181222cc459037514ce1ef8632864703d430942d3864607c2155c6d70556268c16989ae88df132c232c49b17dd06c6141887882d711bc232816b036214ca319c4c1134915a612c80d68a67135c27884ed0d5a1bea238c4f10f8511960b5844189ae0f1a21ec4ed0e2d09ae492810283bb1064664826b0c8105ae238846f0ee605ac22e8465048e293c31981dd09ce1d7c260843c846306fc11881ba887b14cc1dd416b82d60ef432244338b8e10ba0b5c46f0ee611c410a843d08823284281898909520d2c1a78355185a140c22e84330ef60eec2608a1f0ad21394273840f02d611123bdc233047206f2220c4d7079510ce24d8432887b1104237849d08e21dcc25480a306a2081422e843d09820eec11981be888311bc22e844088e311bc26b845d035e011451684e5037611a64598c03081e13ba232c46908ca11c2234c77b08d21eba319c63309ce293a3b9c45d0219187620e841f0e0d06c620c860f08ba1a9414b828f036218723b1c0f714a518ce22e86330c1e091c1058bff087608ac20e870713751d861cd84c68ebf10cc3aec0d90ba110ce307845d08820a3421943db87be13aa09bc37f07c204dc06d83da8e9713341bf84c68c3b1334175861c8e0f03fc383433395ae046c4ce42e7865a0b9c199446f8df211bc030474189e21dd2397c24304821dd238bc4f10e051c1e07c80308df313b4278883c8dcf036411d469b8d6225a234ac379114e3172301c2750c0512ce096837b09662e9a10fc19b043d1a0e24b861e8cdf03ac0fe8030888f080c054444581460612182c445088e047c182866f06060c04507466f977e0c1c5094447888e1a6c180830711ed0c1650a8bcd060a2f0221ac19b086912e64b0887680c31bec03083c309721f42129c4c104a515862688373015203142b0400f801e1b9a1c5c00f0715188e007894481bf003c06f44d1801e1342005c00f0015039e00780e68c3b003c4a64605801e27fa2c3c00f12ed083e007820e86cf003c1b34545801e24f21aec00f06b910ce007861c884f003c5964387801e233a1b9c00f13e902a600780a88063003c01842eb801e2faa124c427070d051e57984db15a90516518890707b101863b080610fa212e4030c2eb0df6051c1f183c10eba09241b987f310ae0184383817d01e22a5c2dc85bd0bca15140a2812b07b20b8417988f910d9018637d814705d60f8c3f984dd08ba0f042648717116e01843a0877b041208fc0cd877d188621b409582f307b10dce37d814705d61d741e0843306e6003c1f189f109ea1be40788a970b7216f42f2854506ce27ac0bd814502560f6417082f311f21fc2219c1470e2e1bec175875d0492137422e83c1099222dc3978061923a095c00789f1184e082c1b382fd12d227ac229806084931bec1e08717047a0924219885684931bec38b83c104920dce27a87e6849308f427a8cd704921d8a175c6fb0e2e1d7417588510a261fcc34a884d0782215c1bb86050b72176c1b9845d09ba) (ReplayFast.packedGroup 6 0x226a078c0f10d7905be30e84cf08ae106c549828d052a09ac115849b0986122c1074127893e1c4a085c51d07460e1459340fd873e0012078c70501e2204a070c0c7036d001600280df84ae293a009c2290416133c1a1810a800b06a40028247099e085407e801301be08a426e83bf00c20a6422e836b0396082c2cf896501c202541a18745085619ec4f1893f01a6049c0d981fe81bf03f42774013800a091c00983f71771004e123820b000a03f40d084ef077e12942678249057e17441a181c7053201841b5847d00f6085409a80df05ee049c11c816f0025037e3a282bf01fa0624123800501be0a64030836b0141049e0c4812707e5037e267841b092a115c06f862881fb091c07e84a90a0211145148bb881fb01ec1238005078206841de820b00062ee41fb822b01da03f4133412784be185a04ec09d09ea13dc44f40ff871600c204ec82f09e620f2002c005013a05140708717078902760028247099e02740c4820b01c203fc1148b0b0a120dac03083c5074a08e405040ff89de027607f809d000a091c267820b0a1206b4070810b8e8a12ca07fc24701fe082c11340ff800a027412383c3099e128407084fb01f203fc1118509035a0cc413a8061000611ec093840d10c5038612385d0813b027411483c6813b0f9c04e8247149e082c2e884e701f225a407f80f9045201ec267839d074a131c5ff8605036618e433586470d861a9a002c20b048e133c10a822704020f3438883050e6203b404a83430e8a0a8413d84dd161611741e28061080214cc1ef810b04d6131c1ec803306ea071c170869b066206cc0ce800506a61034070818f102220f440f8843050e19920c7c18f05be104c39c881b0ffe20341d583ad0cae0b6a0c7c80b031e206441c87fd0506165c49b419d878a100403083cd042a001420684f5033a144c4f7864f132d067643c88850e3606c42f38758831f16d42d283950e9a21cc185870c800b185c3f588e9044a214c3f6885907f6172c2a58005033a1d0c0c7897e84f71c4412383050e6201ec076827b048e089c288430588ae279c1154201848e089c267873101da025438883430e8a302422082a1038e131c208855709ba2c2c22e83c500c20cc411d81b307320e341828353081a165416f88110402200216fc2df0ffe1fe405387f685bf0b7c14289ee8b2b202c38488190b2a20e2182c6170fce0c1408e87eb11d21b7a182c0a1060a111417b4557848e089c03d8556873313d438f8513086217742a185bb07321ab43e689c910fd1c7e38f871a8e231cc412384cf01f203fc3998719004e027c13a818506620184388881501411cce39883a508ad1cc6123822a8e3f1f6c44289e5112d1b2e0e182e30bb11af64108a9710251a7666d8ce68bcf05f464345578a2209ee13d884a8a2313d4391817d0a2111a638f845f0e3903f607e874e888326ec22b441d87d613ba13dc83f108a200c399881281fb13d4382884510061f44409401b803a006c25281c705ee124a03dc1a9084603f403d86bd149e13a4273820b048e31fc2e88441087e107413d808f8bce012402b808f065a028c2ab444181fa135c03d82470ba20134105861d18fe133c3f981030e0e0e7e30e83c680f703f4123807b149e1744273869d087e13a426b839f08821b2c11c8469036d1b2e26086ca8e0f130406c86cb84ee0eea1cfc41d0d961c1a03dc20b01fa133c61882470ba2013435e8c7f0536133c02680f9073e1c5c263807b0c091af607e82470ba2082c63f84cf08ae106c0d0861d0fe50686267820b048e174422b841b0d0900e601c81a08ce704cc518457d8b52295a1c7cc31071d037e026841b15261a8460c80df0af918a6267822b184e13141fb8673094a32da2cfc4e9177104de26780ff01f204da03dc4f100f514264b48c1d0d3507fe0ff87310e6e1af439d44b3885614221c5c38b0b3d0976214825d00610df607f80f90e3109ee26b87e081fb082c123862906fa03f20dfc2ab037d04de27484e704f610ac01884c7073e26d207ec6cb0fd2091c105862901fa174407c813709ae14ac37c84ed11ce13c423887b70b2220ac38184b3100114ae2e880ff149e03f410584cf04f61c1c0d6847b037909ee273828b0c2a213c02b88cc826f14ac3a5813712d206b413d47e9848e18a410584cf0ba203fc07c86cb0e3310a42638a63035a0baa314c20b048e31fc314438984160e241154629884605ac38c84ed09e21be4471882b0e06210c31485b90bb623ac685471982d6135c27784ed09e21be43ee867d11c61c0c421880101e21c62152c2a5101d1f8627787dd87be258433a447189da11c2295c3e112c90fce2958bd705aa0fca100c2890a8e08023a9c3ab022e23a23a7c88711321f7438e89e5107d1b1642e8851122d14f61d2853c8c7b11d4086457b836e0aae31e820501960cda13ac275181e1b120d1c9470af62ca20cfc4c50fd100160cf80050345097612e82aa8b3f0bd413e445388a606fa0f4ca9103d1161e0e38b048afb115c24a85870ce515ee1658b2a8a2314443ad45798dc61cac3a7875702fe1d4a2a9c88b0e46227429a87e08a2321ec44587231152154c44742ab85e22c12133c87b115222ac38c888a824f049c4d08b3302362b6a122c1e703e212640ca416f8c2e0aac122857b0af215f42cf8c3b0a22320c0b7826712fe))) (q (ReplayFast.packedGroup 6 0x9fc14284f3072a05d410bc4f50ed905d6209823f102e208c26a837b04921bfc07783990bba17e410b817487330dec15684d50a86170c1d9811d18521ef2124c23f102e135424b87bd049208241cc85f8872f13cc1c5839687330ab426a823d09ba11742cd85c30766047c16e83530c4202a207fc19f017a08f426e80bb085a018422e800501fe0e6414284f307290e6668585dd0b3613cc1ca8937072f1e4c11f8816872b1fec11f877e833f02ec05e823d09ba11dc002813189e6081a07fc4dd078a0dfc23b8b0b0056001407f88c908060a4c1a6819f0262149a05dc42d017a08f426e806108ee0014170838301760f0c13d835c8177001405e8383047a137423b82e108262c2c015842d00c211741e2830b09ee1dd41c5827f01fe1c2c415837b01760ebc10b85c10bae1b3207fc0ff0cd90e2e15684d51a1617542e7844a871302ec10487c287071e5c11f881e86fb200411f878481ff007c07d80f7085203fa1aec811047e1e3a1a1c377062b151c2b2430b8f4a08fc41a42e1908608fc3d742a38f662022146c827047e1e72133c80d047e1e3210fc779047e1fba103c831047e1e8a091c783047e1ffa05ec1e9000a0a8405e82a709de048c10f82ab04ce0b7c1bc820684cf00140f4835505c2014414382a308da0a8210fc2a709460bb41508051050e159427a85dd19e61dda103c62f00a1048e1e380bd89de0ef40f484ef017a001417882ed09aa104c17e82a1051a048c16f837b00a20ab42fd8209151d048e0f4800505420bb41bf830b141a21dc028876505c20d6418a40bd83d2001417e82f109de08f40d7802b094607341558415040e0a840f48005055613bc25380a905fa0f9c11e812300a211b410f898f09ea1ddc05e8305088e101a10fc367094e02a41b982668247001416f82ab082a0bf43b282fb02460f444c7412385be0b8c17e837306ba0c140e18ba7164217ac27a85710eee048c10f420786fe28c443b812b069a0b8411d847f040e2e1c2f7430b84461f72133c085034a05b40b48267185909ee143827a860b1cfc11f872685fb18c43e242f782be003a178c799047e2082176c845047e1ec2146c2a1051a117c47f42df8f4208fc41642ab88c208fc42442a7902608fc3c842678426036413342a191fa1ed214bc65f0d8e1b4c35d86970cd2104c10480bb0d8218b435782870d6502f60cd80bc851f13d4455428d8f6a117c3d8427b855a135460d85b90bc2112a13ac4f3050e2022135c235036d022614980888417082c64d85d084cf06bc11d408b8116003a12fc287050a1fda12bc01700520a7c4da4255802e1a420cfc2eb099a00c432d828b05e22c2c0cf421187d226b445080a8805700ac10881ad12d1093663283488493125c176834b07e1059e62e81670acd02f605e8b9e848f01e412d416f82de1d72121c289072d0906266837f0a661f1a0eec42d03b908a61c0866e814f11b405342058b2604d20eec28500c106ee4ad82cb16c506762768160826f006c022801b026e10642658475035e1a940ee8939033a027c10281ba826f006c09b823d037904de00d841902d618f45168475035e1a9427281dd08b617fc09b41bf93020e140df41bd88ea06bc0de401b83d219140ff801b000a0fac2b4816b1a9e18242c084ed0b2213c423888e7131a1dd2113c501193d088e1f5862d06fe088c1ea8225869e0dca111c50113d504de2178136803707fc26584d7092a2a4c22b841b121209640f8841b0996006c1e383850432063a0ffc005035207fa10ac24304821dc2100c4cb08ae106c14b828f0a8a1c641c184c683ff00140b584ed09e212c423887750de213620f8c297051e15143b0416f809205ba0f4c005035106fe11b83ba83630f7c4a8818e835313b439741a189821dec529419d852e0a3c153418f87be32720bfc0050e8105f627481f08037125422b841b0d42306400d81c7109905be0e681e88107020c2aa41379a9e18242da84f109da1f2a093c80310920b8c416410b894a02a207ec1c101f30b84074407b87ce2612009c41707a10016211807b0db201ec009824d077e049c1a181a9038e001411487450a7a018452784e709d226542bd82ab01f2012409b40f987820efc267820b02160cd417080fd01f2027427987bd10461bfc404812d0a0903f61e083bf031208e407e41378a06040a07ec4f50af223a427b886513dd03e640887c30e0620ac0bf8834802701ec36c80fd024e03e400983c481f301ec10581a9049a08a400280f912d206b409b852e802701ec12683c301fa1f7400985d081fb03f41e280fd00f609341058005092e133c1f6868b06fa049e03d824d0ba103f603d822900c22c2c126820b0352001424b84cf07d20f0c0ed83670ba20bf419883370fce185c2fa811d07e5037e1b38c0680f7037c00284cf00f6095409340f18f9e1f1203dc07b048e00142e88a4f09ce13a429e847b037d01ee03d8247000a133c527849b0c3a05bc2e884e907ee1d14078808f087d03c614a87f30e0e040a03dc2470416001403d84cf0ba2293c27384e901fa067407883890fc103c63a28c09098e10440be84ef0e9e03c40c7843104fe26d41b381a082fb212c391817d0aa506863a7818f01e210c413f8c050bea103a0cec07b048e00144bd852a81e317742dd84f501e1063e3a7846908be1f7c422888913ca) (q (ReplayFast.packedGroup 6 0x5920b0c3ed099a004c0b082eb073a0e6c30b804f064e1b820b0c0ff099a04c412d8682826310ac532408981f60222093c2131841047e39b81810ea9006e00d809b8522297a028c2b70035003e027800e804f2dd41a28b7a8027001400980270d32192a013c013004e19fc11f80050cb1004e002809b0262004c08f805100f2132c3be40518262004c04d807900a2047c237813680a3026c09883c10232049c009811f093a132c04d813107821d941e0898f002601e41de8051020a26fc153828306b20f6c09a82fd05be04b45208a3b01ce0b4a093c013023e026c098807908dd047e04d81310782009c2ba40bd899610dc0f840a7899222da04dc1310026029c265849d1222004c053811f026e04c434c804500a202f408c876505e20d6423382ad024e026c0cc827f05b60a9a093c1190556105c27e85e30bd211fc27a8145024d047e0538699078e04c41f48291056e0d9c3298c91081d046639782a0817b085417640a78262009c11e80bd023215d41e184dd05d2067c22e811f02c2029c3ea806082c3009c2ba84c9002622dc01381310aea04641e182e9034202f208fc839047e1ea2009c1a9047a047c0de80130262047c34c83bd05fa0a8418282ed054e05843b2805108ce0d6414184f50eee03cc4c88cef0b72169c283830d03ae12ba0b0c4cb07d2126c2378367048e103c2688c49069e2f9a009c11f0d320f1c09883c311aa08f408f81bd02620f0c15084f5047a04c41e1811f05e200ac182801305fa08240b081b907860bb426a82231092049c16f841703860dec24141b9823e066611e820082c30f9c24d829108de0d9c19b863705ed004e098811f047a0f0c17682f1131e05843b2824105be0804424801305f9058612d846e823f04c4013811f07821eb41e0802702c1047e0dc8199023e009c37441bf86ce27aa08fc02705d202f408c819f00c204c4013811f09ea1dba08fc4f506ee08f426e845d004e20e43df80f3152e135415682090b7216cc27f85990b7e105c1d9883b023e042c16e80a306a613420dcc02703321ba401382e9017a04640d0c62b020a018458584f50ede202c41c8cc106ee135415685b30b7e0ecc08f890e833f202c11f878a8333009c09883c30dd105d623a899282c308fc41f413189de1a64013809c823b10dc0d041198f2a08fc40c40bd8f5608fc41e40a78f0208fc3fe4001800216a40eb8a68814313cc0b0405f847a0a7202ec3b70431009e002805d0c9601740528029004a005c013800500be0ba465d83c3095210b400b8029053e0094083809f014a08f41e08cab03b62054098868d02321f9a02fc23d02a6017405284a900ba027c0c580770992009403a8005085a08f405084990d9e124c26184dd017a25a41df80a7048e095402f40bd836627b2050c05d047a23b405081af08ee06e2050c05d013e062c0528029004a005c0398005085a08f405e891f0806041c5dd8371077e018419880a0817b001412d805d004a005c08080a5013e00a4013842d19760dc403080bd053e189c08e40bd885a018402e80a5013e0dc400b80270052009465d800511da01c403a83bf0d0632ac05e82968263027c0ed8815023a1a32092c0ef0dc904461098110823b216c31a40ff831a0e0205ec23d021e0d6c092835911d21d1a02ec005085a08f405e805d01fe0f0417484dd077e018422e811d02ea13cc27a84d302621db20bac4f305450476185835d05c20a1c68585dd0b7633bc1fe40ff80ba02f4002842d047a137422e847700c205d41e1819f023a13d407f88050ed204c6079860c823b001402e80bd047a137422e8477085a01840ba83c3033e04741c584f501fe097c27e83e906ce178c351849f0331047609884f50239067e1c1835d04f60b820ccc5d70bd232941524175817a08f426e8477085a018422e805d000a06642798207082605d427a88230f7a205c3b6837b041213543f14199800a02f411e84dd08ee10b4030838306160b84209819909ee20ac1c48774833302f402e8175847a137423b84b9078904c6230823f10810476133821f10361dc414380f3194a0ddc2a340ff901e210440e87f108c20a1c079834281771324037c4c1098a1a6a02ec0bd000a10b411e84dd08ba11dc030806f07820efc05380bb00ba13d413a85650bba16ec279895480bb0c2c1ae828709ee20ac3ba805d0d51029e002823d09ba11dc1df83c1085a018422e851d014e0f9405d841301fe097c08e85650bba16ec279880919de1db208ec35d02c211541be40ff89ea13dc18540bb82620b82053c4c90a3a10bc21985d3037d01be21680bd00c2001405d80ff078601bc053842d000a02f411e84dd01fe01bc08583c308ee2c2c030845d047e047413f828704be201424b8367055a188408284bb0ab5029e27a8767014e1da2091c4970cfa021417980de823b08fc685838b0bba33cc402406f81fe02f411e83c3017610b426e806108ee1174264800504ce0a1c037828d063213d42dc87710bb603cc2188ccf08221ce43268a350f82041438081350a6a04b408e8a2080df10b405e823d09ba0184002847701fe0f0c133810b015602ec22e867100de13d43b8406f850e12d42f9847d047e03cc67787c1132216cc104819b033215fc12781c1062e01bc2578359024503fe05d80bd047a1374216806108ba00140cf80ff072e) (ReplayFast.packedGroup 6 0x9b417c847d016200342af40c9809a25b2035c2ff060e19741368b72809b05cc0188b79067e040c05580a3009a16bc2e5835f05fe0c0c1838b7716e6291465b404d82f600c45bc8c4f0a6e048453080d906620ea44618b73009a0e940d64067879a32da006c50f007100260298b7516f600245bd8b7701822c5c0b980c316de25b40188b790206028c0068b6b03e60acc22184a901d20182006cb7712da00c45bc800d007325b401c8b4e801b09a40188b79067e040c05188cb0a16162c63b82b108860ea41d684a91572123c326400981822c5c0b980c316de01640188b79067e040c05580090a161454287858b0b6201b4033835f16d6098c17f865c8013030458b817301862dbc02c803116f20cfc08180ab119600241af82ff00d62dac0f9806d001a313c033406b8c2a1972006c0c316de016405580a3001a09942928b7318a60322033c10300622de40618b6f067e02ac1af82ff0b8e030458b817312da028c46585ed088603445b5892d0b9a0fec1e68279098d00260608b1700b200c45bc833f020602ac2d785ab189e019c004806b001a14dc58082b107520d32033c0c316de028c46581f316d61244033861505f1019e4b6803103922de2029c03116f22dec19f805302c22ddc13982291406030c4b68b6f03e6019c5b585af0cba143c0e4c31b039108a65bd896d02c22ddc0188b79067e08fc5b780c7162e08a40908a60847f040c03385af03c7143c1a4416180622de419f81610b5e143c0f142298a6e088e1dc833083c700c45bc896d03c62df447a8b4e83c700c45bc83ff039306445b94161820600c45bc80ab06be0c0c1808a0316e6030c1118b6e80a700c45bc8b7b067e040c02a8a03018603044b68b6f00a60d940338b7d16ee0ffc0b08b7280a725b4029803116f20cfc05585ab00d614dc0e48b0080cf040c0188b7901560d7c17f8c01020600c45bc88cb06ca2df422885c713020b1202ac03116f22dec19f81030156028c0348067157201540bc859d0a5a16ac2c2835f05fe0c1c1818b7316ee30041e683f907522312033c03116f22dec19f81030156028c04f81e3162e12ac4b68b6f006a019c1b18515060e16c45b9822386ca0ffc5be420b92da00d40188b79067e040c53641e380d200c45bc8b7b067e078c1d4820b0012014c4b6421183ae2d3a105c10300622de405580a30b560d7c18388c516e5078e5bd817300d200c45bc833f020602ac105859d106616ac1e6835f05fe0c0c0f1420b82060ee4347410380622de40818b7d05b225b20f1cc0116ed040e0818031014611440f1419785aa25b2081c0310fe90326136865d05f22dac23e80b1838a2d3a018c96d00a60314501803501922c5c0658b6f013e232c29b812114c20cc406c83a907722dd40138b7b02e6040c515850b0a1e162c058855d05622dac5b9826300ba065c0268030820725b40648b170a6e04845308331077203644658c6f009a0e94368810310aa26220f1c96d16f21fd416a8bfb16e507365528bcf18b5026e0e681e30d32026c10541e3899612740e68a5f021a27e427583290eb907360f18211083610dc2658465093a01141f489b5083e0d9c0e6865283c711e40f180790791078e23c861f079507360f181cd190a12a41a7834b1199087e27a888e842b11ac3da4211940a11e426584ef08ca082e03c83c681fb27742b685c50afe237407e897283830a3c42240f9838203e41e94207861e0dac1e1829883db19f424f83e9097e138c1eb821106ce021c1d889eb018e07b2100c3a5131107f6535863302d907c61cd829e800300042be41b9837207c416882cd129d07c65a082d91295076e14a84570d2506f60de86fa83b3153c62e41bd8d3201820ddc4a7015106e64308952835b082c4c441a99336267c1e78934824f049c16482d7129506860e181d90ac61e9a0cccc0d058623ec196418d88a22c2a058c0b100d9058619d83010c0104c61888312824f2cd4168894881f7185430340f78032215a075ccb918d502ee528894f022e2a9a053ca1111e20b2c507408b942223c41678a14811329d448582cb14e5003e00782e909dd003e030800f011602241e4802b001e004c05d8b0b078a100c07d80f7066200c427c827d069e018430b8523036d02260098089161601340db88e10c2d022e00783c901760f140458a53014e28f408981b7055e1a02053c0bb014e0e040fe8545036e08ec5ae8c03069a058a045cb0b078a0184009808b07da0e841b5861681170f1400783c901760e9c0c4808b147a25a411b8680811702ec264802b01fe07f401881270d06096c0db8203021502260c681010a8a1b9a007c1af00260f24264808900c22c2c26e83c50366003c1b5861708060e6c11c86811972062412c83870489003e0d783c909ba06cc1e284c9035a029c07f800f073a04c411a84c70216123c203400f835e0f2405383c5099206b4007839b026219b409a808a801f0fb4007408b85260e6c0188545047203aa007c08b001d033e3ec899e81130f2426e83c5035e06b400981b300c22c2c044836b0c2e100c6a682390d0232e40e38387021e1d4c067835706b21d5a067c7630e91022658580610026058404482eb0332033c30b80f704ba140208dc9ef02360b2c569419f83762d820ccc08905d6133414584030a8a04c4341823904520534340416583e6)))) (q (q (ReplayFast.packedGroup 6 0xdc0048031078200ec264864d0d0100ee00489eb069619c42544037801227ac4f881bf01ce14cc01b83c70e9608bc1354037801227ac4f881bf0a660d2c01883df12ca063c2b084e300b900c61ef8a5b006e00c40998042806f00244f583df13e200dc1ea8a3102a20d9c11385d305ea121c4848c890ab2132c001847b1376018446088db0596235a01bc00913d60d2c09d83df13e212fc26084c506fe0e14057803702a2053c66c836701ce02a411386850156004c23e8495091231b403083c7000a07f4019824b0c32029c0cf81f900fa145c62b81c512cd00de2628385097e02bc1bf84c1001227ac09d83df07b2089c06882f3090e242412c815f11661a14009847d0c9a0f1c22b80610496068c30c80a7033e14a428b811b18ae07144be400993e20f7c01b8009029208941ec4009806e00141ef8a5b088a04141008241001212a201bc9f1007600dc1b9870f03620f1c1bf82410e9619cc33e82b7183900de01d834f006e00f61aa83c6807710344f883df07860f04585803b0ce21294085812306e6109c1c3870f0cea03442438c89007a199c21d8728807b136c11581e704b500ee1ef83c1081a1f74254891d069e0f641ea814d0296131401d8c030496344c4d389688077344c1ef8c8909520d3c1ea84c507821f7448e811306722c2c009845d09b625a405f819303ce00ec34c84a080770f7c1ea84c502760f0c2648401079a0bfc237832f00c214e4067808b006601fc28b85890b920fec0bc814706822b4a01ccb45167a0b2c4a94037869e21da01aca05026d0026154837f003e00244644027822a24a2006c12d01f9002602480db029e0402003c00716f200346238b16800f014c0068b170012062c003800d162e25b405c814b1602056c0ae802716ea0cf402c800911962dec2758177006a2dcc025832b03ca024c01c8b6f03c2143c0368b6a806b001c0068b1702aa29844b68401006e009c1a987f516ea0cf41b18301070e0d3c5bb4027800e0d4c0068b17119625b4013803514c202442fa849f0076303418e8788807717d404885f7191500d64b6802716e6045c55c83b902e2044c01688cb00de0b54160869f00c1009e003800d162e00244658c4b14c2045c55c83b902e20d340378c0d11f62dec58083dd16ee113c1e78b7d02d60b6426e885e800f00ec5b980071572232c27c80050d6208040d6896c800f280c00480270662044c1a68a61004a0334580814116f6001c01a40278752280c0208a61007a014c09d802707722df4307800916ea0b342c6803596ee0d3c5374027940600ec5b981b706a6003458b8009119625b41dc83b70fea009c1578219077a10dc01a82ff0531014e0068b1700120612020c03b16e6001401fc0d9040100d601a8a3f0a1a1464059807f06c604ec20081868077065c501896d060e0104059803b03220d8c28a85b106c100ee19f8b7a801b25b40bd81210a6e298406c858f001900c60028104801b05ec0138b750242298429b80d9016a044c1d4800504022dcc637803b0be21572004c00901d2280a004cb7b00122c5c0188b79080a0cfc08180ab001a0d7c2d6851900a601fc01f8b4e80a701ac5308009162e015409d813f00a500360188b79060e00345b9406b80622de45bd8009162e101419f8103015600f40a1816116e60034458807e801b01540188b7901460bfc1818cb716ed002600480a3070e031c5018b6f0192003428d80a3070e280c4b6803500aa00c45bc80ab03d61c540408b7316ee0bfc65b400d80d629840518387140625b45bd80090206313c08b8ab901c6044c0b883a916ea003436480b080d701545bd8875160205dc0518387140601a44b68035018e2dbc0188b7916f60cfc08180ab169e0d2405681d70a1a07cc28c8b6b0e2a02040358b7680ab0f34026805516020254501813f01c22c5a04ac009098a0f3402a83d707c613a4272804307ba2c04026813b013e030458b813d14c2037402480950212083c10682f502dd0156026813b12060022026c009020603a4501804d162e25b402a800d16ea02640b88ab903a603540e48b0083a7078c29d41c992da00244818149035b045c530417181c6163a04ccb7b001205e40e44055809a2c5c0748a0316f605c404c805504162dd4058c0b116ed05c6055803116f2040c5bd833f01d2280c4b681ad02c22dcc00483f902e2072611b8ab8835b078c2e5417196f6028c1d483ad118a2dd20b0c3071162077a026cb7b00622de4202817b01d2280c004896d0a6e038c08983b9009a2dd2074c009046e030429b40c9898a232c0e781d30c862daa029c281160100260188b790146232c5bd833f0012101458b8387018e25b45018b6f001a2dd402980c9031a0ed430140c9820600c45bc80ab16fa0d242568ac680a700240068b75014600c45bc8b7b080a2c5c1c38a0311960bfc181830716ee2dcc2ff88c50842174a006c0a300622de45bd8405162e0e1c501805316ee0034051803116f2101458b83871406031c5b78211014600c45bc8405162e0e1c501896d020609340b8405380622de42028b17018e2dbc0518387140625b419f810304d20c0c10887150a36145c62785890d920fd4172400996f6014c5ba80091406032458b80b104162dda058c96d006a00c45bc833f02060d8c006c0c716de00c45bc80a305fe0c1c0358b7316d6) (q (ReplayFast.packedGroup 6 0x45fc801112820f0c23c8299053e0c8400b80de802b0d2c0178029005a007423c84770532097425440118022080c008804107860fa4205840900aa0d4401384790029009e00283eb020a06f426e8233004d015627284e903de02a2020c055014a039c020840f04b2111202ac3c30152015401483c3002e0a6c1e082bd0a620dbc00a4055893e026c04840418172127c06b80a906960d4400ac3c3053203e40de40118002021c0788011037a0f0c020834b06a2103c0d38015053203e2020c9ed015200461e180870782000434c808d00220a641b481a68023021c07883c1078606f40f3800101f21034102804105d20014051805501a2004c1258010810f06f4043840907820fa41f38699053203e4585845108b1021e04383c307821a6407a81bd0532023407cc01300b102361748b0a810f27b40468087030a0d9c20740f5818a2052078c4e502f902b60028769103e03c403080f3015a03d2078c0f1103e0f0c07ac4f3102d03c640f84ed104102b61c88001071a025c41081bd05d21a640568819103e0a1c18a40e98002020a034c0690ebd038e034891481c301a4098406f80d201ba06ec0691245036e034838e81b301a417340d580d23252068c0690c99033e0348bee819b01a410c40cb80d2190a064c0690a71031e0348938818301a449240bf80d21aaa05dc069098d02e603484ea811f0f8c041408b80d222da041c0830116023c041c083117d022e34c808a803f1ae4079801e80db0b3c0de406980d2132c264823108f601b422982330992133411683c6816f0b440de40b5859606f203ac287037901b626584c900d901a653f801300ea138425e84e3099a133c03480c7035e06f405b81850cc202a415d845b036a02d2034c4c9016e01a4270840e816f138426584cd09be032c07380a504ae0dba03ac0750992132c23d407580ea132c264800301ce02da03ac4bd09be01d403b80a5092612a205bc8df118206f453e8ca105aa235a05ac8b911a60b3c4684015802a062a04bc4d709de001404c8609012e23942da85b701e61d0204bc001010713b4041409187d2095a03ec4a7093e00040dd8367010e21bc06f40598122025a028c98300fa074450540358936168c01a83ed00a20a4402c40b382d21bac0b640b1908e1ae2057c24b0786003a056c81b09ea223200dc01b023a00d2030c061101a0ba445e406180c2202c40884ed0d32204a030c8bd000a1d9c408845f082613cc35c80010fca0f04402838d055a13542fd82090f71002635c801f001203cc05b402780c21b140dc82d9059a009c487409982d6004c6a740958e5a13b439540938afe171409680f912e5024626d86168117022c412408f89ea022c34c88968117023c002879f00261e6c045887f050e1ad410487d2811f13d4045808f10561e6c2368005100e1dac39a82870336333c2ee85df0b7615dc002876b100e004c1c9821a811f20ac045808f012208243dd40918f36201c143846d012208f407983230dfa13cc3068823146a20a2048c79b100e0a1c26e8477104e159467985dc811f00143b5408b8116092c1e183bf011e10b4002800e811f004c3cd809f014a19e435f818b06e206042fe408b878620ac27b8892810713c44154081826e076c309803480fb260c0fc81d516b501b6228847a80d700141c884ef0de622fc18c85b90b7a169c2f2857706120d4c03588ad023211fc002803b096e105c10e81c10c820852035c8bf063216e42d3830906a6179437984ef000a13d43bb884908fe18ec25b81c10c821c14009832280d313341e540618d3a02ea02fc3bf0dad017661689210265016e092872680b303fc0474055891e12a2029c05f00b501361258005077e003a024c3eb0ad100e60938038808709bc0f8404184b2020a01ec47101e100ee3a087b4806f03d43e44031813604da00fc2170f4900660cd84150386316c2b985e5090100263eb87bc800327c400484a70946001401d803d0e1e010400084cd06fe21dc00f842506362c74054825b00621522000c03d000a00640ce803707be000454683c68003006400484a3007a27c402081bf094e0e1c0dd803100760ec40f3800111cd0066020803d007600dc00280090946129c4f88043146204ac0548367006227ac0bd8387002626fc00c825b039611bc02480010e5a1c9c2a68750803301041ef804307aa0bbc00484a313e20d9c25389eb070e127c15a803d0e1e19cc0f680190d3e14e2024c6f70e0a1c8c37787210e3a1b940fd819b0341010e01b8385078d010600484a3028a00f601d80370012128c4f883df0cee00f426283d5068e0d9c00f82370bfe35241e3403d801227c433b8367007a002433b803b0946129c4f880fb09c6158201ec03710ee00f201dc005001227c41ef8a5b0076010443b80490cee0d9c021404992361a92020c0090076132c25189f1008219dc1b380fb0bfe08d423a81288083002401d8419000a1c3c3a58104807727c401d83670082010e01b80050012128c2d083c70c0e0d52020c009094627c401d8367028a04ec03085330376031420680310156004c22183cd099a0dfc1de8877074a1d2c10c8195181a08bc11a81a3009a1864053893b03ea01a40b981ab0c1615441a28519133214fc5c9403b800a00244f58677064a010c082403785d20022018c0c7019627aa004c0370496) (ReplayFast.packedGroup 6 0x1a402d89ca806b005400083ed000a271c02b800d011900ae03e84ee803b015407a4015800a0054073400d800202e406a849b0019006604780fc802b0f2c0748013007a25ac06d400d826a006a000c137007a00140008081007600d4074800d00be005408c80f30055003601b80010122011402c803501d2001401d8081007a0074076811900322c0c01e8001006a001401d80990216028c0c1800d0ada15fc2b3812b02c60314268400d8002001408c804500b200d4074837b0076020404c803d18b6034400d808900190066079801501da02441bd820905c6070c00c80ab0036035c03d8174803b0004048804500b200f4002803b0412046462e856d0afe00744bc8b02803b00740008047012100ae0158694808f000404c803d021a001401d81190412186c00a80bd08ad00760008091008a016401a80e906f600f4002803b0412020400d8013003a15cc2bb85e50892018406b4045800200d4074803d000a00ec0408119006e038c0248b0300360b8c0228c5d0d0e15ca022c001006a00dc0718b030092006c20a841d01d20dec01e800500760824040809901da011c0dd80d70006135404940378002001408c8087006a03a401e803b00e2008e05989ca800300dc01184ef008a006c06f84f500ce00040564067807a2c0c022801b000a037c27a89c70412025c07482e3082a0dec23f85eb0bde15c42a0858309aa035c03383d10061019e01e8259083a004c0b386230c81011e0c18786808b037c0248b03008a00f407482e3192617bc2c1800509ea039c1288030806f008c277812f007a00dc58181c30026011c06d80f303b1011e581803d006e03a406f82e30026070c104805f01b20dec05580d7094e072c00c810300362e5423a8253045e1a7a01bc005014d008e00984ef0946001407380d7004603a401e820900ce00dc05f80790036011c27a841301d2021405684d506f6024e0ee8a7080f313d4056837b012615b40778c5c806f126406e8559006d019e02f8079006e0372011c005014e13bc01184951526019a011c03d0412006c25180d706da04ba006c00d004504de20084ee808b011406b4125826e03c2036c127035201b408dcbc916120f3c5e240b7824a02dc08d899c824b04944d041378246265c0368bbc8247048c08b8998825304a4539413580322c0a078cbc1133a02d45e340ab89aa1762044c0e9039e082417f84e7145a035c26a80670d962c0a033c0e90216106c08684570146019c24981c7017a1a82030c0e909462e9c581403780c2001420e84f500e2005401a811901e200dc01e4061800a04d400d841d010a021c09b808907ce03c4055806106f20a2412185b90bb6159425180d6826f13cc043413589de0036006803c82630014073400d800a039c00980f107ce1074098800d09ea00c2006c0f107ce003406d413180e2003400a40d981b202b2097c4f500ad049e0938bcc8253242c05a8a74824f2f441e78b0c81eb03d4019412580da2f4a091c2c70379046e16681bc822f0b540de406580ca06f2031c0630379045616c81bc82130d6c0de4107855a06f2081c3cd05f504061e6813481ff0f34616408387ae020a07ec3d9010503ee1ee808281f30bcc04140f587c2020a078c3df0105039e01d80a789ea271a035c4db165500e601c81bc809f0014581801b009e2db400c80a6800306f436b80db050e13bc000808316060b8c03540cf893e033a06fc08109ea021200dc01b0dd1036e00d88c680d7006c035405b8036016a06cc01b043d035e00d81c081a3006c46c40bf80360982059c01b025d02ae00d8724814f006c331409980361b6a04bc01b0d11024600d888e811b006c3e24089803620da043c01b1095021600d88028103006c43d407180361c8a034c01b0dc9016600d875a80af006c39f404f8036191a01ac01b114500c600d8704805f1c9c00dc04f005e025c14885a307da00c400d800509ae115c01a800112ca0f22017c02f026e1be2018c031009d01561bf80828037025c00d804f805e1be200dc081026e168c316801a80831474041402f8026025c0ff83ef005e096404c86090bae03740208591120206f2020c4ed09e2200426b803d013218242b7817f18ba0104077843c808300bc24f84d704b201a2019c3d5010500be0f484f102fe239c0cd84ed0f86316c2bb86110131009e253800107d606ec1b98367004d00ae14181bc804f02140d280b2802b025c445401197862efc1e78b06800f092c00884dd089a130c1e0808d000e06f41e18699005603e4138829908560fa4242848d01b100461e0800707860044000801504961a6414c80f707d2036c2078235180606da00ac013000e06f41e0808d00b1001e0de83c10786004400080051166005408285a102762fdc60480cb0026009c06080bb13121adc083822f046a00cc053861912ce0c7c003402785d200541e180050b420d2c00083c11812009c32480130022032c5fb8105027622cc20481bd095211f4242848d017e057c19a836f0156092c053819f0c3205944b3402789861a7c20d84a8802b0054206802f004e01c41b3402f802a103400080f502c604e41258680804f058c0398366803b066c11040159a2600444598013000a00441e184db0782063400a81bd0c32022431386dd003a013c1b380f4803b015c05381d7033d00561e18011002a))) (q (ReplayFast.packedGroup 5 0x4440238011007a0d2c1b880c5002600d40bd804101da001400a805d02c6007a00ac00706960dc4062836b00360014070824702c603fc00a83bb095211340664011808203b400383c5002609dc1dc83b50042031c139805d01f600440d48117001a311c3404041800e0f1400980450252242c539827706a2008408b80c714f60ae4139800d095229dc02e836b14720102022c01b000a1684010802f00890086010801a808b001436a8105000e004c0228035007a022c0e3834b000e22cc0db817b00260dc40628051023e08e4029807508c5011e03783b701a5002602f801302460424004404585320dac01ec013024900ee03680fa806b04940758034802b0dac047849701f20052004c0050026002201cc4f50dfd007e050801e800302bc0004037840e0002016c699000100ae1748000804b092c0004007800e0002006c00500262674012810f005600b460680f10402100c0068437018100b6002801300722cbc012810f02b20c9409380fc8057000426e8001000a004c01c8b2f004a043c1e0805f006e055c65c85a102b202e40168473087200aa016c00100be0f04002801300722cbc65c8025021e16842018af9024900960008005002600e45978025078232e41c38a15055e2ebc02f8037027626740318065076e0ee4078803f14f2007c016829905fe022c03f80cb0a3e2e5c2b584f7125d00b60008013004a0ee44ce847900190096000801300722cbc4ce834d0226009401680e5042602ec01d83c3031232e415e800d023a013201dc0010026084c05d8039165e0f1426e840b0106049c60680f1086e03da01cc00500262674090833314f200fc1118124806f0014009899d03120414597812114f100d6000803908ba136c0358521016a2ca2011c0230dc500c631f8000802b129400a402f88f20002015c2bf0249009e0a9800080471c6c37684350de9006e26e8000802b19541b5400380060042006c0b7179604545e34003835202d408d40018006003404d8000801b001400180150002126c1f680b90ee6096a001c01500be003406b8003020e0362001c0010036022c01e80050002006c073800d002a11ec001801300be0fb424f8199004e13d4038800509de008c0744027806213bc074812d02022c4200dc03d0262003400180d7000a006c01380d102320732013c131001a035c00d812f0412004c1b6400d801a009c0458000804f13bc00084a3001a004c0278026801b001400984a3001a039c01584ef000203a406780bf01de272c5b6807c8057000404b802a801b004c002825b09de00d4098800504b6004c074802f002a00041f6800d007900be009802f012a) (q (ReplayFast.packedGroup 3 0xdc00680090eae13dc39e40158002001c1e2400b869e00440018001053200641a5801b0146002c1a7801300d90046001800101ee0a64003827f01fe023c008834f006612941ba809d000e006c22e84d30c4a02c2008c003000203dc099800300020a6407b80ff011e19440458011006613040138587095100460018001053203dc07f80f9005612a2000c00f000a017c000400f8006001c0098073002e00a403b809f014a0dc40188043053e017c15e803a8007004402f800f0022017c0098073005201dc052801d057a000a007c007000a00b40074011800e004c02080ed002200d40bd801504721a0200ac007078a) (ReplayFast.packedGroup 2 0x25003600bc0008003047206da001c0010006001401f800b0022003c13f801b08ba001c009842711c2111c054800d0186058c4f98023021200e2000c00300563284000823b1a920052000c003000208d4064804b0056006c0d98ca10016194414c8007002612a400a83bb03ee13040e3858700a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22768 : (runProg 6 (evenMask 217) (s22768,get4 s22768 0) p22768).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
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
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h12 h64 h68 h76 h79 h82 h84 h91 h96 h100 h108 h111 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u119 := (R (R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127) u128 128)
  have u87 := (R u119 (R u95 (R u71 Z1175 71) 95) 119)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s22768 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5605 u96 96) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1205 u20 20),(R Z6954 u82 82),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2454,Z3840⟩,⟨⟨Z270,Z5766,Z270,Z270⟩,⟨Z1713,Z7147,Z1713,Z1713⟩,(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z4456 u96 96)⟩,⟨⟨(R Z487 u76 76),(R Z6732 u68 68),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1925,Z7322,Z1925,Z1925⟩,Z3325,(R Z4986 u96 96)⟩,⟨⟨(R u12 Z777 12),(R Z6822 u68 68),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u121 Z2117 121),Z7607,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3591,Z5367⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5623 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1314 u30 30) u58 58),Z7037,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R u121 Z2544 121),(R Z3963 u120 120)⟩,⟨⟨(R u71 Z319 71),(R Z5847 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1763,Z7194,Z1763,Z1763⟩,(R Z2821 u120 120),Z4530⟩,⟨⟨(R u12 Z557 12),(R Z6752 u68 68),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1962,Z7428,Z1962,Z1962⟩,Z3380,Z5052⟩,⟨⟨(R Z887 u20 20),(R Z6846 u68 68),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u108 Z2173 108),Z7668,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3666,Z5395⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5643 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u12 Z1410 12),Z7063,(R u12 Z1410 12),(R u12 Z1410 12)⟩,(R Z2612 u82 82),Z4226⟩,⟨⟨(R u71 Z362 71),(R Z6022 u68 68),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1815 u100 100),Z7222,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u121 Z2961 121),(R Z4640 u120 120)⟩,⟨⟨Z657,(R (R Z6779 u68 68) u82 82),Z657,Z657⟩,⟨(R u7 Z1990 7),Z7469,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3454,(R (R Z5255 u100 100) u120 120)⟩,⟨⟨Z1023,Z6884,Z1023,Z1023⟩,⟨(R u108 Z2274 108),Z7743,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3718,(R (R Z5516 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R Z5690 u100 100) u120 120),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R (R Z1627 u30 30) u31 31),Z7097,(R (R Z1627 u30 30) u31 31),(R (R Z1627 u30 30) u31 31)⟩,Z2668,Z4306⟩,⟨⟨(R u65 Z424 65),(R Z6713 u68 68),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1871,Z7267,Z1871,Z1871⟩,(R u126 Z3205 126),Z4927⟩,⟨⟨Z696,(R (R Z6800 u68 68) u82 82),Z696,Z696⟩,⟨Z2053,(R Z7523 u82 82),Z2053,Z2053⟩,Z3524,(R Z5338 u93 93)⟩,⟨⟨Z1112,Z6905,Z1112,Z1112⟩,⟨(R u126 Z2380 126),(R Z7820 u111 111),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3784,(R (R Z5584 u93 93) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5610 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u57 Z1242 57),Z6976,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u108 Z2491 108),Z3859⟩,⟨⟨Z291,Z5781,Z291,Z291⟩,⟨Z1729,Z7156,Z1729,Z1729⟩,(R u119 Z2749 119),(R Z4464 u96 96)⟩,⟨⟨Z491,(R Z6737 u68 68),Z491,Z491⟩,⟨(R (R Z1945 u46 46) u54 54),Z7355,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3337,Z5006⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u96 96),(R Z6827 u68 68),(R (R (R Z807 u76 76) u79 79) u96 96),(R (R (R Z807 u76 76) u79 79) u96 96)⟩,⟨(R u121 Z2125 121),Z7621,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3620,Z5375⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5628 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1337,Z7042,Z1337,Z1337⟩,(R u121 Z2551 121),(R Z4072 u96 96)⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R Z5860 u120 120),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨Z1768,(R Z7199 u111 111),Z1768,Z1768⟩,(R (R u119 (R Z2874 u87 87) 119) u120 120),Z4554⟩,⟨⟨(R (R u12 Z571 12) u44 44),(R Z6757 u68 68),(R (R u12 Z571 12) u44 44),(R (R u12 Z571 12) u44 44)⟩,⟨Z1968,Z7445,Z1968,Z1968⟩,Z3386,(R Z5224 u93 93)⟩,⟨⟨(R (R Z941 u20 20) u27 27),(R (R Z6860 u68 68) u111 111),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z2189,Z7689,Z2189,Z2189⟩,Z3677,Z5403⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5648 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z1424 91),Z7072,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2633,(R Z4262 u96 96)⟩,⟨⟨(R u71 Z369 71),Z6326,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1821,Z7240,Z1821,Z1821⟩,(R u126 (R u121 Z2992 121) 126),Z4666⟩,⟨⟨Z679,(R Z6785 u68 68),Z679,Z679⟩,⟨(R u71 Z2010 71),(R Z7476 u111 111),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3489,(R Z5265 u120 120)⟩,⟨⟨(R Z1072 u87 87),Z6888,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z7751 u111 111),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,Z3750,(R Z5536 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5699 u100 100) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u1 Z1672 1),Z7107,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2674,(R (R Z4412 u93 93) u120 120)⟩,⟨⟨(R u65 Z431 65),(R (R Z6717 u68 68) u82 82),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1897,Z7273,Z1897,Z1897⟩,(R u126 Z3209 126),Z4945⟩,⟨⟨Z702,(R Z6806 u68 68),Z702,Z702⟩,⟨Z2071,(R Z7547 u82 82),Z2071,Z2071⟩,Z3546,(R Z5343 u96 96)⟩,⟨⟨(R Z1124 u82 82),Z6911,(R Z1124 u82 82),(R Z1124 u82 82)⟩,(R u126 Z2388 126),Z3803,(R (R Z5590 u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5614 u96 96) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6994,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2507,Z3864⟩,⟨⟨Z295,Z5817,Z295,Z295⟩,⟨Z1755,Z7165,Z1755,Z1755⟩,(R u119 Z2761 119),(R Z4486 u100 100)⟩,⟨⟨(R u91 Z535 91),(R Z6742 u68 68),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1952,Z7381,Z1952,Z1952⟩,Z3355,Z5019⟩,⟨⟨(R u1 Z823 1),(R Z6833 u68 68),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2136,Z7644,Z2136,Z2136⟩,Z3647,Z5380⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5633 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u95 (R u91 Z1372 91) 95),Z7047,(R u95 (R u91 Z1372 91) 95),(R u95 (R u91 Z1372 91) 95)⟩,(R (R Z2581 u54 54) u58 58),Z4094⟩,⟨⟨(R u7 Z337 7),(R Z5962 u68 68),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1787,(R Z7207 u82 82),Z1787,Z1787⟩,(R u57 Z2939 57),Z4582⟩,⟨⟨Z632,(R Z6762 u68 68),Z632,Z632⟩,⟨Z1973,(R Z7450 u111 111),Z1973,Z1973⟩,Z3425,(R Z5236 u96 96)⟩,⟨⟨(R u91 Z958 91),(R (R Z6866 u68 68) u111 111),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z2212 u44 44),Z7705,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3696,Z5410⟩⟩,⟨⟨⟨Z88,(R (R Z5669 u100 100) u120 120),Z88,Z88⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z7077,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,(R u119 Z2645 119),Z4276⟩,⟨⟨(R u1 Z392 1),Z6542,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1828,Z7249,Z1828,Z1828⟩,(R u57 Z3020 57),(R Z4698 u120 120)⟩,⟨⟨Z684,(R (R Z6790 u68 68) u111 111),Z684,Z684⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z7495 u82 82),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,Z3500,Z5275⟩,⟨⟨Z1077,Z6893,Z1077,Z1077⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7760 u111 111),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3757,(R Z5559 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5705 u100 100) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z1695 65),Z7123,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2683,(R Z4426 u96 96)⟩,⟨⟨(R u12 Z453 12),(R Z6721 u68 68),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1903,(R Z7280 u111 111),Z1903,Z1903⟩,(R u64 (R u62 Z3277 62) 64),(R (R Z4966 u93 93) u96 96)⟩,⟨⟨(R u7 Z710 7),(R Z6811 u68 68),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z2081 u100 100) u120 120),Z7582,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,Z3566,(R Z5347 u96 96)⟩,⟨⟨(R Z1128 u82 82),Z6921,(R Z1128 u82 82),(R Z1128 u82 82)⟩,(R u126 Z2394 126),Z3823,(R (R Z5594 u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5619 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1302,Z7016,Z1302,Z1302⟩,(R u121 Z2535 121),Z3881⟩,⟨⟨(R u7 Z314 7),Z5826,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1759 u100 100),(R Z7188 u82 82),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u126 Z2807 126),(R Z4508 u100 100)⟩,⟨⟨(R u12 Z549 12),(R Z6748 u68 68),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1956,Z7415,Z1956,Z1956⟩,Z3373,Z5040⟩,⟨⟨Z873,(R Z6841 u68 68),Z873,Z873⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7660,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3656,Z5388⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5638 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u95 (R u91 Z1384 91) 95),Z7058,(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,Z2598,Z4116⟩,⟨⟨(R u7 Z341 7),(R Z5990 u68 68),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1805,Z7217,Z1805,Z1805⟩,(R u57 Z2947 57),(R Z4610 u120 120)⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z6772 u68 68),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1977,Z7463,Z1977,Z1977⟩,Z3443,(R Z5242 u96 96)⟩,⟨⟨(R u84 (R Z1018 u82 82) 84),(R Z6872 u68 68),(R u84 (R Z1018 u82 82) 84),(R u84 (R Z1018 u82 82) 84)⟩,⟨(R u108 Z2224 108),Z7718,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3712,(R (R Z5511 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5680 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u126 Z1546 126),(R Z7084 u82 82),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u119 Z2658 119),Z4292⟩,⟨⟨(R u65 Z415 65),Z6634,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1837,(R Z7254 u111 111),Z1837,Z1837⟩,(R (R Z3095 u44 44) u58 58),(R Z4722 u120 120)⟩,⟨⟨Z691,(R (R Z6795 u68 68) u82 82),Z691,Z691⟩,⟨Z2042,(R Z7507 u82 82),Z2042,Z2042⟩,Z3506,(R Z5300 u120 120)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z6898 u111 111),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2345 u111 111) u125 125),Z7801,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3778,(R Z5570 u93 93)⟩⟩,⟨⟨⟨Z247,(R Z5740 u120 120),Z247,Z247⟩,⟨(R u65 Z1703 65),Z7132,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u84 Z2707 84),(R Z4440 u96 96)⟩,⟨⟨Z476,(R Z6726 u68 68),Z476,Z476⟩,⟨Z1920,Z7301,Z1920,Z1920⟩,Z3317,(R (R Z4979 u96 96) u100 100)⟩,⟨⟨(R u7 Z723 7),(R Z6816 u68 68),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u57 Z2089 57),Z7592,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3581,(R Z5358 u100 100)⟩,⟨⟨Z1182,Z6939,Z1182,Z1182⟩,Z2423,Z3833,(R Z5599 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5606 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1220 84),Z6961,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u64 Z2462 64),Z3841⟩,⟨⟨Z287,(R Z5771 u120 120),Z287,Z287⟩,⟨Z1723,Z7152,Z1723,Z1723⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4458 u96 96) u120 120)⟩,⟨⟨(R Z488 u76 76),(R Z6733 u68 68),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1928,Z7337,Z1928,Z1928⟩,Z3326,(R (R Z4988 u96 96) u120 120)⟩,⟨⟨Z799,(R Z6823 u68 68),Z799,Z799⟩,⟨(R u121 Z2119 121),Z7612,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3596,Z5368⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5625 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1320,Z7038,Z1320,Z1320⟩,(R u121 Z2547 121),Z3967⟩,⟨⟨(R u71 Z322 71),(R Z5850 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1764 u100 100),Z7195,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u127 (R u119 Z2862 119) 127),Z4534⟩,⟨⟨(R u12 Z558 12),(R Z6753 u68 68),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1963,Z7436,Z1963,Z1963⟩,Z3382,(R Z5054 u120 120)⟩,⟨⟨(R Z890 u20 20),(R Z6856 u68 68),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u108 Z2175 108),Z7673,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3670,Z5398⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5644 u96 96) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u12 Z1413 12),(R Z7068 u82 82),(R u12 Z1413 12),(R u12 Z1413 12)⟩,Z2613,Z4230⟩,⟨⟨(R u71 Z363 71),Z6030,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1816 u100 100),Z7227,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u121 Z2962 121),Z4644⟩,⟨⟨Z663,(R Z6780 u68 68),Z663,Z663⟩,⟨(R u7 Z1992 7),(R Z7471 u111 111),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3456,Z5258⟩,⟨⟨Z1032,Z6885,Z1032,Z1032⟩,⟨(R u108 Z2280 108),(R Z7745 u111 111),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3722,(R (R (R Z5518 u93 93) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z5693 u100 100),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1659,Z7100,Z1659,Z1659⟩,Z2669,Z4308⟩,⟨⟨(R u65 Z427 65),(R Z6714 u68 68),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1879,(R Z7269 u111 111),Z1879,Z1879⟩,(R u126 Z3206 126),(R Z4934 u120 120)⟩,⟨⟨Z699,(R (R Z6801 u68 68) u82 82),Z699,Z699⟩,⟨Z2054,(R Z7524 u82 82),Z2054,Z2054⟩,Z3527,(R (R Z5340 u96 96) u100 100)⟩,⟨⟨Z1116,Z6906,Z1116,Z1116⟩,⟨(R u126 Z2382 126),(R Z7824 u111 111),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3786,(R (R Z5587 u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5611 u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6982,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,(R u108 Z2493 108),Z3861⟩,⟨⟨Z292,(R Z5786 u120 120),Z292,Z292⟩,⟨Z1743,Z7158,Z1743,Z1743⟩,Z2755,(R Z4470 u100 100)⟩,⟨⟨(R Z492 u76 76),(R Z6738 u68 68),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7356,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3351,Z5014⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u96 96),(R Z6829 u68 68),(R (R (R Z809 u76 76) u79 79) u96 96),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨(R u121 Z2126 121),Z7633,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3642,Z5376⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5629 u96 96) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1338 u82 82),Z7043,(R Z1338 u82 82),(R Z1338 u82 82)⟩,Z2556,Z4082⟩,⟨⟨Z334,(R Z5866 u120 120),Z334,Z334⟩,⟨Z1771,Z7200,Z1771,Z1771⟩,(R u64 Z2895 64),Z4566⟩,⟨⟨Z599,(R Z6758 u68 68),Z599,Z599⟩,⟨Z1969,Z7446,Z1969,Z1969⟩,Z3388,(R (R Z5232 u93 93) u120 120)⟩,⟨⟨(R (R Z942 u20 20) u27 27),(R Z6861 u68 68),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z2200,Z7690,Z2200,Z2200⟩,Z3689,(R Z5405 u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5650 u96 96) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 (R u84 Z1429 84) 91),Z7074,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,(R Z2634 u55 55),(R Z4264 u96 96)⟩,⟨⟨(R u71 Z370 71),Z6410,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1822,Z7241,Z1822,Z1822⟩,(R u126 (R u121 Z2996 121) 126),Z4668⟩,⟨⟨Z680,(R Z6786 u68 68),Z680,Z680⟩,⟨(R u119 (R u71 Z2013 71) 119),Z7477,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,Z3491,Z5270⟩,⟨⟨(R (R Z1073 u87 87) u93 93),Z6889,(R (R Z1073 u87 87) u93 93),(R (R Z1073 u87 87) u93 93)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z7752,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3753,(R Z5544 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5700 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z1689 65),Z7112,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2677,(R Z4416 u93 93)⟩,⟨⟨Z436,(R Z6718 u68 68),Z436,Z436⟩,⟨Z1899,(R Z7275 u111 111),Z1899,Z1899⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128),Z4946⟩,⟨⟨Z703,(R Z6807 u68 68),Z703,Z703⟩,⟨(R (R Z2077 u100 100) u120 120),Z7568,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,Z3550,(R Z5344 u96 96)⟩,⟨⟨(R Z1125 u82 82),Z6912,(R Z1125 u82 82),(R Z1125 u82 82)⟩,(R u126 Z2390 126),Z3805,(R (R Z5591 u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5615 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6995,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u57 Z2509 57),Z3866⟩,⟨⟨Z296,(R Z5820 u120 120),Z296,Z296⟩,⟨Z1756,Z7173,Z1756,Z1756⟩,(R Z2770 u125 125),(R Z4490 u100 100)⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z6743 u68 68),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1953,Z7383,Z1953,Z1953⟩,Z3357,(R Z5026 u120 120)⟩,⟨⟨(R u65 Z849 65),(R Z6834 u68 68),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7645,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3649,Z5383⟩⟩,⟨⟨⟨Z35,(R Z5634 u96 96),Z35,Z35⟩,⟨(R u95 (R u91 Z1373 91) 95),Z7048,(R u95 (R u91 Z1373 91) 95),(R u95 (R u91 Z1373 91) 95)⟩,(R (R Z2582 u54 54) u58 58),Z4102⟩,⟨⟨(R u7 Z338 7),(R Z5970 u68 68),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1788,(R Z7208 u82 82),Z1788,Z1788⟩,(R u57 Z2941 57),Z4590⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z6764 u68 68),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1974,Z7451,Z1974,Z1974⟩,Z3427,(R Z5237 u96 96)⟩,⟨⟨(R u84 Z1003 84),(R Z6867 u68 68),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z2213 u44 44),Z7707,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3707,(R Z5412 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5670 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7079 u111 111),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u119 Z2646 119),Z4278⟩,⟨⟨(R u1 Z396 1),Z6550,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1830,Z7250,Z1830,Z1830⟩,(R u57 Z3021 57),(R Z4700 u120 120)⟩,⟨⟨Z686,(R Z6791 u68 68),Z686,Z686⟩,⟨Z2030,(R Z7502 u82 82),Z2030,Z2030⟩,Z3501,(R Z5289 u120 120)⟩,⟨⟨Z1079,Z6894,Z1079,Z1079⟩,⟨(R (R Z2320 u46 46) u61 61),Z7761,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3763,(R (R Z5563 u93 93) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5711,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z1698 65),Z7129,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2694,(R Z4428 u96 96)⟩,⟨⟨(R u12 Z456 12),(R Z6723 u68 68),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1905,Z7281,Z1905,Z1905⟩,(R u64 (R u62 Z3278 62) 64),(R Z4972 u93 93)⟩,⟨⟨(R u7 Z714 7),(R Z6812 u68 68),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z2082 u100 100) u120 120),Z7589,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,Z3568,(R Z5348 u96 96)⟩,⟨⟨(R u7 Z1132 7),Z6922,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2396,Z3827,(R (R (R Z5595 u96 96) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5620 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z7017,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R u121 Z2538 121),Z3907⟩,⟨⟨(R u7 Z316 7),Z5830,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1760 u100 100),Z7189,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u126 Z2815 126),Z4514⟩,⟨⟨(R u12 Z551 12),(R Z6749 u68 68),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1957,Z7416,Z1957,Z1957⟩,Z3375,(R Z5044 u120 120)⟩,⟨⟨Z882,(R Z6842 u68 68),Z882,Z882⟩,⟨(R u108 Z2164 108),Z7661,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3658,Z5390⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5639 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u91 Z1391 91) u123 123),Z7060,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,(R Z2608 u82 82),(R Z4204 u96 96)⟩,⟨⟨(R u7 Z342 7),(R Z6002 u68 68),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1808,Z7219,Z1808,Z1808⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4612 u120 120)⟩,⟨⟨Z652,(R Z6773 u68 68),Z652,Z652⟩,⟨(R u7 Z1981 7),(R Z7465 u111 111),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3445,(R Z5243 u96 96)⟩,⟨⟨(R u84 (R (R Z1019 u68 68) u82 82) 84),(R (R Z6875 u68 68) u111 111),(R u84 (R (R Z1019 u68 68) u82 82) 84),(R u84 (R (R Z1019 u68 68) u82 82) 84)⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z7720 u111 111),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,Z3713,(R (R Z5513 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5682 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1547 u93 93) u96 96),(R Z7088 u82 82),(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩,(R Z2663 u123 123),Z4294⟩,⟨⟨(R u65 Z418 65),Z6646,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1839 u44 44),Z7255,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u108 Z3117 108),(R Z4724 u120 120)⟩,⟨⟨Z692,(R (R Z6796 u68 68) u82 82),Z692,Z692⟩,⟨Z2047,(R Z7512 u82 82),Z2047,Z2047⟩,Z3517,(R Z5310 u120 120)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z6899,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2346 u125 125),(R Z7809 u111 111),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3780,(R (R Z5574 u93 93) u120 120)⟩⟩,⟨⟨⟨Z267,(R Z5750 u120 120),Z267,Z267⟩,⟨(R u65 Z1704 65),(R Z7134 u111 111),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2713 u100 100) u120 120),(R Z4442 u96 96)⟩,⟨⟨Z484,(R (R Z6728 u68 68) u111 111),Z484,Z484⟩,⟨Z1921,(R Z7308 u82 82),Z1921,Z1921⟩,Z3318,(R Z4981 u96 96)⟩,⟨⟨Z758,(R Z6818 u68 68),Z758,Z758⟩,⟨(R u57 Z2095 57),(R Z7594 u111 111),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3582,(R (R Z5360 u100 100) u120 120)⟩,⟨⟨Z1197,Z6940,Z1197,Z1197⟩,(R Z2425 u63 63),Z3835,(R Z5601 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5608 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),Z6965,(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,Z2463,Z3854⟩,⟨⟨Z288,(R Z5776 u120 120),Z288,Z288⟩,⟨Z1724,Z7153,Z1724,Z1724⟩,(R u119 Z2746 119),(R (R Z4460 u96 96) u120 120)⟩,⟨⟨(R Z489 u76 76),(R (R Z6734 u68 68) u82 82),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1931,Z7347,Z1931,Z1931⟩,Z3328,(R Z4989 u96 96)⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R Z6824 u68 68),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨(R u121 Z2121 121),Z7613,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3613,(R Z5370 u120 120)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5626 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1326,(R Z7039 u82 82),Z1326,Z1326⟩,(R u121 Z2548 121),Z4058⟩,⟨⟨(R u71 Z326 71),(R Z5854 u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1765,Z7196,Z1765,Z1765⟩,(R u127 (R u119 Z2865 119) 127),(R Z4542 u120 120)⟩,⟨⟨(R u12 Z560 12),(R Z6754 u68 68),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1965,Z7437,Z1965,Z1965⟩,Z3384,Z5198⟩,⟨⟨(R (R Z938 u20 20) u27 27),(R Z6857 u68 68),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u108 Z2177 108),(R Z7675 u111 111),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3672,(R Z5400 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5645 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1416 u20 20) u27 27),Z7069,(R (R Z1416 u20 20) u27 27),(R (R Z1416 u20 20) u27 27)⟩,Z2623,Z4246⟩,⟨⟨(R u71 Z364 71),Z6210,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1817,Z7231,Z1817,Z1817⟩,(R u121 Z2963 121),(R Z4662 u120 120)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z6782 u68 68),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u7 Z1995 7),Z7472,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3458,Z5260⟩,⟨⟨Z1046,Z6886,Z1046,Z1046⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z7748,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,Z3733,(R (R Z5519 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z5695 u100 100) u120 120),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u1 Z1663 1),Z7101,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2671,(R (R Z4372 u93 93) u96 96)⟩,⟨⟨(R u65 Z428 65),(R Z6715 u68 68),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1893,Z7270,Z1893,Z1893⟩,(R u126 Z3207 126),Z4935⟩,⟨⟨Z700,(R (R (R Z6803 u68 68) u82 82) u111 111),Z700,Z700⟩,⟨Z2055,(R Z7525 u82 82),Z2055,Z2055⟩,Z3534,(R Z5341 u96 96)⟩,⟨⟨Z1118,Z6909,Z1118,Z1118⟩,⟨(R u126 Z2384 126),Z7825,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3789,(R (R Z5588 u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5612 u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u121 Z1270 121),Z6986,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u108 Z2498 108),Z3862⟩,⟨⟨Z293,(R Z5808 u120 120),Z293,Z293⟩,⟨Z1744,(R Z7160 u111 111),Z1744,Z1744⟩,(R u119 Z2757 119),(R Z4472 u100 100)⟩,⟨⟨(R u12 Z500 12),(R Z6740 u68 68),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7357,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3352,Z5015⟩,⟨⟨(R u1 Z814 1),(R Z6831 u68 68),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u121 Z2128 121),Z7636,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3644,Z5377⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5630 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1339 u82 82),Z7045,(R Z1339 u82 82),(R Z1339 u82 82)⟩,Z2560,Z4084⟩,⟨⟨(R u7 Z335 7),(R Z5869 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1773,(R Z7203 u82 82),Z1773,Z1773⟩,Z2897,Z4570⟩,⟨⟨Z609,(R Z6759 u68 68),Z609,Z609⟩,⟨Z1971,Z7447,Z1971,Z1971⟩,Z3390,(R Z5233 u93 93)⟩,⟨⟨(R u91 (R u84 Z945 84) 91),(R Z6863 u68 68),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z2207,Z7691,Z2207,Z2207⟩,Z3690,Z5406⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5660 u100 100) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1435 84),Z7075,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u119 Z2640 119),(R Z4266 u100 100)⟩,⟨⟨Z387,Z6426,Z387,Z387⟩,⟨Z1824,Z7242,Z1824,Z1824⟩,(R u126 (R u121 Z2997 121) 126),Z4674⟩,⟨⟨Z681,(R Z6787 u68 68),Z681,Z681⟩,⟨(R u71 Z2016 71),Z7481,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3495,Z5271⟩,⟨⟨(R (R Z1075 u87 87) u93 93),Z6890,(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,⟨Z2295,Z7754,Z2295,Z2295⟩,Z3754,(R (R Z5548 u93 93) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5702 u100 100) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z1692 65),Z7121,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2678,(R (R Z4422 u96 96) u100 100)⟩,⟨⟨Z440,(R Z6719 u68 68),Z440,Z440⟩,⟨Z1900,Z7276,Z1900,Z1900⟩,(R u64 (R u62 Z3275 62) 64),(R Z4949 u120 120)⟩,⟨⟨Z704,(R Z6808 u68 68),Z704,Z704⟩,⟨(R Z2078 u100 100),Z7572,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3563,(R Z5345 u96 96)⟩,⟨⟨Z1126,(R Z6918 u82 82),Z1126,Z1126⟩,(R u126 Z2391 126),Z3806,(R (R Z5592 u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5617 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1288,Z6996,Z1288,Z1288⟩,(R u57 Z2512 57),Z3868⟩,⟨⟨Z298,Z5821,Z298,Z298⟩,⟨Z1757,Z7180,Z1757,Z1757⟩,(R u126 Z2803 126),(R (R Z4502 u100 100) u120 120)⟩,⟨⟨(R u12 Z547 12),(R (R Z6745 u68 68) u111 111),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1954,(R Z7405 u82 82),Z1954,Z1954⟩,Z3359,Z5029⟩,⟨⟨(R u65 Z854 65),(R (R Z6836 u68 68) u111 111),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7646,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3651,Z5384⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5635 u96 96) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u95 (R u91 Z1378 91) 95),(R Z7050 u111 111),(R u95 (R u91 Z1378 91) 95),(R u95 (R u91 Z1378 91) 95)⟩,(R (R Z2586 u54 54) u58 58),(R Z4110 u120 120)⟩,⟨⟨(R u7 Z339 7),(R Z5978 u68 68),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1790,(R Z7209 u82 82),Z1790,Z1790⟩,(R u57 Z2945 57),Z4598⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z6769 u68 68),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1975,Z7461,Z1975,Z1975⟩,Z3437,(R Z5239 u96 96)⟩,⟨⟨(R u84 Z1014 84),(R Z6869 u68 68),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u108 Z2217 108),Z7712,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3708,(R Z5415 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5672 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u126 Z1544 126),Z7080,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u119 Z2651 119),Z4286⟩,⟨⟨(R u1 Z398 1),Z6602,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1831,Z7251,Z1831,Z1831⟩,(R u57 Z3032 57),Z4702⟩,⟨⟨Z689,(R (R Z6793 u68 68) u82 82),Z689,Z689⟩,⟨Z2036,(R Z7505 u82 82),Z2036,Z2036⟩,Z3503,Z5292⟩,⟨⟨Z1082,Z6895,Z1082,Z1082⟩,⟨(R (R Z2342 u111 111) u125 125),Z7798,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3775,(R Z5564 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5714 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z1700 65),Z7130,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u84 Z2696 84),(R Z4430 u96 96)⟩,⟨⟨Z459,(R Z6724 u68 68),Z459,Z459⟩,⟨Z1914,Z7285,Z1914,Z1914⟩,(R u64 (R u62 Z3279 62) 64),(R (R Z4976 u93 93) u120 120)⟩,⟨⟨(R u7 Z716 7),(R Z6813 u68 68),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2083,Z7590,Z2083,Z2083⟩,Z3569,(R (R Z5349 u96 96) u120 120)⟩,⟨⟨(R u7 Z1135 7),Z6926,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2402,Z3829,(R (R Z5596 u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5621 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z7022,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R u121 Z2541 121),Z3931⟩,⟨⟨(R u7 Z317 7),(R Z5835 u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1761 u100 100),Z7191,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u126 Z2816 126),Z4518⟩,⟨⟨(R u12 Z552 12),(R (R Z6750 u68 68) u82 82),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1959,Z7417,Z1959,Z1959⟩,Z3376,Z5045⟩,⟨⟨(R Z885 u20 20),(R Z6843 u68 68),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u108 Z2166 108),Z7662,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3661,Z5392⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5640 u96 96) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1394,Z7061,Z1394,Z1394⟩,(R Z2610 u82 82),Z4214⟩,⟨⟨(R u7 Z343 7),(R Z6006 u68 68),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1813 u100 100),Z7220,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u121 Z2951 121),Z4614⟩,⟨⟨Z653,(R Z6774 u68 68),Z653,Z653⟩,⟨(R u7 Z1984 7),Z7466,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3446,(R (R Z5244 u96 96) u120 120)⟩,⟨⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R Z6876 u68 68),(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨(R u108 Z2269 108),Z7741,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3715,(R (R Z5514 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5684 u100 100) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1623,(R Z7089 u82 82),Z1623,Z1623⟩,Z2666,(R Z4302 u120 120)⟩,⟨⟨(R u65 Z421 65),Z6654,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1843 u44 44),Z7265,(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R (R Z3119 u123 123) u128 128),Z4921⟩,⟨⟨Z693,(R (R Z6798 u68 68) u82 82),Z693,Z693⟩,⟨Z2049,(R Z7516 u82 82),Z2049,Z2049⟩,Z3519,(R (R Z5327 u93 93) u96 96)⟩,⟨⟨Z1104,Z6902,Z1104,Z1104⟩,⟨(R (R Z2347 u111 111) u125 125),Z7810,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3782,(R Z5575 u93 93)⟩⟩,⟨⟨⟨Z268,Z5761,Z268,Z268⟩,⟨Z1706,Z7145,Z1706,Z1706⟩,Z2719,(R Z4446 u96 96)⟩,⟨⟨Z485,(R Z6729 u68 68),Z485,Z485⟩,⟨Z1923,(R Z7309 u82 82),Z1923,Z1923⟩,Z3319,(R Z4983 u96 96)⟩,⟨⟨(R u12 Z770 12),(R Z6819 u68 68),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u121 Z2112 121),Z7595,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3585,(R Z5361 u100 100)⟩,⟨⟨Z1198,(R Z6949 u82 82),Z1198,Z1198⟩,(R Z2426 u63 63),Z3837,(R Z5602 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5609 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1235,Z6972,Z1235,Z1235⟩,(R u64 Z2464 64),Z3858⟩,⟨⟨Z289,Z5777,Z289,Z289⟩,⟨Z1726,(R Z7155 u111 111),Z1726,Z1726⟩,(R u119 Z2748 119),(R Z4462 u96 96)⟩,⟨⟨(R Z490 u76 76),(R Z6735 u68 68),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1937,Z7354,Z1937,Z1937⟩,Z3335,(R (R Z4999 u100 100) u120 120)⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R Z6826 u68 68) u111 111),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u121 Z2123 121),Z7618,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3615,Z5371⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5627 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1336 u82 82),Z7040,(R Z1336 u82 82),(R Z1336 u82 82)⟩,(R u121 Z2550 121),Z4060⟩,⟨⟨(R u71 Z329 71),Z5855,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1767,Z7197,Z1767,Z1767⟩,(R u127 (R u119 Z2868 119) 127),Z4548⟩,⟨⟨(R u12 Z563 12),(R Z6756 u68 68),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1966,Z7438,Z1966,Z1966⟩,Z3385,Z5206⟩,⟨⟨(R Z940 u20 20),(R Z6858 u68 68),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2187,Z7676,Z2187,Z2187⟩,Z3675,Z5401⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5647 u96 96) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 (R u84 Z1422 84) 91),Z7071,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,Z2629,Z4248⟩,⟨⟨(R u71 Z368 71),Z6322,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1819,Z7232,Z1819,Z1819⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z4664 u120 120)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z6783 u68 68),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u71 Z2007 71),Z7474,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3488,Z5261⟩,⟨⟨(R (R Z1070 u87 87) u93 93),(R Z6887 u82 82),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z7749,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,Z3738,(R (R (R Z5529 u93 93) u100 100) u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5696 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u1 Z1666 1),Z7102,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2672,(R Z4408 u93 93)⟩,⟨⟨(R u65 Z430 65),(R Z6716 u68 68),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1894,Z7272,Z1894,Z1894⟩,(R u126 Z3208 126),(R Z4939 u96 96)⟩,⟨⟨Z701,(R (R Z6804 u68 68) u82 82),Z701,Z701⟩,⟨Z2058,(R Z7539 u82 82),Z2058,Z2058⟩,Z3545,(R Z5342 u96 96)⟩,⟨⟨(R Z1123 u82 82),Z6910,(R Z1123 u82 82),(R Z1123 u82 82)⟩,⟨(R u126 Z2386 126),(R Z7834 u111 111),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3801,(R (R Z5589 u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5613 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 Z1271 121),Z6993,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2504 u111 111) u128 128),Z3863⟩,⟨⟨Z294,(R Z5814 u120 120),Z294,Z294⟩,⟨Z1746,(R Z7164 u111 111),Z1746,Z1746⟩,(R u119 Z2758 119),(R Z4477 u100 100)⟩,⟨⟨(R Z519 u27 27),(R Z6741 u68 68),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1951,Z7372,Z1951,Z1951⟩,Z3353,(R Z5018 u120 120)⟩,⟨⟨(R u1 Z817 1),(R Z6832 u68 68),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2131,Z7637,Z2131,Z2131⟩,Z3645,(R Z5379 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5632 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u95 (R u91 Z1368 91) 95),Z7046,(R u95 (R u91 Z1368 91) 95),(R u95 (R u91 Z1368 91) 95)⟩,Z2576,Z4086⟩,⟨⟨(R u7 Z336 7),(R Z5958 u68 68),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1779,(R Z7204 u82 82),Z1779,Z1779⟩,(R (R Z2901 u54 54) u55 55),(R Z4580 u120 120)⟩,⟨⟨Z621,(R (R Z6761 u68 68) u111 111),Z621,Z621⟩,⟨Z1972,Z7448,Z1972,Z1972⟩,Z3410,(R (R Z5235 u96 96) u100 100)⟩,⟨⟨(R u91 (R u84 Z952 84) 91),(R Z6864 u68 68),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R Z2210 u44 44),Z7692,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3691,(R Z5409 u120 120)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z5661 u100 100),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z7076,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,Z2642,Z4274⟩,⟨⟨(R u1 Z389 1),Z6470,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1825,Z7243,Z1825,Z1825⟩,(R u126 (R u121 Z2998 121) 126),Z4688⟩,⟨⟨Z683,(R Z6788 u68 68),Z683,Z683⟩,⟨(R u119 (R u71 Z2019 71) 119),(R Z7491 u82 82),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,Z3498,(R Z5274 u120 120)⟩,⟨⟨Z1076,Z6891,Z1076,Z1076⟩,⟨Z2310,(R Z7756 u111 111),Z2310,Z2310⟩,Z3756,(R Z5549 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5703 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z1694 65),Z7122,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2680,(R (R Z4424 u96 96) u100 100)⟩,⟨⟨(R u12 Z452 12),(R Z6720 u68 68),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1902,Z7278,Z1902,Z1902⟩,(R u64 (R u62 Z3276 62) 64),Z4950⟩,⟨⟨(R u7 Z707 7),(R Z6810 u68 68),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z2079 u100 100) u120 120),Z7578,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3564,(R Z5346 u96 96)⟩,⟨⟨(R Z1127 u82 82),Z6920,(R Z1127 u82 82),(R Z1127 u82 82)⟩,(R u126 Z2393 126),Z3809,(R (R Z5593 u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5618 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1290,Z7009,Z1290,Z1290⟩,(R u57 Z2518 57),Z3875⟩,⟨⟨(R u7 Z304 7),(R Z5825 u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1758,Z7182,Z1758,Z1758⟩,(R u126 Z2806 126),(R (R Z4504 u100 100) u120 120)⟩,⟨⟨(R u12 Z548 12),(R Z6746 u68 68),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1955,Z7413,Z1955,Z1955⟩,Z3372,Z5034⟩,⟨⟨(R u65 Z856 65),(R Z6840 u68 68),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7647,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3653,(R Z5387 u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5636 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u95 (R u91 Z1379 91) 95),Z7051,(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,Z2589,Z4114⟩,⟨⟨(R u7 Z340 7),(R Z5986 u68 68),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1791,(R Z7210 u82 82),Z1791,Z1791⟩,(R u57 Z2946 57),Z4602⟩,⟨⟨(R Z650 u93 93),(R Z6771 u68 68),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1976,Z7462,Z1976,Z1976⟩,Z3441,(R Z5241 u96 96)⟩,⟨⟨(R u84 (R (R Z1017 u68 68) u82 82) 84),(R (R Z6871 u68 68) u111 111),(R u84 (R (R Z1017 u68 68) u82 82) 84),(R u84 (R (R Z1017 u68 68) u82 82) 84)⟩,⟨(R u108 Z2219 108),Z7713,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3710,(R (R (R Z5509 u93 93) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5677 u100 100) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u126 Z1545 126),(R Z7083 u82 82),(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2655,Z4290⟩,⟨⟨Z410,Z6622,Z410,Z410⟩,⟨Z1834,Z7252,Z1834,Z1834⟩,Z3071,Z4704⟩,⟨⟨Z690,(R (R Z6794 u68 68) u82 82),Z690,Z690⟩,⟨Z2041,(R Z7506 u82 82),Z2041,Z2041⟩,Z3505,(R Z5295 u120 120)⟩,⟨⟨Z1088,Z6896,Z1088,Z1088⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z7800 u111 111),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3776,(R (R Z5569 u93 93) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5726,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z1701 65),Z7131,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u84 Z2701 84),(R Z4434 u96 96)⟩,⟨⟨Z473,(R Z6725 u68 68),Z473,Z473⟩,⟨Z1919,Z7297,Z1919,Z1919⟩,(R u64 (R u62 Z3280 62) 64),(R Z4977 u93 93)⟩,⟨⟨(R u7 Z720 7),(R (R Z6815 u68 68) u111 111),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u57 Z2086 57),Z7591,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3570,(R Z5350 u96 96)⟩,⟨⟨(R u7 Z1141 7),Z6936,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2412,Z3830,(R Z5598 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5622 u96 96) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z7024 u111 111),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u121 Z2542 121),Z3939⟩,⟨⟨(R u71 Z318 71),(R Z5840 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1762 u100 100),Z7192,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u126 Z2818 126),Z4526⟩,⟨⟨(R u12 Z554 12),(R Z6751 u68 68),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1960,Z7427,Z1960,Z1960⟩,Z3378,Z5049⟩,⟨⟨(R Z886 u20 20),(R (R Z6845 u68 68) u111 111),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z2171,Z7667,Z2171,Z2171⟩,Z3663,(R Z5394 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5641 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u12 Z1406 12),Z7062,(R u12 Z1406 12),(R u12 Z1406 12)⟩,(R Z2611 u82 82),Z4218⟩,⟨⟨(R u7 Z344 7),(R (R Z6018 u68 68) u111 111),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1814 u100 100),Z7221,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u121 Z2952 121),Z4624⟩,⟨⟨Z654,(R (R Z6776 u68 68) u111 111),Z654,Z654⟩,⟨(R u7 Z1986 7),Z7468,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3449,(R Z5245 u96 96)⟩,⟨⟨(R u84 (R (R Z1022 u68 68) u82 82) 84),(R (R Z6881 u68 68) u111 111),(R u84 (R (R Z1022 u68 68) u82 82) 84),(R u84 (R (R Z1022 u68 68) u82 82) 84)⟩,⟨(R u108 Z2271 108),Z7742,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3716,(R (R Z5515 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5685 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u64 Z1625 64),(R Z7090 u82 82),(R u64 Z1625 64),(R u64 Z1625 64)⟩,Z2667,(R Z4304 u120 120)⟩,⟨⟨(R u65 Z422 65),Z6682,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1844 u44 44),Z7266,(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u126 Z3204 126),Z4926⟩,⟨⟨Z695,(R (R Z6799 u68 68) u82 82),Z695,Z695⟩,⟨Z2052,(R Z7517 u82 82),Z2052,Z2052⟩,Z3521,(R Z5333 u93 93)⟩,⟨⟨Z1110,(R Z6903 u82 82),Z1110,Z1110⟩,⟨(R u126 Z2377 126),Z7818,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3783,(R Z5579 u93 93)⟩⟩,⟨⟨⟨Z269,(R Z5765 u120 120),Z269,Z269⟩,⟨Z1712,Z7146,Z1712,Z1712⟩,(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z4448 u96 96)⟩,⟨⟨Z486,(R Z6731 u68 68),Z486,Z486⟩,⟨Z1924,(R Z7314 u82 82),Z1924,Z1924⟩,Z3321,(R Z4984 u96 96)⟩,⟨⟨(R u12 Z771 12),(R Z6821 u68 68),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u121 Z2115 121),Z7605,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3589,Z5366⟩,⟨⟨(R Z1203 u20 20),(R Z6953 u82 82),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R Z2427 u63 63),Z3839,(R Z5603 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22768 ok22768)
