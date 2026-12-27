import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s42108 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522881) (lf 1044936278955327514) (lf 90117)) (node (lf 10625612834976808796176) (lf 102265050841116) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1597507) (lf 1053968763756265544) (lf 1597507) (lf 1597507)) (node (lf 108203214755541699262988326) (lf 828752500516749320) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 79791760605864921497911300) (lf 3473779) (lf 828755801064947750) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 116553870278696) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259970569) (lf 1130488178260787212) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030076833839) (lf 6051198665889813790732) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 46731190509573) (lf 125353654517800) (lf 972878686393663536) (lf 46731190509573)) (node (lf 11745452199) (lf 8486484153190006341676) (lf 11745452199) (lf 11745452199)) (node (lf 972894631594852500) (lf 1130494776941264932) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1693419988264583256) (lf 909831587729326092) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 32437539397651) (lf 1117009265149542484) (lf 8781541999571487998020) (lf 32437539397651)) (node (lf 9076653869361651925158) (lf 117660227125306) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869909) (lf 1130525566756962392) (lf 6241869909) (lf 6241869909)) (node (lf 3178773) (lf 8560199058696801173524) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335429) (lf 3260747) (lf 7231871362397781671968) (lf 1335429)) (node (lf 11208532131) (lf 10469572636) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 119861129461846) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143297191) (lf 828755799051681800) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9887652990688889487364) (lf 3441021) (lf 909828290939273254) (lf 9887652990688889487364)) (node (lf 90068884532266470469812234) (lf 1035947767908483112) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1810635) (lf 1130491477332590612) (lf 1810635) (lf 1810635)) (node (lf 1958065) (lf 7305586270103599759372) (lf 1958065) (lf 1958065))) (node (node (lf 1745045) (lf 11543085067) (lf 8560262124484747264048) (lf 1745045)) (node (lf 11879702701) (lf 7822284278442500816950) (lf 11879702701) (lf 11879702701)) (node (lf 135804250415303) (lf 1130511269750145062) (lf 135804250415303) (lf 135804250415303)) (node (lf 893021) (lf 7305586274501646270484) (lf 893021) (lf 893021))) (node (node (lf 120409073868947) (lf 15301640203) (lf 120409073868947) (lf 120409073868947)) (node (lf 32439015923739) (lf 954868679756546112) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245099679) (lf 7969624018563054534664) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293467) (lf 7231871356900223533078) (lf 3293467) (lf 3293467)))) (node (node (node (lf 2483101701) (lf 3440987) (lf 891817190561988640) (lf 2483101701)) (node (lf 125905692565667) (lf 8486529180390187106332) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369543813) (lf 126459138850916) (lf 15369543813) (lf 15369543813)) (node (lf 66527500738601) (lf 909828288926007304) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 81605370723245044590002182) (lf 774704907143184412) (lf 8560181054193896308774) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 100067101294636) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 1130511268676403222) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 7969714092754625363980) (lf 2023603) (lf 2023603))) (node (node (lf 118208171532435) (lf 12482723851) (lf 999907981276201030) (lf 118208171532435)) (node (lf 12282388627) (lf 8634040096878999814198) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882121) (lf 138001058758704) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195139) (lf 828753600833699860) (lf 3195139) (lf 3195139))) (node (node (lf 86322065875085) (lf 1117021359777448042) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362575917) (lf 9150548936441364922432) (lf 4362575917) (lf 4362575917)) (node (lf 15772475619) (lf 8781316786604770230280) (lf 15772475619) (lf 15772475619)) (node (lf 3326247) (lf 909831588400414742) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221666949) (lf 3457383) (lf 828755800930730020) (lf 13221666949)) (node (lf 88859811120685952419553286) (lf 981884780365135912) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217821732469624815622) (lf 1130493675550572552) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13355938164705535279146) (lf 7453376393276635529224) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1812127763) (lf 1116978478823964700) (lf 1044936280029069354) (lf 1812127763)) (node (lf 792728653582860428) (lf 105564659515436) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1744981) (lf 1130514567479771162) (lf 1744981) (lf 1744981)) (node (lf 974951) (lf 7969759128750899150860) (lf 974951) (lf 974951))) (node (node (lf 14563942549) (lf 119855827861576) (lf 909835989131280454) (lf 14563942549)) (node (lf 1396180759362289686) (lf 8043645209526441345082) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 12765570287955625001034) (lf 111063426048074) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3211529) (lf 891813891221798932) (lf 3211529) (lf 3211529))) (node (node (lf 6375596059) (lf 7895981168451274506268) (lf 6375596059) (lf 6375596059)) (node (lf 175926223011888) (lf 1053958868151468104) (lf 175926223011888) (lf 175926223011888)) (node (lf 128108474425541) (lf 7453178234893030866952) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244337) (lf 828752501724708890) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286727) (lf 3260741) (lf 7453376403172240179226) (lf 286727)) (node (lf 106113677910173) (lf 864776895194464284) (lf 106113677910173) (lf 106113677910173)) (node (lf 5033746499) (lf 8634040113371674230868) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643239) (lf 6272640657369000624136) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1138699) (lf 3375481) (lf 8781415882289246978086) (lf 1138699)) (node (lf 10920940892388331929636) (lf 126450682888232) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1663051) (lf 1130496974353940492) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 828743704692031500) (lf 7449927727) (lf 7449927727))) (node (node (lf 1243039678521843716) (lf 128652189450280) (lf 972881984928546864) (lf 1243039678521843716)) (node (lf 16040452263) (lf 126455380754476) (lf 16040452263) (lf 16040452263)) (node (lf 48934106587159) (lf 138001461313572) (lf 48934106587159) (lf 48934106587159)) (node (lf 141303956185305) (lf 8560172032700990390284) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 50031738707987) (lf 14362435670) (lf 8781695121958818873412) (lf 50031738707987)) (node (lf 9076653868811560468630) (lf 119859250413626) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810651) (lf 5534653800828964536328) (lf 1810651) (lf 1810651)) (node (lf 3293461) (lf 8781695095570539806740) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335431) (lf 3375445) (lf 7305676353091263610912) (lf 1335431)) (node (lf 11476983971) (lf 116558702215196) (lf 11476983971) (lf 11476983971)) (node (lf 55531042021443) (lf 128657222615126) (lf 55531042021443) (lf 55531042021443)) (node (lf 8781695141208057757862) (lf 7453250292487068925960) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11610988677) (lf 3359103) (lf 1071957877524906022) (lf 11610988677)) (node (lf 102815948431523) (lf 15435874344) (lf 102815948431523) (lf 102815948431523)) (node (lf 1810629) (lf 1130512368053829652) (lf 1810629) (lf 1810629)) (node (lf 2105521) (lf 828747003226963980) (lf 2105521) (lf 2105521))) (node (node (lf 14295408773) (lf 1116987274916986924) (lf 118760007991384) (lf 14295408773)) (node (lf 1466419) (lf 8412580088802280210486) (lf 1466419) (lf 1466419)) (node (lf 135804653068487) (lf 1130525563401519142) (lf 135804653068487) (lf 135804653068487)) (node (lf 2105595) (lf 855768601528057876) (lf 2105595) (lf 2105595))) (node (node (lf 8043618171440365453450) (lf 15704342535) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11584825526706189451290) (lf 1026926274868215872) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14967029918) (lf 5534689829625983565832) (lf 14967029918) (lf 14967029918)) (node (lf 3522845) (lf 828755799991205910) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3211615) (lf 7453367399271520305184) (lf 4630618117)) (node (lf 125905692565637) (lf 837764092583575592) (lf 125905692565637) (lf 125905692565637)) (node (lf 43435608825923) (lf 136354877866086) (lf 43435608825923) (lf 43435608825923)) (node (lf 15638257893) (lf 1071957875511640072) (lf 15638257893) (lf 15638257893))) (node (node (lf 1433735) (lf 85771235688476) (lf 8781559997477323096102) (lf 1433735)) (node (lf 24741897609229) (lf 7084387488397454164012) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 1130531059885998102) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 7453223273088327909388) (lf 1859795) (lf 1859795))) (node (node (lf 10805764245) (lf 1116994971498381370) (lf 999910180299456586) (lf 10805764245)) (node (lf 12013838485) (lf 8634058111277509328950) (lf 12013838485) (lf 12013838485)) (node (lf 136903762043093) (lf 1130514568956166192) (lf 136903762043093) (lf 136903762043093)) (node (lf 3260675) (lf 8191102047635353419796) (lf 3260675) (lf 3260675))) (node (node (lf 121506840682637) (lf 85766739132444) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691405487) (lf 8634058116775067467840) (lf 106115691405487) (lf 106115691405487)) (node (lf 15772442787) (lf 828744803935240200) (lf 15772442787) (lf 15772442787)) (node (lf 3162411) (lf 8560172038198548529174) (lf 3162411) (lf 3162411)))) (node (node (node (lf 188423) (lf 3391851) (lf 7453277329477995986980) (lf 188423)) (node (lf 127005875364007) (lf 102259413696552) (lf 127005875364007) (lf 127005875364007)) (node (lf 117661100425350) (lf 138001058430984) (lf 117661100425350) (lf 117661100425350)) (node (lf 129207851638955) (lf 8781541966586139164680) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10134659219) (lf 102258474024971) (lf 999903582290165802) (lf 10134659219)) (node (lf 96768634421388) (lf 9150449846254446313516) (lf 96768634421388) (lf 96768634421388)) (node (lf 48933972254741) (lf 1130493677161185312) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 7453277316283856453644) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416458889) (lf 125353654517832) (lf 1071965575716913222) (lf 12416458889)) (node (lf 105015777091751) (lf 954865381221662778) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287405265141786) (lf 138004280098920) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326217) (lf 7305793440084505690132) (lf 3326217) (lf 3326217))) (node (node (lf 12819112095) (lf 8486276978811053899804) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389089) (lf 1035945568885194824) (lf 106115691389089) (lf 106115691389089)) (node (lf 127558718603460) (lf 6493974564656153624584) (lf 127558718603460) (lf 127558718603460)) (node (lf 3408183) (lf 7305658335394219212826) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548875) (lf 3227975) (lf 8781559990880253329434) (lf 548875)) (node (lf 1335331) (lf 105563585773596) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 126458065109076) (lf 13624713411) (lf 13624713411)) (node (lf 135805324288199) (lf 7231871349203642138632) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 614411) (lf 3473785) (lf 7453277330577507614758) (lf 614411)) (node (lf 32438613270563) (lf 14227767336) (lf 32438613270563) (lf 32438613270563)) (node (lf 12175328519692063694858) (lf 1130511268005314572) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16040911023) (lf 7453151215494289850380) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537312403) (lf 864785695783780396) (lf 8560172052492199690288) (lf 10537312403)) (node (lf 35737416622125) (lf 9150638997438796218412) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232641470487) (lf 1130525563267301412) (lf 52232641470487) (lf 52232641470487)) (node (lf 1153058410315186360) (lf 8781541968785162420236) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 87421711769747) (lf 14630871130) (lf 8191327255104513048646) (lf 87421711769747)) (node (lf 12953526455) (lf 9150566947541339553850) (lf 12953526455) (lf 12953526455)) (node (lf 1810589) (lf 6124949611188743929864) (lf 1810589) (lf 1810589)) (node (lf 3227927) (lf 7453178242589612261398) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597579) (lf 3539285) (lf 7305703374689027883040) (lf 1597579)) (node (lf 15235113123) (lf 8412697168098940895260) (lf 15235113123) (lf 15235113123)) (node (lf 11953868501719538221060) (lf 125358956118106) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1908841) (lf 7231916385199915925512) (lf 1908841) (lf 1908841))) (node (node (lf 253969) (lf 3473791) (lf 1044939578295517222) (lf 253969)) (node (lf 129205167055019) (lf 1117018059967332392) (lf 129205167055019) (lf 129205167055019)) (node (lf 120959836651660) (lf 1130488178931875862) (lf 120959836651660) (lf 120959836651660)) (node (lf 974899) (lf 7969687071156861091852) (lf 974899) (lf 974899))) (node (node (lf 10256777044238822162438) (lf 1026920777309929479) (lf 891820490707484740) (lf 10256777044238822162438)) (node (lf 3959840803) (lf 963870381587365942) (lf 3959840803) (lf 3959840803)) (node (lf 8191327264458147414166) (lf 138001058709546) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 210014640652382) (lf 828750302298767380) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 18143888236557) (lf 16643981323) (lf 18143888236557) (lf 18143888236557)) (node (lf 1126004372998078634) (lf 7896161332227578953792) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7181475939) (lf 6493920521460625080328) (lf 7181475939) (lf 7181475939)) (node (lf 3277089) (lf 7453277321781414592534) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9463472261) (lf 3375461) (lf 8560181050895361425440) (lf 9463472261)) (node (lf 25841275035683) (lf 963864884028997672) (lf 25841275035683) (lf 25841275035683)) (node (lf 56630151028807) (lf 9150639028225121796196) (lf 56630151028807) (lf 56630151028807)) (node (lf 136355080093924) (lf 999903580008464392) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 2214731789) (lf 10470088732) (lf 7453277332776530870314) (lf 2214731789)) (node (lf 90671650296583557193433100) (lf 102266124582956) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14295916739) (lf 1130494776270176282) (lf 14295916739) (lf 14295916739)) (node (lf 991349) (lf 7231871351402665394188) (lf 991349) (lf 991349))) (node (node (lf 10805764233) (lf 981890281211904064) (lf 1044953873154637912) (lf 10805764233)) (node (lf 101167016476820) (lf 128655075131446) (lf 101167016476820) (lf 101167016476820)) (node (lf 136354006221012) (lf 16845881528) (lf 136354006221012) (lf 136354006221012)) (node (lf 3326211) (lf 7453250299084138692628) (lf 3326211) (lf 3326211))) (node (node (lf 990879889489084556) (lf 10469310492) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 7084410014100092207262) (lf 128655746220096) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 59930162520133) (lf 7453160220494521352200) (lf 59930162520133) (lf 59930162520133)) (node (lf 3309867) (lf 8781695096670051434518) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1237127) (lf 3162479) (lf 1044936279626416164) (lf 1237127)) (node (lf 1035927981531652230) (lf 1035930175722176552) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166964805) (lf 909801899371872264) (lf 48933166964805) (lf 48933166964805)) (node (lf 1126029114627145898) (lf 8191327221019652587528) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 10403111059) (lf 116553870016523) (lf 8781541985277836836906) (lf 10403111059)) (node (lf 7449485359) (lf 1035922479140896812) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726248130400518164) (lf 138001058627616) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712130743) (lf 104465953816588) (lf 16712130743) (lf 16712130743))) (node (node (lf 828750302433935496) (lf 136348502523976) (lf 1071967774740168778) (lf 828750302433935496)) (node (lf 105015642841255) (lf 1035930175722291258) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245001371) (lf 1130534361507938372) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 8781532965983954173972) (lf 3260685) (lf 3260685))) (node (node (lf 14966579355) (lf 8043600157037493141532) (lf 14966579355) (lf 14966579355)) (node (lf 141300197744801) (lf 1053962166686400584) (lf 141300197744801) (lf 141300197744801)) (node (lf 127558718357668) (lf 7305631303900850290696) (lf 127558718357668) (lf 127558718357668)) (node (lf 3391803) (lf 855777398023864346) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457353) (lf 855774099891585056) (lf 77978150488493595035746308)) (node (lf 3422871587) (lf 9150449837458353291292) (lf 3422871587) (lf 3422871587)) (node (lf 14161600707) (lf 9150611997831264501844) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526567) (lf 8191102041038283653128) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1663115) (lf 3219847) (lf 8781442903887011250214) (lf 1663115)) (node (lf 58827831861283) (lf 14362001448) (lf 58827831861283) (lf 58827831861283)) (node (lf 15772377291) (lf 1130531059214909452) (lf 15772377291) (lf 15772377291)) (node (lf 1958121) (lf 8781316788803793485836) (lf 1958121) (lf 1958121))) (node (node (lf 1286293) (lf 981879282806915079) (lf 7969903263730184568880) (lf 1286293)) (node (lf 35737416572945) (lf 8043618185729653817398) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311441748167) (lf 1130500274633703462) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056427) (lf 8781559983183671934988) (lf 2056427) (lf 2056427))) (node (node (lf 120407060603027) (lf 1053962168901124186) (lf 8560262138778398425162) (lf 120407060603027)) (node (lf 16711688377) (lf 136351925076026) (lf 16711688377) (lf 16711688377)) (node (lf 6376087631) (lf 855760904141242376) (lf 6376087631) (lf 6376087631)) (node (lf 3162395) (lf 8560009908611962896406) (lf 3162395) (lf 3162395)))) (node (node (node (lf 7158066364012550996100) (lf 3178841) (lf 882806692772347936) (lf 7158066364012550996100)) (node (lf 55528357437477) (lf 125354795368476) (lf 55528357437477) (lf 55528357437477)) (node (lf 15369543875) (lf 8486529214475047567450) (lf 15369543875) (lf 15369543875)) (node (lf 66527500755017) (lf 8560081958509419560968) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 647179) (lf 9060024331) (lf 8560172046994641551398) (lf 647179)) (node (lf 8633913991695816810634) (lf 7084369473998944649260) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6375989319) (lf 1130496975025029142) (lf 6375989319) (lf 6375989319)) (node (lf 13651122103079349665842) (lf 828750301761896460) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14429642899) (lf 1116992772475125814) (lf 1044942878038360132) (lf 14429642899)) (node (lf 1466531) (lf 8412670160794827784246) (lf 1466531) (lf 1466531)) (node (lf 9076798001593970114710) (lf 1130514568553513002) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018049) (lf 7969714097152671875092) (lf 17249018049) (lf 17249018049))) (node (node (lf 51129505521677) (lf 1117018061242564708) (lf 51129505521677) (lf 51129505521677)) (node (lf 9224227823600260169882) (lf 8634031095177303195712) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15504023779) (lf 7453151213295266594824) (lf 15504023779) (lf 15504023779)) (node (lf 3211559) (lf 909828289865531414) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3506533) (lf 828753601907441700) (lf 10000375941)) (node (lf 30239724199971) (lf 1035922479140667432) (lf 30239724199971) (lf 30239724199971)) (node (lf 56630687883331) (lf 1130484879457419272) (lf 56630687883331) (lf 56630687883331)) (node (lf 59930565173291) (lf 7453367386077380771848) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 3288604689) (lf 1026906486276390940) (lf 891813892698193962) (lf 3288604689)) (node (lf 97318390292645) (lf 864785691287486508) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134419) (lf 138001058578458) (lf 14430134419) (lf 14430134419)) (node (lf 991351) (lf 8560036924712169029644) (lf 991351) (lf 991351))) (node (node (lf 14563860617) (lf 1116998270033264704) (lf 1071984267011932264) (lf 14563860617)) (node (lf 30239992635415) (lf 9150639002936354357302) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398212635) (lf 138004280049768) (lf 51133398212635) (lf 51133398212635)) (node (lf 3514795) (lf 7305703368091958116372) (lf 3514795) (lf 3514795))) (node (node (lf 2214846491) (lf 6862963500321660567580) (lf 2214846491) (lf 2214846491)) (node (lf 864796144030826654) (lf 981901273039798344) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 107598678076773038304280612) (lf 6125012661583527231496) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457325) (lf 7305631313796454940698) (lf 3457325) (lf 3457325)))) (node (node (node (lf 40134925950981) (lf 3482023) (lf 7453376408669798318116) (lf 40134925950981)) (node (lf 57727112241189) (lf 963875879145439272) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166964745) (lf 1130531058946473992) (lf 48933166964745) (lf 48933166964745)) (node (lf 1639370194860933164) (lf 8781695088973470040072) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 14161240211) (lf 119856096297000) (lf 104465954111536) (lf 14161240211)) (node (lf 11879702699) (lf 8634031084182186917932) (lf 11879702699) (lf 11879702699)) (node (lf 119311307415701) (lf 1130514567882424352) (lf 119311307415701) (lf 119311307415701)) (node (lf 1117028512710705334) (lf 972878683977744396) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 972878685320429704) (lf 14228217940) (lf 1071984267414585448) (lf 972878685320429704)) (node (lf 135802505322663) (lf 116560715481146) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956933029609626) (lf 1130534361642156102) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244303) (lf 8560181044298291658772) (lf 3244303) (lf 3244303))) (node (node (lf 8191210140627843104918) (lf 837755297430192156) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 869299194036617376) (lf 15704342600) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 57731273252903) (lf 8781370829800298774536) (lf 57731273252903) (lf 57731273252903)) (node (lf 3350935) (lf 882806692369694746) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 909831588668850202) (lf 155653)) (node (lf 1297054836638056464) (lf 8412553052910864777244) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 4765294659) (lf 1117019159478976584) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118569510) (lf 7305649318299359805448) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 9740205152082650513412) (lf 3506547) (lf 7305676356389798494246) (lf 9740205152082650513412)) (node (lf 57727649128485) (lf 117653516124200) (lf 57727649128485) (lf 57727649128485)) (node (lf 57730333745161) (lf 1130491476795719692) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449960527) (lf 6124985642184786214924) (lf 7449960527) (lf 7449960527))) (node (node (lf 1243008891726479364) (lf 126452897726504) (lf 1044936280431722544) (lf 1243008891726479364)) (node (lf 12819226795) (lf 8634058105779951190060) (lf 12819226795) (lf 12819226795)) (node (lf 990909030104334484) (lf 1130496975964553252) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1693419988130267224) (lf 999903580276899852) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 50029725442067) (lf 981902375571374166) (lf 8560199085085080240196) (lf 50029725442067)) (node (lf 9076653869361651925142) (lf 8486466146488078221370) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869853) (lf 1130531064717836382) (lf 6241869853) (lf 6241869853)) (node (lf 3195157) (lf 8781559987581718446100) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597573) (lf 3293515) (lf 7305658338692754096160) (lf 1597573)) (node (lf 11476967587) (lf 1026906483658915868) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 8634058128869695373398) (lf 1613893) (lf 1613893)) (node (lf 135805189808295) (lf 855777396815904776) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9887652997286160605194) (lf 3473789) (lf 972878685722574886) (lf 9887652997286160605194)) (node (lf 90068884532267569981440010) (lf 1053962166686400552) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663117) (lf 1130494775867523092) (lf 1663117) (lf 1663117)) (node (lf 2105577) (lf 7453160222693544607756) (lf 2105577) (lf 2105577))) (node (node (lf 10537312389) (lf 11543863340) (lf 107764891713604) (lf 10537312389)) (node (lf 12953460911) (lf 7896071254737473241142) (lf 12953460911) (lf 12953460911)) (node (lf 119311441649815) (lf 1130512369261789222) (lf 119311441649815) (lf 119311441649815)) (node (lf 892989) (lf 7453160227091591118868) (lf 892989) (lf 892989))) (node (node (lf 6862900449933387776138) (lf 15301959780) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1414163272303001642) (lf 963875879145504832) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 14967062742) (lf 8190984947447971807240) (lf 14967062742) (lf 14967062742)) (node (lf 3375389) (lf 7305658333195195957270) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630585349) (lf 3473755) (lf 909831589071503392) (lf 4630585349)) (node (lf 15369281699) (lf 8634112140179386712092) (lf 15369281699) (lf 15369281699)) (node (lf 125908377182341) (lf 128658162139236) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731139051561) (lf 972878683709308936) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1302667) (lf 819740903416971292) (lf 7969903258232626429990) (lf 1302667)) (node (lf 33538393350187) (lf 8412535047308448284716) (lf 33538393350187) (lf 33538393350187)) (node (lf 6107603027) (lf 1130512368188047382) (lf 6107603027) (lf 6107603027)) (node (lf 2056419) (lf 8560009903114404757516) (lf 2056419) (lf 2056419))) (node (node (lf 118209782145171) (lf 12483387450) (lf 1044943977549987910) (lf 118209782145171)) (node (lf 12550824099) (lf 9150548930943806783542) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865737) (lf 138001461411888) (lf 66526426865737) (lf 66526426865737)) (node (lf 3219847) (lf 7231871355800711905300) (lf 3219847) (lf 3219847))) (node (node (lf 121506572230805) (lf 774704900767809564) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362575901) (lf 119859653066816) (lf 4362575901) (lf 4362575901)) (node (lf 15504007363) (lf 5682272789415183171592) (lf 15504007363) (lf 15504007363)) (node (lf 3424553) (lf 7305793441184017317910) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221798021) (lf 3309929) (lf 7453250307880231714852) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 12214255656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768226848774) (lf 1130494775062216712) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13355929156955920744490) (lf 7969885227341442498568) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 3422740499) (lf 94560953106439) (lf 1071957877793341482) (lf 3422740499)) (node (lf 96768634470564) (lf 8412580083304722071596) (lf 96768634470564) (lf 96768634470564)) (node (lf 51132995625029) (lf 1130525562596212762) (lf 51132995625029) (lf 51132995625029)) (node (lf 974935) (lf 828759097855049740) (lf 974935) (lf 974935))) (node (node (lf 12416360585) (lf 119856096297032) (lf 972886383914582086) (lf 12416360585)) (node (lf 11437512780695877238806) (lf 105565599039546) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765570287955625000986) (lf 138002266832970) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3227913) (lf 909828289731313684) (lf 3227913) (lf 3227913))) (node (node (lf 6375596055) (lf 8043555121041219354652) (lf 6375596055) (lf 6375596055)) (node (lf 175926223011872) (lf 1117009263874179144) (lf 175926223011872) (lf 175926223011872)) (node (lf 128108474425509) (lf 8559982879317617229832) (lf 128108474425509) (lf 128108474425509)) (node (lf 3260721) (lf 7453223280784909303834) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548871) (lf 3342661) (lf 7969885237237047148570) (lf 548871)) (node (lf 12953329823) (lf 7822284264148849655836) (lf 12953329823) (lf 12953329823)) (node (lf 5570650179) (lf 119860995244116) (lf 5570650179) (lf 5570650179)) (node (lf 135805726957799) (lf 6494001586253917896712) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 106507) (lf 3408249) (lf 828759099599880230) (lf 106507)) (node (lf 10920940888539839889416) (lf 128649974579240) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 58829979639883) (lf 1130500272888872972) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503516619794991923246) (lf 855765302456254476) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10537312403) (lf 136348502523944) (lf 1044939578966605872) (lf 10537312403)) (node (lf 16040583343) (lf 128654404042796) (lf 16040583343) (lf 16040583343)) (node (lf 52232775721031) (lf 1130511269615927332) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303956054201) (lf 7453376395475658784780) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 85231410240267290920763402) (lf 1026938369496236043) (lf 7969903275824812474438) (lf 85231410240267290920763402)) (node (lf 12953526455) (lf 8412697184591615311930) (lf 12953526455) (lf 12953526455)) (node (lf 14832853149) (lf 5682227753418909384712) (lf 14832853149) (lf 14832853149)) (node (lf 3326229) (lf 828747003898052630) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597575) (lf 3391829) (lf 7453250305681208459296) (lf 1597575)) (node (lf 12013854883) (lf 8412670146501176623132) (lf 12013854883) (lf 12013854883)) (node (lf 55531042054213) (lf 136353804124246) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076843046387410583718) (lf 8560054936911655288840) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11611119757) (lf 3383707) (lf 891817190964641830) (lf 11611119757)) (node (lf 129204227498147) (lf 15704342568) (lf 129204227498147) (lf 129204227498147)) (node (lf 1613965) (lf 1130514567077117972) (lf 1613965) (lf 1613965)) (node (lf 140753462165680) (lf 855768600991186956) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 1237015) (lf 100064618414134) (lf 122058542874718) (lf 1237015)) (node (lf 3959873587) (lf 8486367065097252634678) (lf 3959873587) (lf 3959873587)) (node (lf 122609976533143) (lf 1130531060959739942) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056413) (lf 7231817312605183361044) (lf 2056413) (lf 2056413))) (node (node (lf 8043618172539877081226) (lf 15704342539) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911276715) (lf 1035933474257174592) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610177982622) (lf 5682263782215928414216) (lf 122610177982622) (lf 122610177982622)) (node (lf 3178785) (lf 7453250300183650320406) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483200005) (lf 3277151) (lf 8560172043696106668064) (lf 2483200005)) (node (lf 15369281669) (lf 864785690750451752) (lf 15369281669) (lf 15369281669)) (node (lf 47833655337027) (lf 136355146301546) (lf 47833655337027) (lf 47833655337027)) (node (lf 136904835916005) (lf 891817188951375880) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433759) (lf 954848891969896476) (lf 8560262118987189125158) (lf 1433759)) (node (lf 59926403964941) (lf 7822257251347178405932) (lf 59926403964941) (lf 59926403964941)) (node (lf 102157552558725185994768402) (lf 1130534358420930582) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1859763) (lf 7969732107153134878732) (lf 1859763) (lf 1859763))) (node (node (lf 10134659209) (lf 105562176553024) (lf 1044946176573243466) (lf 10134659209)) (node (lf 12416491669) (lf 9150566945342316298294) (lf 12416491669) (lf 12416491669)) (node (lf 14564384981) (lf 1130525564072607792) (lf 14564384981) (lf 14564384981)) (node (lf 3285391) (lf 8560036929110215540756) (lf 3285391) (lf 3285391))) (node (node (lf 121506572181645) (lf 954848888546983964) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691405471) (lf 9150566950839874437184) (lf 106115691405471) (lf 106115691405471)) (node (lf 1876069) (lf 855766401699463176) (lf 1876069) (lf 1876069)) (node (lf 3195179) (lf 7969885235038023893014) (lf 3195179) (lf 3195179)))) (node (node (node (lf 319495) (lf 3441003) (lf 7969786163542802956324) (lf 319495)) (node (lf 819750800901554310) (lf 954865381221548072) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 126457193447558) (lf 138001461084168) (lf 126457193447558) (lf 126457193447558)) (node (lf 1126030764498763978) (lf 7969903241739952013320) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 10403094675) (lf 102263909990440) (lf 8560172049193664806954) (lf 10403094675)) (node (lf 1433647) (lf 954857684640268332) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632900) (lf 1130494776672829472) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986667575) (lf 7969786150348663422988) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563942537) (lf 126452897726536) (lf 972888582937837642) (lf 14563942537)) (node (lf 105015777091735) (lf 963872580610621498) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610379350219) (lf 138004682752110) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178765) (lf 7453367392674450538516) (lf 3178765) (lf 3178765))) (node (node (lf 14966595743) (lf 8633850931400998748188) (lf 14966595743) (lf 14966595743)) (node (lf 141300197744825) (lf 1053959967663112264) (lf 141300197744825) (lf 141300197744825)) (node (lf 127558718603428) (lf 828750301493461000) (lf 127558718603428) (lf 127558718603428)) (node (lf 3424567) (lf 7453232287984164061210) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286739) (lf 3260743) (lf 6125057710773940551712) (lf 286739)) (node (lf 2617548835) (lf 8412580074508629049372) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 128657088397396) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288167) (lf 7305658325498614562824) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1155211) (lf 3506553) (lf 7969786164642314584102) (lf 1155211)) (node (lf 58827831877675) (lf 1026937269984591912) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 1130512367516958732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411994799) (lf 7969660049559096819724) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117108525670547) (lf 94567060275244) (lf 7453376415266868084784) (lf 117108525670547)) (node (lf 35737416622121) (lf 7084387493895012302902) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232641372183) (lf 1130531060825522212) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153058410315055288) (lf 7969903243938975268876) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 102815008792731) (lf 1026940568519524363) (lf 8560262136579375169606) (lf 102815008792731)) (node (lf 136902151184567) (lf 125356808634426) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 6272523563778688778248) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 7231844335302459260950) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3359063) (lf 7453277327278972731424) (lf 1335443)) (node (lf 8338730055520019054755) (lf 8486484144393913319452) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940559313576148996) (lf 126458467762266) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500755045) (lf 7305703361494888349704) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 385041) (lf 3539327) (lf 7305793449980110340134) (lf 385041)) (node (lf 129205167022243) (lf 1117019159478976552) (lf 129205167022243) (lf 129205167022243)) (node (lf 5302214727) (lf 1130491477466808342) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 6051252709085342334988) (lf 811091) (lf 811091))) (node (node (lf 10256777044239291965446) (lf 1026920779927552054) (lf 909834889216999492) (lf 10256777044239291965446)) (node (lf 3959840787) (lf 12214403126) (lf 3959840787) (lf 3959840787)) (node (lf 9076798002144061571222) (lf 138001461362730) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 25636552814) (lf 855771900062990356) (lf 25636552814) (lf 25636552814))) (node (node (lf 51129505521691) (lf 16644137080) (lf 51129505521691) (lf 51129505521691)) (node (lf 1126004372998078618) (lf 116561118134336) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7181492323) (lf 828743704423596040) (lf 7181492323) (lf 7181492323)) (node (lf 3195173) (lf 104465953898518) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3391845) (lf 7969903254934091546656) (lf 10000343173)) (node (lf 30239321546787) (lf 981879282806915112) (lf 30239321546787) (lf 30239321546787)) (node (lf 56630687899719) (lf 137998776573974) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925227) (lf 1044939576282251272) (lf 1925227) (lf 1925227))) (node (node (lf 3288473613) (lf 10469212171) (lf 7969786166841337839658) (lf 3288473613)) (node (lf 90673421238059478307651620) (lf 8412553061706957799468) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14295916691) (lf 765696606900404250) (lf 14295916691) (lf 14295916691)) (node (lf 958565) (lf 7305658327697637818380) (lf 958565) (lf 958565))) (node (node (lf 12416458903) (lf 12886007872) (lf 1071975470918910040) (lf 12416458903)) (node (lf 11946721428) (lf 136351656640566) (lf 11946721428) (lf 11946721428)) (node (lf 1794139) (lf 138001998348358) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 8560054943508725055508) (lf 3350935) (lf 3350935))) (node (node (lf 990878240020267148) (lf 1026906483658653724) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 864796144299327662) (lf 136352327729216) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 59930430971973) (lf 7969669054559328321544) (lf 59930430971973) (lf 59930430971973)) (node (lf 3326251) (lf 6051252716781923729434) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1368199) (lf 3285391) (lf 909831589339938852) (lf 1368199)) (node (lf 8486322024707295297670) (lf 1053944574500093992) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 1130514566271811592) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742821) (lf 8560262102494514708488) (lf 7315742821) (lf 7315742821))) (node (node (lf 12013723795) (lf 117656804573224) (lf 8191264189316566958122) (lf 12013723795)) (node (lf 3154468903) (lf 1116987273641525292) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530437) (lf 138001461280800) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781975) (lf 882806691430170636) (lf 16577781975) (lf 16577781975))) (node (node (lf 972865490509791368) (lf 963886877550231636) (lf 999917877283504216) (lf 972865490509791368)) (node (lf 105015642841239) (lf 1053944574500208698) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410684874907) (lf 1130514570432561222) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293453) (lf 7453376399873705295892) (lf 3293453) (lf 3293453))) (node (node (lf 12819095703) (lf 100066027552796) (lf 12819095703) (lf 12819095703)) (node (lf 106115288670369) (lf 1117012562409111624) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892455) (lf 7453205256490795139080) (lf 1892455) (lf 1892455)) (node (lf 3440955) (lf 7453250302382673575962) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 7453223284083444187168) (lf 1106053)) (node (lf 6644097059) (lf 954848888547246108) (lf 6644097059) (lf 6644097059)) (node (lf 15235342531) (lf 8634112170965712289876) (lf 15235342531) (lf 15235342531)) (node (lf 127008828350631) (lf 8560036922513145774088) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1155085) (lf 3375485) (lf 104465954029606) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 1053959967663112232) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314768067) (lf 1130534357749841932) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040927409) (lf 828744804203675660) (lf 16040927409) (lf 16040927409))) (node (node (lf 14295474325) (lf 981879282806915083) (lf 8191264192615101841456) (lf 14295474325)) (node (lf 91880723694654925561987088) (lf 102266795671606) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610110881991) (lf 101166210785318) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056411) (lf 8560289126291302236172) (lf 2056411) (lf 2056411))) (node (node (lf 120409073885339) (lf 1117012563684425818) (lf 8781695125257353756746) (lf 120409073885339)) (node (lf 2039993) (lf 8634112156672061128762) (lf 2039993) (lf 2039993)) (node (lf 6376087583) (lf 7231754255613330292744) (lf 6376087583) (lf 6376087583)) (node (lf 3195163) (lf 828752501456273430) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1089541) (lf 3277145) (lf 891813892027105312) (lf 1089541)) (node (lf 10773096719422698307588) (lf 126454307012636) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 125908377182403) (lf 9150612001129799385178) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500754985) (lf 104465953783816) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 385055) (lf 1105931) (lf 8781532975879558823974) (lf 385055)) (node (lf 8633913990596238000266) (lf 819749695013699628) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449731143) (lf 1130500273559961622) (lf 7449731143) (lf 7449731143)) (node (lf 2056439) (lf 855771899526119436) (lf 2056439) (lf 2056439))) (node (node (lf 12282224791) (lf 102263910105146) (lf 1071964475802632260) (lf 12282224791)) (node (lf 1466515) (lf 8634031089679745056822) (lf 1466515) (lf 1466515)) (node (lf 1777753) (lf 1130525563669954602) (lf 1777753) (lf 1777753)) (node (lf 2105537) (lf 8560009907512451268628) (lf 2105537) (lf 2105537))) (node (node (lf 85837127663780156267462668) (lf 1053968765970890854) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575931) (lf 117660629778496) (lf 4362575931) (lf 4362575931)) (node (lf 15772459235) (lf 7969660047360073564168) (lf 15772459235) (lf 15772459235)) (node (lf 3227943) (lf 972878684648833046) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074117765) (lf 3539301) (lf 7453232293481722200100) (lf 11074117765)) (node (lf 88858040197222780681601030) (lf 1053936877918584872) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630687948871) (lf 1130485978969063432) (lf 56630687948871) (lf 56630687948871)) (node (lf 61030076604459) (lf 7969876220142187741192) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1204243) (lf 1035913685262712860) (lf 909828291207708714) (lf 1204243)) (node (lf 97318390292621) (lf 7822284272944942678060) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569923) (lf 138001461231642) (lf 14698569923) (lf 14698569923)) (node (lf 8121147495) (lf 828755799320117260) (lf 8121147495) (lf 8121147495))) (node (node (lf 14564139159) (lf 116557292929096) (lf 891820491110137924) (lf 14564139159)) (node (lf 65424633159703) (lf 864793387868880954) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909905995) (lf 138004682702958) (lf 52232909905995) (lf 52232909905995)) (node (lf 3547567) (lf 7453277320681902964756) (lf 3547567) (lf 3547567))) (node (node (lf 2214846487) (lf 7084324429206577840156) (lf 2214846487) (lf 2214846487)) (node (lf 860289795624386718) (lf 14227767368) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 107598678058756990325784612) (lf 828747002958528520) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522861) (lf 7453205266386399789082) (lf 3522861) (lf 3522861)))) (node (node (node (lf 40134926016521) (lf 3359091) (lf 7969885242734605287460) (lf 40134926016521)) (node (lf 26940786663433) (lf 981890277923356712) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259986953) (lf 1130534357481406472) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 5534689831825006821388) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 1105960) (lf 882806693846089776) (lf 7748434236364146507923)) (node (lf 11879702695) (lf 9150539918246993887276) (lf 11879702695) (lf 11879702695)) (node (lf 121510330671253) (lf 1130525562998865952) (lf 121510330671253) (lf 121510330671253)) (node (lf 2039929) (lf 1044936278015803404) (lf 2039929) (lf 2039929))) (node (node (lf 972878685320413320) (lf 1026937269984591883) (lf 7453376426261984362564) (lf 972878685320413320)) (node (lf 135802505322647) (lf 8486457139288823463994) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224362949183415074970) (lf 1130525565817438282) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260687) (lf 8781541973183208931348) (lf 3260687) (lf 3260687))) (node (node (lf 1318945) (lf 7822257242551085383708) (lf 1318945) (lf 1318945)) (node (lf 1153027620231119024) (lf 16643981384) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 61029808136231) (lf 6125057697579801018376) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375425) (lf 891813891624452122) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 7305793443383040573466) (lf 286725)) (node (lf 1297071879269629968) (lf 8633913981795782049820) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 5033730115) (lf 1117021358502264904) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777123) (lf 7453223270889304653832) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 9740205152083120300038) (lf 3539315) (lf 7453250308979743342630) (lf 9740205152083120300038)) (node (lf 57727112224777) (lf 589864) (lf 57727112224777) (lf 57727112224777)) (node (lf 12101532535098123534404) (lf 1130493675819008012) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7449960495) (lf 6272559594774731063308) (lf 7449960495) (lf 7449960495))) (node (node (lf 10182981046450943836164) (lf 126450682626059) (lf 1071957878195994672) (lf 10182981046450943836164)) (node (lf 16040452267) (lf 9150566939844758159404) (lf 16040452267) (lf 16040452267)) (node (lf 990910679573102740) (lf 1130500274499485732) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 141303956300009) (lf 7305793435686459179020) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 50031738724379) (lf 14362402902) (lf 8560262135479863541828) (lf 50031738724379)) (node (lf 9076626847213796245654) (lf 8634040099078023069754) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820701) (lf 1130534363252768862) (lf 6241820701) (lf 6241820701)) (node (lf 3227925) (lf 8560262109091584475156) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1138823) (lf 3342667) (lf 7453232291282698944544) (lf 1138823)) (node (lf 12013838499) (lf 1035913683047874588) (lf 12013838499) (lf 12013838499)) (node (lf 46734143692867) (lf 125358687682646) (lf 46734143692867) (lf 46734143692867)) (node (lf 9076870068535266394310) (lf 7231889363602151653384) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9887652997285959254020) (lf 3506557) (lf 999900283486847014) (lf 9887652997285959254020)) (node (lf 102816082665643) (lf 1117012562409111592) (lf 102816082665643) (lf 102816082665643)) (node (lf 14832722117) (lf 1130496974890811412) (lf 14832722117) (lf 14832722117)) (node (lf 17248886961) (lf 8559964867118130970636) (lf 17248886961) (lf 17248886961))) (node (node (lf 117108525670533) (lf 1035922479140667399) (lf 108864403341382) (lf 117108525670533)) (node (lf 12953460909) (lf 8043645207327418089526) (lf 12953460909) (lf 12953460909)) (node (lf 122609976631495) (lf 909818392046288934) (lf 122609976631495) (lf 122609976631495)) (node (lf 761917) (lf 8559964871516177481748) (lf 761917) (lf 761917))) (node (node (lf 8043492070650799079562) (lf 15436144742) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1414163272303001626) (lf 981890277923422272) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 122610177982622) (lf 8559919828922833928200) (lf 122610177982622) (lf 122610177982622)) (node (lf 3391773) (lf 7453232285785140805654) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409392645) (lf 3490139) (lf 1044939577892864032) (lf 1409392645)) (node (lf 11611185285) (lf 9150638988642703196188) (lf 11611185285) (lf 11611185285)) (node (lf 1026937276495052932) (lf 136354743648356) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500509225) (lf 999900281473581064) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1433739) (lf 837755296490422283) (lf 8191264187117543702566) (lf 1433739)) (node (lf 26941055131661) (lf 8633895976193365557292) (lf 26941055131661) (lf 26941055131661)) (node (lf 5704933443) (lf 1130514567211335702) (lf 5704933443) (lf 5704933443)) (node (lf 2056403) (lf 6493992581253686394892) (lf 2056403) (lf 2056403))) (node (node (lf 118209782210711) (lf 1026922976333217803) (lf 1071965575314260038) (lf 118209782210711)) (node (lf 12550824083) (lf 119858981978166) (lf 12550824083) (lf 12550824083)) (node (lf 1549287205854937160) (lf 1130511270421233712) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3227907) (lf 7305658332095684329492) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230797) (lf 819740897712603164) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094009373) (lf 8412697187890150195264) (lf 4094009373) (lf 4094009373)) (node (lf 15504007331) (lf 5903633718300100444168) (lf 15504007331) (lf 15504007331)) (node (lf 3457321) (lf 7453367393773962166294) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1105927) (lf 3342697) (lf 7969759141945038684196) (lf 1105927)) (node (lf 100617059360931) (lf 1026920777309929512) (lf 100617059360931) (lf 100617059360931)) (node (lf 98531217821735768159698950) (lf 1130496974085505032) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13355938164155175485482) (lf 8191246156226359771144) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 5570224147) (lf 94560953106443) (lf 909831589742592042) (lf 5570224147)) (node (lf 96768634470540) (lf 8486367059599694495788) (lf 96768634470540) (lf 96768634470540)) (node (lf 46734814781461) (lf 1130531060154433562) (lf 46734814781461) (lf 46734814781461)) (node (lf 974903) (lf 7231916387398939181068) (lf 974903) (lf 974903))) (node (node (lf 14563844233) (lf 1105992) (lf 999907981678854214) (lf 14563844233)) (node (lf 1396180759362191382) (lf 8412580091001303466042) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 12765570287955624935450) (lf 138003206357080) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3260681) (lf 1044936278552674324) (lf 3260681) (lf 3260681))) (node (node (lf 10805829787) (lf 94568469331996) (lf 10805829787) (lf 10805829787)) (node (lf 1441187618913386528) (lf 14362001480) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 125909316706469) (lf 6125039683181291503624) (lf 125909316706469) (lf 125909316706469)) (node (lf 3309873) (lf 828753601236353050) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 155659) (lf 3162439) (lf 8191264180520473935898) (lf 155659)) (node (lf 12953329821) (lf 7896071240443822080028) (lf 12953329821) (lf 12953329821)) (node (lf 6644392003) (lf 8486484175180238897236) (lf 6644392003) (lf 6644392003)) (node (lf 131407277777095) (lf 828753600028393480) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 221195) (lf 3424633) (lf 855780697364103206) (lf 221195)) (node (lf 1400875) (lf 136347495497768) (lf 1400875) (lf 1400875)) (node (lf 12175256455500754599946) (lf 138001058463756) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943847) (lf 7231790286609372577804) (lf 16040943847) (lf 16040943847))) (node (node (lf 1220755) (lf 136348770959400) (lf 7453367408067613327408) (lf 1220755)) (node (lf 8781505959783715651750) (lf 136350985551916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232775720983) (lf 1130512369127571492) (lf 52232775720983) (lf 52232775720983)) (node (lf 136904835801273) (lf 7969885229540465754124) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85232590831888008332066826) (lf 14630838362) (lf 8560199086184591867974) (lf 85232590831888008332066826)) (node (lf 1515703) (lf 8486484160886587736122) (lf 1515703) (lf 1515703)) (node (lf 1810645) (lf 5903588682303826657288) (lf 1810645) (lf 1810645)) (node (lf 3162391) (lf 7231817313704694988822) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204363) (lf 3424597) (lf 8560054950105794822176) (lf 1204363)) (node (lf 15235080355) (lf 8412679153700431380508) (lf 15235080355) (lf 15235080355)) (node (lf 46734143692805) (lf 8486529212276024311894) (lf 46734143692805) (lf 46734143692805)) (node (lf 9076870068535266164902) (lf 828759097586614280) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 774704907278172292) (lf 3408255) (lf 909831589474156582) (lf 774704907278172292)) (node (lf 129205167038635) (lf 16643981352) (lf 129205167038635) (lf 129205167038635)) (node (lf 1810573) (lf 1130525562193559572) (lf 1810573) (lf 1810573)) (node (lf 974947) (lf 7305604284502109274124) (lf 974947) (lf 974947))) (node (node (lf 10256632915856606773254) (lf 12214255627) (lf 127556101013608) (lf 10256632915856606773254)) (node (lf 3691405347) (lf 9150449851752004452406) (lf 3691405347) (lf 3691405347)) (node (lf 135804116066455) (lf 1130534359494672422) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105565) (lf 7453178241490100633620) (lf 2105565) (lf 2105565))) (node (node (lf 1286173) (lf 15704612970) (lf 1286173) (lf 1286173)) (node (lf 105015911276699) (lf 1053947873035092032) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859683) (lf 5903624711100845686792) (lf 1859683) (lf 1859683)) (node (lf 3211553) (lf 7231916392896497319958) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 7453376406470775062560) (lf 4630683653)) (node (lf 1026915284114751620) (lf 94562832187432) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56629748359235) (lf 8634112179761805312100) (lf 56629748359235) (lf 56629748359235)) (node (lf 16712016103) (lf 909831587460890632) (lf 16712016103) (lf 16712016103))) (node (node (lf 95668115947654) (lf 963856091224653852) (lf 828759099868315690) (lf 95668115947654)) (node (lf 26941055082509) (lf 7896044227642150830124) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430150867) (lf 1130491477735243802) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 6494001588452941152268) (lf 1728691) (lf 1728691))) (node (node (lf 12416376981) (lf 105562444988480) (lf 1071967774337515594) (lf 12416376981)) (node (lf 12349489316) (lf 125356540198966) (lf 12349489316) (lf 12349489316)) (node (lf 16711885015) (lf 1130531061630828592) (lf 16711885015) (lf 16711885015)) (node (lf 3293443) (lf 8781397857995132813332) (lf 3293443) (lf 3293443))) (node (node (lf 720662262378037388) (lf 963856087935942684) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015911309487) (lf 125357211287616) (lf 105015911309487) (lf 105015911309487)) (node (lf 59930430972003) (lf 7231799291609604079624) (lf 59930430972003) (lf 59930430972003)) (node (lf 3244331) (lf 8560181045397803286550) (lf 3244331) (lf 3244331)))) (node (node (node (lf 581639) (lf 3457387) (lf 8560081973902582349860) (lf 581639)) (node (lf 1035923583015338118) (lf 981886979388424232) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 126458200121478) (lf 1130511267736879112) (lf 126458200121478) (lf 126458200121478)) (node (lf 1126030764498763946) (lf 8191264170624869285896) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 12013707411) (lf 9060286504) (lf 7453376411968333201450) (lf 12013707411)) (node (lf 3288719403) (lf 963864884029227052) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726248130400632852) (lf 1130496975696117792) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130791) (lf 8191147079233580695564) (lf 16712130791) (lf 16712130791))) (node (node (lf 14564139169) (lf 126453166161992) (lf 999910180702109770) (lf 14564139169)) (node (lf 135802505339063) (lf 981886979388538938) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610379350171) (lf 1130512371275055172) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195149) (lf 7969876226739257507860) (lf 3195149) (lf 3195149))) (node (node (lf 10671579287) (lf 9150359765465805717532) (lf 10671579287) (lf 10671579287)) (node (lf 106115691323553) (lf 1117010363385823304) (lf 106115691323553) (lf 106115691323553)) (node (lf 1044961022799544484) (lf 855771899257683976) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3522871) (lf 8191102050933888303130) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548883) (lf 3293511) (lf 6272631663363885400096) (lf 548883)) (node (lf 2885984291) (lf 8486367050803601473564) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 136353669906516) (lf 15235326147) (lf 15235326147)) (node (lf 128108608413863) (lf 7453232278088559411208) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1269899) (lf 3539321) (lf 8191147093527231856678) (lf 1269899)) (node (lf 32438747488291) (lf 1035944469373550632) (lf 32438747488291) (lf 32438747488291)) (node (lf 14698504387) (lf 1130514566540247052) (lf 14698504387) (lf 14698504387)) (node (lf 131407344877742) (lf 8191020978444014092300) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14295408787) (lf 94567328710700) (lf 7969885249331675054128) (lf 14295408787)) (node (lf 35737416605737) (lf 837769591081353270) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511432038939215151174) (lf 1130534359360454692) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1121531562716496056) (lf 8191264172823892541452) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 120407194837147) (lf 1035947770123173978) (lf 8560289158177139441734) (lf 120407194837147)) (node (lf 16711622839) (lf 126456320278586) (lf 16711622839) (lf 16711622839)) (node (lf 52232909938767) (lf 6493884492663606050824) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293463) (lf 7305631311597431685142) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597587) (lf 3424599) (lf 8560081971703559094304) (lf 1597587)) (node (lf 1351717) (lf 8634058096983858167836) (lf 1351717) (lf 1351717)) (node (lf 11953940565910645915652) (lf 128657491050586) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 57731273498697) (lf 7453277314084833198088) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 647185) (lf 85771235328007) (lf 7453367402570055188518) (lf 647185)) (node (lf 6862972516324592599178) (lf 1117021358502264872) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989323) (lf 1130493676490096662) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 6125039685380314759180) (lf 811059) (lf 811059))) (node (node (lf 84023517546408279781031942) (lf 1035927979182309430) (lf 972885284000301124) (lf 84023517546408279781031942)) (node (lf 1499315) (lf 8043735279319965663286) (lf 1499315) (lf 1499315)) (node (lf 9076770979996205891734) (lf 1130511270018580522) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 25636552798) (lf 7305631310497920057364) (lf 25636552798) (lf 25636552798))) (node (node (lf 15944730714125) (lf 1035953267681312868) (lf 15944730714125) (lf 15944730714125)) (node (lf 1126004372998013082) (lf 8412670166292385923136) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6913024067) (lf 7231790284410349322248) (lf 6913024067) (lf 6913024067)) (node (lf 3227941) (lf 882806692101259286) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074084997) (lf 3424613) (lf 8560199065293870940192) (lf 11074084997)) (node (lf 30239724216359) (lf 11543085096) (lf 30239724216359) (lf 30239724216359)) (node (lf 47834057990211) (lf 16845881461) (lf 47834057990211) (lf 47834057990211)) (node (lf 61030211084363) (lf 1071961174046523400) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 2214731785) (lf 10470121500) (lf 104465954062378) (lf 2214731785)) (node (lf 90673421238057828838834188) (lf 8633913990591875072044) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698602707) (lf 1130496975293464602) (lf 14698602707) (lf 14698602707)) (node (lf 958549) (lf 7453232280287582666764) (lf 958549) (lf 958549))) (node (node (lf 14563942551) (lf 12885426187) (lf 1044957171689521246) (lf 14563942551)) (node (lf 12349374612) (lf 8634103147273783115830) (lf 12349374612) (lf 12349374612)) (node (lf 52233044189259) (lf 138002266783818) (lf 52233044189259) (lf 52233044189259)) (node (lf 3416479) (lf 828759098391920660) (lf 3416479) (lf 3416479))) (node (node (lf 990879889489035404) (lf 1116978477548240924) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 864796144299327646) (lf 8634103152771341254720) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 57731139018789) (lf 8559964864919107715080) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391789) (lf 828750302701420570) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1630343) (lf 3309935) (lf 972881984123240484) (lf 1630343)) (node (lf 26940786663461) (lf 1116994970222805032) (lf 26940786663461) (lf 26940786663461)) (node (lf 40136939708425) (lf 1130522262853320712) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742765) (lf 8781623031379431981064) (lf 7315742765) (lf 7315742765))) (node (node (lf 14161207443) (lf 117657073008680) (lf 8560199070791429079082) (lf 14161207443)) (node (lf 7449468971) (lf 116559775957036) (lf 7449468971) (lf 7449468971)) (node (lf 121510330785941) (lf 1130511269347491872) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781943) (lf 891813890684928012) (lf 16577781943) (lf 16577781943))) (node (node (lf 972878685320429716) (lf 14227767303) (lf 1044953873557291096) (lf 972878685320429716)) (node (lf 100617327796375) (lf 1116994970222919738) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 1130525565549002822) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162383) (lf 7969885233938512265236) (lf 3162383) (lf 3162383))) (node (node (lf 14966579351) (lf 8412535038512355262492) (lf 14966579351) (lf 14966579351)) (node (lf 141300197695649) (lf 15301640264) (lf 141300197695649) (lf 141300197695649)) (node (lf 61029942616135) (lf 8191075019440519381000) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506491) (lf 7453277323980437848090) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3195211) (lf 6494001599448057430048) (lf 1138821)) (node (lf 3422904355) (lf 963856087936204828) (lf 3422904355) (lf 3422904355)) (node (lf 14161633475) (lf 9150621005030519259220) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941383) (lf 8781397851398063046664) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 80999653353768227677749252) (lf 3391869) (lf 882806693175001126) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 1117010363385823272) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053962173196812426) (lf 1130485979774369812) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2105583) (lf 855766401967898636) (lf 2105583) (lf 2105583))) (node (node (lf 1220741) (lf 11543085063) (lf 8560199074089963962416) (lf 1220741)) (node (lf 11215841098488869093392) (lf 8412553067204515938358) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804653084887) (lf 138001058676774) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056379) (lf 828744804740546580) (lf 2056379) (lf 2056379))) (node (node (lf 102815008776339) (lf 15301640199) (lf 8560289168072744091736) (lf 102815008776339)) (node (lf 16711688377) (lf 9150620990736868098106) (lf 16711688377) (lf 16711688377)) (node (lf 6376054815) (lf 7305541231908302716936) (lf 6376054815) (lf 6376054815)) (node (lf 3244315) (lf 7453223278585886048278) (lf 3244315) (lf 3244315)))) (node (node (node (lf 872488965) (lf 3359067) (lf 909828290536620064) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 128653330300956) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15369674949) (lf 8634112174264247173210) (lf 15369674949) (lf 15369674949)) (node (lf 57731273269289) (lf 882806691161735176) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 647199) (lf 85770966990876) (lf 7453376409769309945894) (lf 647199)) (node (lf 8633913991695749628042) (lf 7822239236948668891180) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449862223) (lf 138001058545686) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 7305631306099873546252) (lf 2023651) (lf 2023651))) (node (node (lf 14429708439) (lf 981886979388424203) (lf 909835988728627270) (lf 14429708439)) (node (lf 12550856883) (lf 9150539923744552026166) (lf 12550856883) (lf 12550856883)) (node (lf 48934106603593) (lf 1130531061228175402) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162371) (lf 7453223277486374420500) (lf 3162371) (lf 3162371))) (node (node (lf 88521223397525) (lf 1117019160485757030) (lf 88521223397525) (lf 88521223397525)) (node (lf 4094124077) (lf 8412679173491640680512) (lf 4094124077) (lf 4094124077)) (node (lf 15369789635) (lf 8191020976244990836744) (lf 15369789635) (lf 15369789635)) (node (lf 3260711) (lf 999900282413105174) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221601413) (lf 3359079) (lf 7969741127546529169444) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 1116987273641295912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98530627489893313900199942) (lf 1130488177992351752) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13355938164705535475786) (lf 8560172030501967134728) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1543675923) (lf 1053928084040663068) (lf 972878685991010346) (lf 1543675923)) (node (lf 95119232770189) (lf 7896071249239915102252) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 1130511268944838682) (lf 14698569875) (lf 14698569875)) (node (lf 8121147479) (lf 855777397084340236) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805747849) (lf 117656804573256) (lf 909834889619652676) (lf 10805747849)) (node (lf 1396146124410372118) (lf 7822284280641524072506) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 52232909905947) (lf 138001864179780) (lf 52232909905947) (lf 52232909905947)) (node (lf 3383707) (lf 8560081965106489327636) (lf 3383707) (lf 3383707))) (node (node (lf 6375612447) (lf 774704902646890524) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 1026937269984591944) (lf 1581121) (lf 1581121)) (node (lf 107598678076771388835266596) (lf 855768600722751496) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178801) (lf 7969714100451206758426) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740061023700435124228) (lf 3391859) (lf 8560199067492894195748) (lf 9740061023700435124228)) (node (lf 57727649128487) (lf 12885426216) (lf 57727649128487) (lf 57727649128487)) (node (lf 57730333745221) (lf 1130484879725854732) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449960551) (lf 5682263784414951669772) (lf 7449960551) (lf 7449960551))) (node (node (lf 1220629) (lf 327691) (lf 891813893100847152) (lf 1220629)) (node (lf 12819243183) (lf 117659287601196) (lf 12819243183) (lf 12819243183)) (node (lf 990910679573217476) (lf 1130531060557086752) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 13872496543863466164312) (lf 1071957875780075532) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1269787) (lf 1035944471588290644) (lf 7969885260326791331908) (lf 1269787)) (node (lf 135801968320663) (lf 8634031091878768312378) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956382669815962) (lf 1130531063375659082) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293455) (lf 7969903248337021779988) (lf 3293455) (lf 3293455))) (node (node (lf 35736342749213) (lf 7896044218846057807900) (lf 35736342749213) (lf 35736342749213)) (node (lf 1153027620231119008) (lf 1035953265466703944) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 65427854647335) (lf 6272631650169745866760) (lf 65427854647335) (lf 65427854647335)) (node (lf 3408193) (lf 909828290133966874) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 548869) (lf 3195205) (lf 7453367395972985421850) (lf 548869)) (node (lf 10805829789) (lf 9150422815860589019164) (lf 10805829789) (lf 10805829789)) (node (lf 5570601027) (lf 117661971955796) (lf 5570601027) (lf 5570601027)) (node (lf 128108608643271) (lf 8560027915313891016712) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 9195012228) (lf 3252619) (lf 8191120071929467584550) (lf 9195012228)) (node (lf 57727649128457) (lf 125351037042728) (lf 57727649128457) (lf 57727649128457)) (node (lf 12101532535098123534344) (lf 1130494775330652172) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7449927759) (lf 6493920523659648335884) (lf 7449927759) (lf 7449927759))) (node (node (lf 1243039678052057092) (lf 126453166161960) (lf 909831590145245232) (lf 1243039678052057092)) (node (lf 12819226791) (lf 125355869110316) (lf 12819226791) (lf 12819226791)) (node (lf 1761367) (lf 138001058660388) (lf 1761367) (lf 1761367)) (node (lf 136905775456473) (lf 7453367388276404027404) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 50031738740763) (lf 14362001419) (lf 8560289157077627813956) (lf 50031738740763)) (node (lf 9076653869361651826838) (lf 9150548933142830039098) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853205) (lf 5460866824533992112136) (lf 14832853205) (lf 14832853205)) (node (lf 3277077) (lf 8560289130689348747284) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204359) (lf 3342675) (lf 8560036935707285307424) (lf 1204359)) (node (lf 15235063971) (lf 1116978477548503068) (lf 15235063971) (lf 15235063971)) (node (lf 55530236715075) (lf 126458199326806) (lf 55530236715075) (lf 55530236715075)) (node (lf 9076870068535266394278) (lf 7305676339897124077576) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10537246853) (lf 3539325) (lf 1044936279760633894) (lf 10537246853)) (node (lf 129204361732267) (lf 15301640232) (lf 129204361732267) (lf 129204361732267)) (node (lf 13624713357) (lf 138001461182484) (lf 13624713357) (lf 13624713357)) (node (lf 1908913) (lf 6272586616372495335436) (lf 1908913) (lf 1908913))) (node (node (lf 14295474325) (lf 1053936880133685292) (lf 111063426596938) (lf 14295474325)) (node (lf 105564995961004) (lf 105565330604086) (lf 105564995961004) (lf 105564995961004)) (node (lf 118211661586583) (lf 1130514568285077542) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711431637323710524) (lf 828747003763834900) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 8043618172539944263818) (lf 15435874315) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1414163272302936090) (lf 12885491776) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 14967062686) (lf 8781280757807751200776) (lf 14967062686) (lf 14967062686)) (node (lf 3440925) (lf 8560036930209727168534) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483134469) (lf 3539291) (lf 7305793446681575456800) (lf 2483134469)) (node (lf 15369347237) (lf 819749693805658152) (lf 15369347237) (lf 15369347237)) (node (lf 1630279) (lf 128658296356966) (lf 1630279) (lf 1630279)) (node (lf 13282128667113555558440) (lf 1044936277747367944) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1302663) (lf 864776899690758172) (lf 8560199068592405823526) (lf 1302663)) (node (lf 59926672416811) (lf 9150404810258172526636) (lf 59926672416811) (lf 59926672416811)) (node (lf 5704933395) (lf 1130525562327777302) (lf 5704933395) (lf 5704933395)) (node (lf 2056371) (lf 828752500785184780) (lf 2056371) (lf 2056371))) (node (node (lf 7896026205551422750854) (lf 1035930178205564986) (lf 972888582535184458) (lf 7896026205551422750854)) (node (lf 12416606373) (lf 8412697182392592056374) (lf 12416606373) (lf 12416606373)) (node (lf 1549304248486510664) (lf 1130512369932877872) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3252619) (lf 7453232284685629177876) (lf 3252619) (lf 3252619))) (node (node (lf 88521223348365) (lf 837755296490520604) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691405495) (lf 8486484164185122619456) (lf 106115691405495) (lf 106115691405495)) (node (lf 15772442819) (lf 6124994647185017716744) (lf 15772442819) (lf 15772442819)) (node (lf 3522857) (lf 7969876227838769135638) (lf 3522857) (lf 3522857)))) (node (node (node (lf 73735) (lf 3359083) (lf 828759099465662500) (lf 73735)) (node (lf 127005875298467) (lf 1053942375476805672) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023044291) (lf 1130500272620437512) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407411765419) (lf 8560181037701221892104) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5570256915) (lf 94567328481320) (lf 972881984525893674) (lf 5570256915)) (node (lf 95119165653132) (lf 8633941012189639344172) (lf 95119165653132) (lf 95119165653132)) (node (lf 51133264076869) (lf 1130534358689366042) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986798679) (lf 7305703363693911605260) (lf 7986798679) (lf 7986798679))) (node (node (lf 14564139157) (lf 1138760) (lf 1044943977952641094) (lf 14564139157)) (node (lf 101717107957927) (lf 9150449853951027707962) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765561280206010400794) (lf 138003609010270) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3293449) (lf 909831588266197012) (lf 3293449) (lf 3293449))) (node (node (lf 10805829783) (lf 8412490002516081475612) (lf 10805829783) (lf 10805829783)) (node (lf 106115691389105) (lf 1026938369496236104) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108474179749) (lf 6272613635771236352008) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359031) (lf 7231871359099246788634) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 286731) (lf 3211591) (lf 8560199061995336056858) (lf 286731)) (node (lf 105563922088092) (lf 8043645193033766928412) (lf 105563922088092) (lf 105563922088092)) (node (lf 13356277955) (lf 125358553464916) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777063) (lf 855775197792616456) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 352267) (lf 3449251) (lf 7231916401692590342182) (lf 352267)) (node (lf 58827026571307) (lf 981901273039798312) (lf 58827026571307) (lf 58827026571307)) (node (lf 12175328513094792527882) (lf 138001461116940) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943791) (lf 7305577262904345001996) (lf 16040943791) (lf 16040943791))) (node (node (lf 14295408787) (lf 837764092583575563) (lf 7969876242132420296752) (lf 14295408787)) (node (lf 1450033) (lf 9150611975841031946284) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 1130514568150859812) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153058410315186392) (lf 8560181039900245147660) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 85232590957989897410068490) (lf 14630469643) (lf 8781560015069509140550) (lf 85232590957989897410068490)) (node (lf 16711622839) (lf 8634058113476532584506) (lf 16711622839) (lf 16711622839)) (node (lf 14832803997) (lf 6051162634893771505672) (lf 14832803997) (lf 14832803997)) (node (lf 3211543) (lf 7305604289999667413014) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335435) (lf 3490133) (lf 7231916398394055458848) (lf 1335435)) (node (lf 12013887651) (lf 119857237147676) (lf 12013887651) (lf 12013887651)) (node (lf 55531042021381) (lf 8634112172065223917654) (lf 55531042021381) (lf 55531042021381)) (node (lf 9076870067985174806694) (lf 855780695350837256) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 139275) (lf 3441023) (lf 972881984257458214) (lf 139275)) (node (lf 102816082649251) (lf 1035953265466703912) (lf 102816082649251) (lf 102816082649251)) (node (lf 14832672909) (lf 1130534358286712852) (lf 14832672909) (lf 14832672909)) (node (lf 974931) (lf 7453178237092054122508) (lf 974931) (lf 974931))) (node (node (lf 10256777031044682629126) (lf 12214951990) (lf 130854635896942) (lf 10256777031044682629126)) (node (lf 3691405331) (lf 954863182198407222) (lf 3691405331) (lf 3691405331)) (node (lf 9076798002144061571270) (lf 1130500274902138922) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17181917404) (lf 7969687075554907602964) (lf 17181917404) (lf 17181917404))) (node (node (lf 18143888236565) (lf 16644104312) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911211163) (lf 1116998268757803072) (lf 105015911211163) (lf 105015911211163)) (node (lf 6913040483) (lf 6124985639985762959368) (lf 6913040483) (lf 6913040483)) (node (lf 3244321) (lf 7305703369191469744150) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 7969885240535582031904) (lf 4630814725)) (node (lf 1368103) (lf 954857684640038952) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 9150621013826612281444) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712016101) (lf 972881982244192264) (lf 16712016101) (lf 16712016101))) (node (node (lf 1140957193) (lf 981870490002604060) (lf 855780697632538666) (lf 1140957193)) (node (lf 59926672416781) (lf 8043618180232095678508) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698586323) (lf 1130493676758532122) (lf 14698586323) (lf 14698586323)) (node (lf 1126035161941164210) (lf 828753600296828940) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14563860629) (lf 954868683447631936) (lf 999917876880851032) (lf 14563860629)) (node (lf 12349489300) (lf 126456051843126) (lf 12349489300) (lf 12349489300)) (node (lf 16711885013) (lf 1130534360165761072) (lf 16711885013) (lf 16711885013)) (node (lf 3318163) (lf 7231889370199221420052) (lf 3318163) (lf 3318163))) (node (node (lf 990879889489084564) (lf 981870486713860124) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 105015911309471) (lf 126456722931776) (lf 105015911309471) (lf 105015911309471)) (node (lf 57731139264581) (lf 7305586267904576503816) (lf 57731139264581) (lf 57731139264581)) (node (lf 3260715) (lf 8560262110191096102934) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1122439) (lf 3195245) (lf 909828290805055524) (lf 1122439)) (node (lf 1035927981061849222) (lf 12482723880) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035945575395639430) (lf 1130512367248523272) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1126030764498567338) (lf 8560199052099731406856) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 14161191059) (lf 9328721960) (lf 8560181056392919564330) (lf 14161191059)) (node (lf 3288719399) (lf 11543314476) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726246480931749908) (lf 1130500274231050272) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16712130775) (lf 8560081960708442816524) (lf 16712130775) (lf 16712130775))) (node (node (lf 14564139145) (lf 128652189450312) (lf 1044946176975896650) (lf 14564139145)) (node (lf 101717107859607) (lf 12482838586) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066907) (lf 1130525565414785092) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 8560172037099036901396) (lf 3244301) (lf 3244301))) (node (node (lf 12819095707) (lf 7084369465202851627036) (lf 12819095707) (lf 12819095707)) (node (lf 141300197744817) (lf 14630469704) (lf 141300197744817) (lf 141300197744817)) (node (lf 125909249589412) (lf 7231844327605877866504) (lf 125909249589412) (lf 125909249589412)) (node (lf 3359035) (lf 828755800259641370) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548899) (lf 3342663) (lf 6493992592248802672672) (lf 548899)) (node (lf 2886000675) (lf 8633941003393546321948) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 8634103163766457532500) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526599) (lf 7969741112153366380552) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1400971) (lf 3187075) (lf 8560081975002093977638) (lf 1400971)) (node (lf 58827831894059) (lf 1117009263874179112) (lf 58827831894059) (lf 58827831894059)) (node (lf 15772246211) (lf 1130525561656688652) (lf 15772246211) (lf 15772246211)) (node (lf 17248936169) (lf 8559955859918876213260) (lf 17248936169) (lf 17248936169))) (node (node (lf 10537312389) (lf 954857684640038923) (lf 8560181059691454447664) (lf 10537312389)) (node (lf 35737416605713) (lf 7822257256844736544822) (lf 35737416605713) (lf 35737416605713)) (node (lf 103367511405016791359471638) (lf 1130496976098770982) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1153058409375531192) (lf 8560199054298754662412) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 102814874558611) (lf 1035947770391609434) (lf 8781695123058330501190) (lf 102814874558611)) (node (lf 1581241) (lf 128655343566906) (lf 1581241) (lf 1581241)) (node (lf 6376087639) (lf 828739306377019400) (lf 6376087639) (lf 6376087639)) (node (lf 3326231) (lf 7453205264187376533526) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597603) (lf 3490135) (lf 104465953980448) (lf 1597603)) (node (lf 55528088969251) (lf 9150566931048665137180) (lf 55528088969251) (lf 55528088969251)) (node (lf 14295802051) (lf 136354072559706) (lf 14295802051) (lf 14295802051)) (node (lf 57731273498665) (lf 7969786148149640167432) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 385035) (lf 85770966892555) (lf 7969876236634862157862) (lf 385035)) (node (lf 8633859947400709554314) (lf 6863008545114027376684) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731147) (lf 1130494776001740822) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 6493974566855176880140) (lf 679987) (lf 679987))) (node (node (lf 12282159251) (lf 1053942375476805643) (lf 999906881764573252) (lf 12282159251)) (node (lf 1532083) (lf 116560447045686) (lf 1532083) (lf 1532083)) (node (lf 9076798002144061472918) (lf 1130512369530224682) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105593) (lf 7453205263087864905748) (lf 2105593) (lf 2105593))) (node (node (lf 18143888187405) (lf 1035953267949748324) (lf 18143888187405) (lf 18143888187405)) (node (lf 1126002723126591642) (lf 8486457142587358347328) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6913024035) (lf 7305577260705321746440) (lf 6913024035) (lf 6913024035)) (node (lf 3162407) (lf 891813891356016662) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3457381) (lf 6494001601647080685604) (lf 13221568645)) (node (lf 56628540153895) (lf 1026915279751708712) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630151012419) (lf 1130480481410842632) (lf 56630151012419) (lf 56630151012419)) (node (lf 61030211084331) (lf 7305793433487435923464) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 3288473609) (lf 1026906486007955484) (lf 882806693443436586) (lf 3288473609)) (node (lf 90673421238059478307602444) (lf 9150422824656682041388) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14430134467) (lf 1130500273828397082) (lf 14430134467) (lf 14430134467)) (node (lf 2023543) (lf 8191102043237306908684) (lf 2023543) (lf 2023543))) (node (node (lf 12416376969) (lf 1035933476740448320) (lf 1071978769453793374) (lf 12416376969)) (node (lf 1499191) (lf 9150620988537844842550) (lf 1499191) (lf 1499191)) (node (lf 51133398278171) (lf 138003608961118) (lf 51133398278171) (lf 51133398278171)) (node (lf 3449251) (lf 7231916391796985692180) (lf 3449251) (lf 3449251))) (node (node (lf 1302559) (lf 6715389547731715719196) (lf 1302559) (lf 1302559)) (node (lf 864796144299262110) (lf 8634112159970596012096) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 107598678076773038304280644) (lf 5903651732698609958920) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440941) (lf 855771900465643546) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1122313) (lf 3342703) (lf 7453367401470543560740) (lf 1122313)) (node (lf 22542605918217) (lf 954868679756480552) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745223) (lf 1130525561388253192) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693613) (lf 8560289124092278980616) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013756563) (lf 119852807553035) (lf 8781559999676346351658) (lf 12013756563)) (node (lf 7449468967) (lf 8412670155297269645356) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237781) (lf 1130512368859136032) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577650871) (lf 909828289194442764) (lf 16577650871) (lf 16577650871))) (node (node (lf 972878684649324680) (lf 14228185172) (lf 1071975471321563224) (lf 972878684649324680)) (node (lf 105015642742935) (lf 7896161328929044070458) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029675162) (lf 1130531063107223622) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211535) (lf 8191246162823429537812) (lf 3211535) (lf 3211535))) (node (node (lf 14966841503) (lf 7084387479601361141788) (lf 14966841503) (lf 14966841503)) (node (lf 141300197630113) (lf 15435874376) (lf 141300197630113) (lf 141300197630113)) (node (lf 61029942616103) (lf 8560009900915381501960) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522875) (lf 104465953931290) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 828753601639006240) (lf 1204357)) (node (lf 6644129827) (lf 981870486714122268) (lf 6644129827) (lf 6644129827)) (node (lf 15235375299) (lf 9150639019429028773972) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941351) (lf 6494019600652427411464) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9887580933094851559428) (lf 3416479) (lf 891813892429758502) (lf 9887580933094851559428)) (node (lf 90068884532267570048622602) (lf 14630469672) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1663173) (lf 1130488178797658132) (lf 1663173) (lf 1663173)) (node (lf 17248936113) (lf 7231799293808627335180) (lf 17248936113) (lf 17248936113))) (node (node (lf 14295408773) (lf 11543830572) (lf 8781560002974881234992) (lf 14295408773)) (node (lf 11215908654132681310224) (lf 864791188845625398) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 122610110881943) (lf 138001461329958) (lf 122610110881943) (lf 122610110881943)) (node (lf 958573) (lf 7231799298206673846292) (lf 958573) (lf 958573))) (node (node (lf 120409073901723) (lf 15301927012) (lf 8781695132953935151192) (lf 120409073901723)) (node (lf 1531963) (lf 9150639005135377612858) (lf 1531963) (lf 1531963)) (node (lf 12913148743045081579550) (lf 7453115184498247565320) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3277083) (lf 828753600967917590) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1044936279357980704) (lf 1409359877)) (node (lf 11611185315) (lf 136349911810076) (lf 11611185315) (lf 11611185315)) (node (lf 14295801989) (lf 9150639022727563657306) (lf 14295801989) (lf 14295801989)) (node (lf 66527500738633) (lf 891813890416492552) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 647215) (lf 85771235426332) (lf 7969885243834116915238) (lf 647215)) (node (lf 1417261) (lf 8043600165833586163756) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 138001461198870) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 7453205258689818394636) (lf 2023635) (lf 2023635))) (node (node (lf 14429905047) (lf 12482723847) (lf 972886383511928902) (lf 14429905047)) (node (lf 12282388643) (lf 117659958689846) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882133) (lf 1130534359763107882) (lf 66526426882133) (lf 66526426882133)) (node (lf 3187075) (lf 6494001592850987663380) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397517) (lf 1117019160754192486) (lf 88521223397517) (lf 88521223397517)) (node (lf 4094124061) (lf 8486466149786613104704) (lf 4094124061) (lf 4094124061)) (node (lf 15369789603) (lf 8559955857719852957704) (lf 15369789603) (lf 15369789603)) (node (lf 3309863) (lf 1044936278686892054) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074183301) (lf 3408231) (lf 8560036937906308562980) (lf 11074183301)) (node (lf 88859811120682653817520134) (lf 837769590141796392) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217785703672605851654) (lf 1130491476527284232) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13355938164705535475754) (lf 8781532959386884407304) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1812111379) (lf 1116978478555529244) (lf 999900283755282474) (lf 1812111379)) (node (lf 97318390243469) (lf 8043645201829859950636) (lf 97318390243469) (lf 97318390243469)) (node (lf 8043744303020015894674) (lf 1130512368456482842) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147447) (lf 7453250294686092181516) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416458901) (lf 117657073008712) (lf 972885284402954308) (lf 12416458901)) (node (lf 1396180759362289702) (lf 7896071256936496496698) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 52232909840411) (lf 138001998397510) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 104465953882132) (lf 3178761) (lf 3178761))) (node (node (lf 2080595991) (lf 7822194192156302082076) (lf 2080595991) (lf 2080595991)) (node (lf 1441187618913386528) (lf 1035944469373550664) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 107598678076773038304034852) (lf 7305604282303086018568) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3211569) (lf 8560009910810986151962) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740205138888510980100) (lf 3424627) (lf 6494019617145101828134) (lf 9740205138888510980100)) (node (lf 57727112241161) (lf 1116998268757737512) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166948361) (lf 1130485979237498892) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076833871) (lf 5903624713299868942348) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 46731190509587) (lf 125353386082344) (lf 909828291610361904) (lf 46731190509587)) (node (lf 16040468655) (lf 119858310889516) (lf 16040468655) (lf 16040468655)) (node (lf 990910679573217428) (lf 1130534359092019232) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1693419988264583272) (lf 891817189219811340) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 32437673631771) (lf 1117009264881107028) (lf 8560181070686570725444) (lf 32437673631771)) (node (lf 7010591510958326464662) (lf 9150539925943575281722) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 1130534361910591562) (lf 1810525) (lf 1810525)) (node (lf 3326223) (lf 8191264177221939052564) (lf 3326223) (lf 3326223))) (node (node (lf 35736342732817) (lf 8043618171436002656284) (lf 35736342732817) (lf 35736342732817)) (node (lf 1153027619828400288) (lf 1117018059967332424) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 108203214782563847118798886) (lf 6493992579054663139336) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440961) (lf 999900282681540634) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p42108 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b8c6a092d385e232f46788cd900d2038406c812d25a64bd63c892f3910e1de23a5c74b0ef54bbe9778c68a5e30c1c049807301994bbe1438d58a5db1d3c3f252eba5d2338c0f18cb0a5d3077c0f08cc6a5cf001c22f400985e21c6c38c831b24f61f74004806900da1cfc65c8cc30f92482414e92e58cb63312971c08d011e3352970ccd503be32e296ec093038e49d296ac8970f19002e005830700e61b1c96a826aa5b701a4950527780fa030493b875ea5b3144c09a52d3997a355c03484bd01814aae18380730eab0da4135400b860e024c96882e31ab61cac38d8719004200cc01b929d0eaa4b6c0eb81f703d202b424e81cf035a002c0f992d2801700cc94e8211060e4b44171808f05ea4b64034800b25ba335c6a58d4901c212f42af865b09224aac0c652df90e61e7a96ec28105822c0c6aa816318e52c0e17a808f0e361c6425b865b16060a743e587430eee030406c8ccd0abe33ea005cd05199e33a46888d0f01c2036400552db860e024c96882e30e521c741eb83db06d20ffc10680aca5b30c1c96882e30e3a4b5c1ed836906ee32f296bc033253a00dc38d871903ee07cc24e8cbb196a32c46628cc70582196c2af8b02a5a74b4c65c47559ab61b1c3aa92d586d20d32685cd0b18c211d46864a718e3a0a4c33e8a7092331c6452d867d14b11d56019929d006e0084183809325a20b8c127871d0e361c641e983db07ba02b40eb81f703e607a40d6849d0eaa32ec65c8cb3198e32d46588cc505e2023c06c84bd0abe0b0448c927a8eab0b8c38c806925a64b5432d875514cd4b5617a808f1a92343c67c8d7b0582036425e927a8eab1c7438d87190cb6296c5398aa3077a0cac372835f0fd21d543f883a50abe34441608d4aa5a733b46978cd51a7634e406c82f1011a0384005c4bd0abe002a968c71d0e3208a415e4d71842a023c25584a31ae235fc027840500314b3e2f98464a59b0f7410052cb8e3a0f9c964c36907a54af61ab83dd25791d2e3a5879302594b1e177806b0e3a030493d877907ba1d1c1e987bb06ae096a962c3dd25870d5c1e95297a52e1eda960c1df02594afe0df92a6a57b0c6c902825aa577225c3db52b991321e6a95bc71d0e320b94174809706064aca95ac2e92567088c15e52b1912e2032410c8990eed002e0c6879b0f3e1d0c3a5877710420304005848ca55f07a438e82fd255b0fb41eb52ab8f3e21cc41052a98402030493b87aaa54f1c7438d92a5812a069a657ccaf0362024c64d526f8d8e1aec0388073070a49ba951c71d03d20fa41eb52a181824a7e3ba873f0f56080a94ec1ef24c14a6e096807d25331e3494bc8970ebd4a561cb83d2a52722643c14d5ba5260e5c6ad52938e3a0f4c1c68d5aa5231c7438c9287812e4a1a947c09909394a363a787bea51722b4434c89f10d14a263df80c10e9e1df293ec71d0e3649f2943c30305714a1638e836b07d20f4a941c76f0e8e1e140815281812a49f293fc21704b549f607881aaa4f70c6c93cc0c10fba49de44b8774995f06b40d781b1195e326c93ac059015949ce38d8719097212d4938cd79241235fa937c71d018e03241ed526d80e60c1c935c22104d549a61c78710a4cf01cc183822104d9499636c8733236a1bf2931c05723a9498638e871b237302540d543d58db246e21e9c3d501960f4a92fc7190fdb0c2c34a475b8eb61fb292ec22b045a1b3a3acc7591125496e3fd83e2a4b304fc1c252578db21cd290fd21f0fdd1d5e446875724ab1ffc1f05253861e0f82373c6e708a61452928c335069d493e0fb85a8a49b1bc41c78712a43b1cdc90e524ba3e200e2924c75d0ff5491e111805b049949163728734a487046491d524187c60d8491fc7fb0fcf22ac3f3523d81fa48ee19b923987360d3a91bc11b039d48d6266854b2467163c08d84fea4631d5c3ff522d872e48b2917c337245b04841a7522b8da21c02914c5890e5d489e377854d244b1ce41cc871290ff21fc35c482d911e20b2911c34f2443017c12647f5908a213c3fa483d915620f290fc8ab11114876326870ea4371d5c3f58360906722ac41952198e3a0ecc1da8343056d485e19180cca42b0c0c15a521386020ada908c6e506bd483e36a853d098213aa112c22504460eda906c3b3076e482e04b822306060ada904c099082e1272903c31d240b1edc901c8970fb90ede38e83b6a40307d48ffc52b0b4947f603a846b0de611a28fdc81323f321cc3c951f788d6181e30386110d9d47d619b834ca3e71c9c42a888f114147c611282270d9d14c6379853123df01d423551ed80ea11a28f5c6ef0b4547a635e86c90a65479e0f585a4a3cb1ce438b51e38dda1c528f0c55323a647628efc0c7041d4776065820ea3b7043411f80388a6f14dc35f8530a3b331cc2af8c76a3af01d4207846aa3ab01bc04351d383d6169a8e8c06f08d5473e26b84d90d9a472c1a651cd8e4e0f8444e889f0ff9472e1258243007147262c8872ea38f15848e2c727107a470e455889aa38308a415a51bf8da21bfc2ec91bd9116214e44f8852a3771b4436c862b0c5e18c433d91b98dfe46de39991b5911246ce45588a8a36303e40d251af8d921afc3158625061209aa8d6c6d10dbe1c028d5c4d109a600e28d4c32b234f0eec1d151a5977615045d351a3967e150459951a184ae0a2237ec6d10df9) (q (ReplayFast.packedGroup 6 0xe6c6a8525b91ca1fbc455925aa743223c446539f8efa03029ceccdb2737249c65f5399a55e4ada9cbc92719b120ae44f882aa72b04641a75393869e4ddc66c53918e322aaa9c7c49d1ac5480e15e8d328f931f24901831aa71b0f9c66c538b87c2492692487eea70b358c25b8d6aa3c3025438c871d23c14df60f783daa3c30aec15c80330196498256ec4810086020252dc633237d249e0f689269233025438d871d1231294e04a871b0e3a00f401f8c8f194e246607581c10351239619583a48f071e0c44c876091c74a44187871b0d8e1b0c35d87190e3a4da456e8d5b00160bc49be8a4914a6296c47288e312321a0c3179209270a47849c39389a6ee0d3a8f0c18724f2035c06c91e0a70f335432d8ce0a70b1b1c968834ca6fb0c3c56e800b26d2347413a827b1a0e4b446344adda6d20c3c36386bb0e521c741858add07b60f5c1ff937d070a4e1468e827b02a231a28ecd1d918b94e1656e830b26d249bc47380cca707061c2cd8ce2a6fb1c741858add07ae0f6c9b4926f0e320ddc34a8729061e0ffc310860f26fe4df497780cd270300748ea537f8e36474a9bec71b14a61aec362853926fa294256ec30b26d24a44187871b0d761ca438c871d0d8a075c0f781f303ee07a434a92e307fe4c1c31083d30a720d5c56e8d531aae4dfc529859714a14dfe25c8313063232f466c851301c24d5a56ec71b15be2b749bec5971aad4b6617682ef1a2d32160348d3b1a6e32140f192d8a6f701a46328d3d1a6e11ec0425359897212d49ac53798e3a07cc1b583daa6ef03ac94e5275818649d264fd377193e31f40d78c80993f06dc0d88c9ea6ef328466681b519054d9e38e9366a6eb0d2c0e7537399f2076c6625367a6ce0f6a9a5d34b19620764659537183ae33b40ec81db19aa249c65c536f80d61dec3de80c10d0e098a9b6c29d018220843e5536b912e1f229b4c71d252b0e3494a536787160f5a9b2c3dd07a51d1e38d87191a72482469b473f80d60bc406087790e8e1eec3ba873f0fba1c7493f835726ca0f4a963c09706061c7438c82b9057a0afc10892c6a6cb0f7418f5363a69e4d8601e809ea6bf221c3dd53558f5e4d264438762a5531c6c38c8c73241231ba942c06b04f64d22651cd5b05e2002c38e935b26aa4c0c9af81f3124e0dac9428cd107a633ac1ee81d902ae05346318ca300ce06bc954535f80164c0c9aa871b196e4d7c0ed81e319d6474c69453038e3a1c64044808d011e334468b81ef26054d5606c935519d54d7e0058cb726a201a46ad935b05e21c7406087750ef21cfc3a387ab0f224d7c67583e907a60d5c096535fa6a201a438e812d06ae0f4c1ee8204a6bb06b4100535b8e361c6425b84bb26b3349c9048d22a6af01a406092f502694d5606b816918c54d4606d80e126a14d4e45587eea6a34a74668534f8e361c6490484a319254d3606c80d718bd4d2e0ed81df19991f7e3e587df06394d2601f807ca68f1c7436386bb03d24a8c1c283daa68b349c2fd8d72a68722643b65279a4f20c729a0c35724fd4cfe38d871919a233842fd920919bd470e35c8727238621ea99ec7750f9203040c382a2a67722a439a53398da2495c454c727238622a299bc8510ebb1d744548734a3c3478462f533580b602b2990c091266a01ac0f991ff1a761c740f09321018249ec3bc83dd0e8e0f4c3dd835704c14cd606c80d719da0544632532183e647fc69d855f03c202440358927057e1d0c06080d701a63194644932126451d0e048806b0eee1de43a18747103a1eec12e9333802e1232998c08f00d6085c984829d0f724cbe44c87caa5e74bcc3dd532d80d64c22995cd2718e64c2406b9206a65307640d880c1013e4c9e3ba88970ed54c9606982cd06394c8e049805101594c8639581510296073a98fc72b00a2014c0e9531d896e12ec6b94753902e03043a9877e8e9f1edc3df873f0e9e1d7c40a92e6a6371d1c98cc77901814c5e06087750ef21cfc3a3875f10224b9e9738080a62b030422f87792627221c40853118f6e4c22987c06b00da348a986c21105794c2e67d92851aad4c2610b825ca60f1ca438e86c70d760e141ff83d2a60b10242898464a3ff1c6c8ff5303a4c20c0c980c03305794bfe18182bca5fb4afc67752d38e361c6425b84bb1a9248246a3527d8cb610242af8492924f025493e4009811e0b1406980088eab48246ba400b80164adc9488d5b0eaa249c6984c8581b6038494e8cd4924f356c0058755060e1ca438e808f190a249c1ff83d307ae0d5c1bb81d703ee07bc96952fb99be482467052f181c21d2a493cc851ab6002c3aa92b7060e07a44938c8ca5af01f4001812ca5a301548ea492780e60b1406687190132249c32d8d548fbf22643ef4c859ab6002c3aa8d40960702640664755a56e4a4418380730e561c7438d871906d24a8c1ed826b0186075c0fb81ef006e084411081d1093a1d545818cef19ae322c6828d2f1a9635240d8855f0592278a581c06925c64b4496b8b0305820b1464252d785e233e464a8ce11af603640d884bd25b54b4639581d10e3632246818cd519da34e469d82cd0362157c4f1475583e6030c94892d71971002e1838073001608843aa83071ab61ca438e92f103ae07dc0f981ef03d20ffc1e9835725a14be697a80c08e971d2c06052f7910e1e42968c09325a2) (ReplayFast.packedGroup 6 0x358c34a8d5a92331cac05b81d1039e032c033807700fa01fc13d82771232343c685d3b91a912466065871b0e3248242538d0b27720d2c9838d4287cb1cac0fd80b703a206b40eb806719a2023407093d70f22221c3ce818d07ca128c69343e58abe02e669481f71a3d02de0f780b71a3e07bc065871927c650941f280b9097a12e493994190d290f96047808b01223224147c4a31a7102e69f181ef1a6607bc52983e5284a02e49cd81ef03ae032c06380c300ce1c6c38c871d051e06a4019803501b61274096879310e61dec40980c105ea09b46b1941b1ad50f960f2807701aa4d3406783e519dd0a3e0f28077051e503c0f7828f259a06b40f281d700ce03043ba8919112e50ac3d582c5040633ba966c2ed1a850a3e0d681ef03ae019c14783e51232030417a8ca18d4235aa48cc0b9273607940eb80670eea1de444b88870f561e4409680dd04062462641c38d07052466641891919410f960be81a703ca035464184a3285233e2147c1ad27c605f40d381e503de075c033872b0e52026c06781d528560afc14782c901821dd444b87ab07ca4b34a16c34b07f950ae067942501724e6c0f781d7018e019c04e876f0eda221c44c87910eee04cc06085070a260bd46af8d6b0c4211b2a12c1f103de359a05cc1f103de02e46b3541d81961c6425984b71aea36149fcc6210d2902e605b81ef0172347a9acc0670086120403f480d8e361c649ac40b98196030c38d87190e3a4f8c40680b9096a12f425c92730e8e1a5431094111ae635dc24e934f093e1a8401a803d1ada351c0d48481058a06b49ed480da7c64e6c0f281ef00ce507440688111026225c44388730ed61d7c3bc8793284a01046798d3327f2035417a807d1ad60a14a088d68a853196ca13c6a119fd50961ab81ef24d63422a11c72928321aaaa10c0c300ce01dc38d87191a1e482424e8d0d080210442898d0b08b95076a0e9420a59f032c06380c30e361c646b19209093a357c01b84010a264b3c139542186ae07bc06580c701861c6c38c826b006e4e3aa0ed3e302fa069c0f7941d283f196c699526b8196031c935541da73607bc06587191ad61a54033941b8be64c14a0cc6211abd505e14082871a25505623a845ea82717cc13652e78196019c38c86950c4250442f98cc3199211ec973541181961c643078694a81f03549a68ceea81b032c06187190e3a49fc12d930da61a33b294dc06725ae21343df825b0026001494d52d780ce1d9c3ca92d6a81712f493952f3a5e60982a04ccfd0d3633faa03ccf9241233da674cced27be33a2a02c0d50d4e33f205bc1ef273602dca01c27b04fe50066a186a71ad14e6e0f7939aa7ff0afc19353fda7d231fa9fdc71b0e3212d425c8cc52412330a05bc1e503de032c06180670e361c6438e8a5319e6035403e875f0ec2225c44c87750f1a1db49fc80b705de0bcc6a18d3323c24fa415e82bf191e00cc04e81ad03514fe60f781e519e603540f88d6703ae019c38d871927f2329c06e812f0a26357c9048d63012212d406053f983de079467980d503e2359c0eb80c300ce1c6c38e891901d6323c0d4808b035a030425a84b926c6358a966c1d701960b9c67492cd064d4fde1798217011e1c643bd87bd0182098c2f9867f0d2a49cc6c253f58e3a0bf49be53f3a5ee1e72410c019018220843a052b3909a1f42682c7190e3a3414697809725654fc61b58b48a7bf088c9ef53ef893a35229f6c77f08c6205e3fc8816a7d70bac9f48d1705ea1a6c69653e981261c6438e82db05714c9e99380c0a7cf1ddc06053e5807e019c06a81af00fe1e0e3c18102a5931c7496453e3812e4eb29f0c1ad03624ed464653df8e321c7404b82d905754d569aa8200a7bb088495553db80ce033c04e807f27b34d243b753d781c204b29eac71d27a52d660398b58a7a707bc9e8c2fd07ad4f3e047829aa78f1c0414487c511211c06368870087cb0bec193421d87820c541f241a7a76e025410e871b0d8e1c749e381e5034e06f4918c38d069d1f0e91887c2a79b0eec1f053cb85f20af29d6c7190e3a4eb29e3c21d276e01dc1c693c6a79314ec0b953c7924e1b1c35d817126ee0e0a9e2c8ad0fe3227c3f853c380ce03540ed8201025a4f0697b87aea77f21cc3e753bd8fa221343b953bb999e4ee616f8326a76f08741c68cd8a76b024c16f9334a7674abc66b53b1a7421ffa9d7c23506a54eb6114830105794eae17d826aa7531bfc9d2c7271116227c44e47c590f21f129d1c6bb0d8a054c0b68532a72714e40aa852ea723007c02881d503514e260a6814907f91d663ac882e96b30bec9354b498e3a0f9c1e9421d8e321c7410e8b968e031b6437f421d843a1c0438c8bd096831b1c9c4493799463462446c397069920fe45687ef913e20fa380c3970d8e4e4c6a8421da7221c741ee83bb07a631546a8821d06560e943f787f31156223c3fd88890fd61c041cd871918951c0636f86ff06be09f41f0421d8e321c6c5a4893727221c741ee83d3273a04ac62a83bb0d761b149d18b590db24e941d283a7043a0ccc9d487ff1002223c401888d11661c0492b853b0b26165c2998b40a75301a41f083e3062a0c4c0ed829d025a4e9e97b87cca74b1b6438e83dd07a6315439487ef0fee22ac40187fb111222cc1f086ff0e660c3c318867b0d554e8e38e83dd07a6))) (q (ReplayFast.packedGroup 6 0x157c53d527b85ee019c06b920581821dd444b87dd063d002605b8cdb011a480c0eb80cb0186019c38c871d04120fcc6a180d705de34046b584bd24f60afc15c8d3300120b0464793351a11340617780cb0e321a542f9825d1947481418f4c55819604ac05c8ca112320f7c10280b7268e333462a8d0119460bbc1798cef19da34b61929290994702dc666808d03ae032c06180670e321c7467883e719de035c6518cff0d2a17cc18f87e1110e1eec12e93092619328e67784bd258e1cfc6764c55816e333404681d700ce09ec13b827f19e233bc6748c5516910f7e05c812b016e032c65083df19b64d1c6664ca183d607dc67943df811a0f7410280b90256075c06580670e3a24641ef827b04ee09fca00934707a633bc6748c5586ae50141799409097a4bc21efc0cb025602e448c83dd040a34046508cf3194635441ad8359240603840338c5504ba1efc42688151a26358c25a855f07bd344e061871b0e32482424e8d5f0802144c25c846498ab032c06387190be61a546b585fb1abe4e8c23647a1824e140a1efcc55011a075c033877d0e9a1e84060818d01ae0f0c68983df00321ff4205840d1a0f227c43e86b89947480c0eb80671942328c12d4ca185de0bdc6508d429a03081405c812b01961c749a383d306ae340417782f7284e33ba680c06703ae5034651c7bf109a1e549eb49199ace4d1c67d47e3857e0a6a12fc79127ad081605c812b019633ac9a38d1e817302e4680820504be1f8c1ab8b491a391f8e12f80b91a0208140fb8d29101a4d4498180b719a203540eb80cb00ce4f5c9e18793036221cc643877b27d2030468b82f50d4234b212fcd010172081406a81fb0256075c0338d19260e328c34c8d2b050e323403e9359007a34842558c86840b07dc06a80b703ae030c033871b0e32097c48c8d07040a1ebc3d8888710e61d143b187910f761dec3f1929f00fa09ec12a825319ae352c04680e10182006425a840127dd4a7e06a81d700ce0004001803d025e4a7c13d82551a96030428984b5269e352294fc5070196031c033929f1a0a352c17993090a2617cc2368d46a53f0354177831e840b075c06a82049a0f03540eb936f191b1d8c44387af0409246612f835703ee035405b81d7018e019c5a48cd91aae023407089191a0e0104109936f0ebe225c39e878d003204bc20085070a2611a46a94919816e336404680d503ae019c9ef93e11a62080494f82f30f62030443984b509721dc49b18d5484bf02dc0eb8d0b1232335c66c83e704bd24660eb8d0b01aa019c04680e127ae4f0c3c68793035a06c444b887304be1d7c3bd87bd26de24641f38c8ca6df019c13b804100f9323664693b51a0d4d869a487e09a0703840468d03031502e638e83dd01720d5c1e98d019aca02dc66d80e103f604ac0fc80d503ae019c38d8d1300fe1d7c44b878d1a01344e01e80431a26323a901c0cb01861c6438e8211042e480a6b2c1fb025602dc0fc871b26c2357423a847f1abe359428d85a2a6c302dc66d80e1011a07ec09581f901aa075c033936f025e1e3444b876b273612ac9b08c8ea73706c42558c8ea6df1c6c1f252d7881e11a2689c4ab1ab9340e38d879d110e1e44680c12f07cb141c2d140b987ba035405b81d70196019c1f2825f19a202349eb878d0f26225c439876b0ebe1dec05c80c11a063404020807d050a0a046958d19064e4fac15f939b190d340e06a80c300ce340c03e803b007a321c9da80ad1a320b7496c4d03816e334404683dd01aa032c1898d19276a0c9c64382bf0cff00f49cd40b9901a02e212fc0d5016e075c685867f19ae097c66793df19aa0bcc94d827f0d4e339212fc0d5016e075c06580670e3209dc109929b25ae0bdc4268ce70f7e097a33fc1d71a16340c06a8067011a4f5c3c68793112e21cc3af877b0f7a19fc6458919007a09dc03e4d0b81aa09ec177929a8cff019c0eb93d70f2621cc3de878d112e1d7c3b58d0301aa032c38c867f1a264a6c03e82f7000a0104685825f84be17cc34a4d1381aa032c033827704fe0c9c15f93bb26de0bdc685869b1a7a4f7c68953bb811a032c06187190e3a084400282bd19124e6e0d8809ca6df02340eb87bd01961c6413185f30d2a4dbc685cd3f27be345233fc06703ae4f5c3c988730f9e1ef43bd808d01aa032c38c821705e6030413185f3064e1a5415f829d27ee19fc0fb8d6a9a0703540eb80cb00ce342c04693d70f1a1e4c44b88730ebe1dec3de87cf273609ec13b827f12324fa419393b9057e340c689821705e61a6c14e80c104c619fc68a491983ae032c38c8d05042e0bcc060826325a617cc34a8d4e87cb0f740fd80b70e5607441f28d0b011a1cac0fd80b703a2019c0eb8d0b27ae1e3444b875f0f2621cc3de939b04ee09ec3c888870f3a03840d68919031a157c9dd8d4b03ee350a9ddc0cb277234440fb8d08a73703540eb80cb00ce1c6494d807d05de0bcc17b80050082341412f93e90be61a5469f4d0b81aa02dc0eb80cb1a164a6c17782f319ae4fa466a4d0b816e032c13d82772735246605b81d700ce1c6c38c891910e61e4c9eb813319c2141c90485a319be144c671491983f6035409587651a1624629cdd3bb19ad342e3de872b03f602dc0e884a3008200140658d0f273609ec685539b81aa075c06580670e324a6c12f82f70be6) (q (ReplayFast.packedGroup 6 0x249f18d33016e4b8c06180670e361c64020821500320a742008c558cb64e3a12fc0b700124f8c97181d70196031c033872918aa323400586ab2592326417182e50442128c136826b0c2a0d5c66480c10ef2221c66d825f1231332698e8d79096635fa48cc9191acd326600493e3199232626bbc0091adb4f8c6994cc980ce0104140807d0ec6221c3f0831d058234ca64cc1fb001202dc64c81f51a12002406580c70d8e1aec1108c8304d5326606580c703f2488c6884c8d98aa07ec05b800927c64b8c0eb80cb00ce1c6434a94110c42323493982ed058a32640fb8d831992325c6b684a30ebe35ec44b941d1a0b1dd40604c998012504403b8c99282e4bbc1c6926a9933323493982c50012504406587190d2a188405b93e325c6075c03392f11ada35dc6828c990966128c6be52f1991a49cc16282ed0012504406587190d2a02dc9f192e303ae019c3af88970eea0304a1184b3191e4b9e2518d629adb019c042935908f635b42558c92a4e7002462a93e31a7607dc6994c8d8012504406587190d2a188462a80b727c64b8c0eb806724e60b942518c8d1a7634f469b8d3903ee0a1c25992c924f1323600493e324e60b942518c5503f60bb497381f719194b9e00480cb0e321a543109411016e4f8c97181d700ce33246ba8d7b096649e2939c00927c6238c9648c8d8012032c38c86950c4250440338d691abe0a1c23d831d0fca0214426876698ab07ec00493e3016e032c3958719191a12f425a84b918aa49cc3a38695282218846b98d770946127c9a781d105ca35b40d882c509022772646c59303f602dc00493e325c6075c06580c700ce323400581f925924bc414092e6a4471b1c110826d04d619241b79222a5cf4b9c68452f1a7c649ec110826b06de3542646c59303f602dc00493e325c6075c0339411199232340fc92c924f64b9e6a8836f24d54b269668d32a4f749e469982c11a1132360fd85930012504466480cb0e321a5431080b727c64b8c0eb806724f64b241ee8c8d05da4812646c00925920f740f993e303ae01dc65c8c8d26f549ee004859303e607eca088cc927c61ca438e83ff07a60d5c93d82ed1a6149ee05b800927c64b8c0eb806701821dd43bc8897110e1d7c408879125ce4f5c66c4d05a7c634f417680c10eea225c3ee831f1ad20f749648d589993002405b8077282e4bbc935836f06d207e2004ccc903e6002468f4c91a5c6335410b8d0098ab1c6c38c84b509724bea33fcd4d0c1a351a004cc9101961c6433f86950be633240f381f318aa00240eb8067273a33cc9018d67011a035467a8d0104f609fc6a1869b1ad133d638d8719096a12e46b18ceba412357a648c67f199207cc64882ef19d31a846a14c91999207cc68f467f999207cc33f8c879ad60bdc68f467f999207cc6b58cc903e6315433f8d668eab1d546bd467fa4f633240f9867f190e324468f80cb19d209ec13b8d0499d312f40eb8067011a03043ba88970fba07cc06580c30e321c746998d430572333e15f831c992333240f980b719b5321e66481f3016e321c66d467f897a49ec05b81d70186019c38d87190cfe069c6688c9125c633549c380c10cb6482424e8779267e337c2008411110e33744089414992302dc0eb80cb018e030c03387190e3a0af49f493df006e08446408ccf011609dc68085f30bf611ac66f467f897a49ec66481e703ae019c04680c10eea225c3af8c870cfe33ac9b78ce88cff12f493d81d700ce02340608c870eea225c3b58cc903e6023406580c30e321c7469982b927d20afc33f8c8e990f12f493d81d700ce02340608779110e1eec4088777113220743ba88970ed633240f381f301861c6c38c92f1241212742008411094633d46438c91192606c49b14c87811a348464380430362027a648c08d00ce17ec984845f00f211d49948c9099eb019c6758cf719ea4c0e2fd9414a5e3023425e8d63253f157c944c65b092149ee66481e703e6344e06a8cf29993315400480b703ae032c06180670e321c746588cb7198e02341ef93fb199232e415e8037044632d413b8d1319960bdc93d8d0101ae033c9fe8cbaa4f7031c2f985fb08d6330a689c009016e32c462a8cc701861c6438e80cb199232e415e8cb7044632d413b93fb07be02340eb80670d2a17cc93d8d0105de344a680d28904b933260048c55198e4fec65b83df016e32c404681d70196019c38c82f31a02332c34a85f3199209743df884d0efa030493dc0d71a271a8465d4cc984f609fc65d869b199134060048cb705e6315466393fb016e32c404681d70196019c6808cc50abe196c65f9347196603540608777113220742484d0187be02dc658808d03ae030c033871b0e32482424e8cc3080210442fd8cc1008611d422f880f1022226444387410ef2006406080df01aa3274659815f1979315600481f7123307d465f43df8196030c38c871d0422085c15e8cb8840b1c6c38c84b70976501a05ccca304c100261028c55280602dc62a8cdb017233cc10292030256032c650891907be019c6a880091a2635ac93d8d4301ae340293dc71901961a5438d86c30d761a6c94f862a9a2702dc66d808d2406075c06580670e361c6417b84bd24f6350c978825d0f7e21343be88150182344c0678d63191e157c9f4941f17914bc638d87190bf6357c94fd2091ac6) (ReplayFast.packedGroup 6 0x7d40fb8c8d016e00249f192e303ae032c033871b0e3203043bb88990f361f2c6af92091af208141f2818b0026038415192e519950f966568779110e1e440fb859303ae1c6c0c483e4840b07dc6bb4183995a07d43f1929f0306081467f418380124f8c6468c7f017e060c0c281ad04be02dc97181d7018e019c0d781b1192612dc9a78cc5195632546b993b524ea343c15f8041042a0a6c3e688870e8a1e4400c93510802141c2344c93836202fc0c18185198232bc64d848b057e0b7c14f8d151ae21f34443874498ff1d1c25b8d3e8fc732b40fb800927c6330c9f58cad03ee330c0c28c8d04be02dc00493e325c6075c033871b0e3203043ba8777112e22643af87cb1aee1f8c9048ca1030a06b40fa81f704be02dc00493e325c606bc0d88c7f1ad6340c05b800927c64b8c03382a3000a359403f4c7f993a31fc9da8cb48fc706b467b81af036232a464993b524ea1f8c6864cc3991a00240658d791abd32b6646825f016e00249f192e303ae019c38e8c99244649c40fc927d1ab60bd406087750ef2225c44387ab0f2232b46618cc7258a33ea661ccad00124f8c6468c99016e49c40fc927d1ab60bd412f922325c6075c38d87190abe330c9048cf925b63312661cc8d016e00249f192e303ae33dc96d8cc2995b02dc00493e325c6097c646922303ae019c64c927103f249f46ad82f501821ddc44c87cb0e361c640d6818525e232b46ba52f1830a06b405b800927c64b8c12f8c8d2446075c0338c9924e207e493e8d5b05ea03043bc88870f2220443bb88990f961c6c38c855f25e2482467c8cc5035e06c46558c95276a49d415f9386a5e3060c0eb8cc30b2e4d4293ec25f001202dc0fc92cb191a032c6bc8d52a4e332340f98cbaa4471c6c38c86a1281635d4a0e9222995b33ec90481af036235ec6568c970cb649d415f829e99831c6c38c927099771c6c38c8d5f1ace48242af8d6299331d1c2af8d3a991b02dc00493e325c6075c033929f25e232346738cd526f60bd40604c8da53e00249f1871b0e321c7465d8c99191a2e3c66081f71a6635ac9dd8d038cb6358a660c71b1976326438c871d191a2e3c93e929f088e097c05b86c30d7607e46ad867d171a1a9c3124c8d9976326493e81d700ce323466081f71a0632fa660ccbb24fa4bc494f80b700124f8c97181d700ce07e46ad8cc101820bd49f080e1197133066468cbb1981323665d927d25e24a7c0c18c8d03ee4f849cd4cbba4fa4a7c223800927c61c6c35d87190d8a07ec0f481eb24d634cc6b593bb197e14e42898d630cb6157c6114c99993249f4978929f016e00249f192e303ae019c9838cbb01824fb4223871b0d761c64362853903f24e8c6ad4cbba4fa097c05b800927c64b8c0eb877711321e6c0c680e1197632fa983cc9924fa4bc494f80b700124f8c97181d700ce062498380c127c24fb60fb93eb9a660bd46b553e180124f8c05b81d70186019c38d871903f2356c17a8cb91a76144c2af93511a721e4c24e887308021044409845d08ea34d2983c1d70e361de444387911982164c0fb83e592320f949a84cc18ef2221c3c88775112e1eac93e825f001202dc0eb80670e3a07e49658cf119824b1610092c527ad330693e92f10012032c06380c30e361c64663855f198a12749838411198149f6978929f016e00249f192e303ae019c09581f3123234cc6b582f501821ddc44c881d277649f46b153bb816e00249f192e325e2075c033929f1ad634cc17a80c10196031c061871b0e32127498384111ab9326694f8447016e00249f192e300ce1c6c35d87190d8a06140c093bb03f6079c0f481eb24d632fc29c8d331ad6144c17a8c230cb632629ddcc8d03ee4a7c6468d5b03e6111c00493e30e361aec38c86c50a724e6c9d1c2f5197234ec289868518454e6e64681f304be002496592f1016e4f8c97181d700ce03043bc88870f2232f49a885131aad32360d692f1253e097c05b800927c64b8c0eb80671a6635ac67982f5035e06c40608ca7191e1ddc9da92751132342415f87410f9632329c3c0b700124f8c971829b053e085468a8d110cb650829bdd2f1253e002405b80cb018e030c38d8719266a1274983841119b94d8e67681af194932d665c8c7f196a49d43f1c2150fc54d46033812ea66b00249f180b7263b069c98bd38719cd4c3632d8492a60f1de44438811080200dc03384752826117a97dc35704d54bc694f84bb259f356c6b5529f8d42097a935cca11ace07a467d4d4da596355a65dd2cb1979097e00480b703ae032c033871904be335c6a181f303ee002c65d8d4b0d2a50446bc80e10be635346a3847b0972144c09791fb08c535e638c93f899fb0a1c23d875380ce4c5a12fcd790012032c38c86950c4217cca08825f016e4f8c97181d700ce32843a98ced19e633f467b8cfb05da07cc23d84b91966030428993ec8ea7097c6508d790012032c38c86950c4217cca0880b727c64b8c0eb806703ce07a465f92c91ad2357c6b3847b0a2612e43a984629af3097c05b800927c64b8c0eb806700164b246bc4205896e1c6c38c8205097a49aa939c4390bdd49ae25d81eb0ea9488e9048d7a9af332846798cdb1ad634cc6b381e719ea32fc06080e10eee226440e929f1933075c67a80c10ef2221c408871b0e32358c967920906ae357c2899356991b)))) (q (q (ReplayFast.packedGroup 6 0x32a205bc7190e360a6c90480b92816078404680090d761c7436292cf016e4f8c64c8d33060e0f6c1eb800b051e0d5c1bb83dd255e32e429c8ced01c2144c9e19357030a1a145c240b781724b3c14d809928160784046871b0e3202dc65a82eb06060be424e8cbb1a3e350c20885fb01ae09ec6578d5c996b02dc14d871b0e32026438e8cab857a00dc24e40b78e321c6c14d92090172502c0f0808d00ce34fc68b8d3305ee02dc147931b195502de05c8d3f1a2e0bdc699829b01321c6c38c82fd093a104405b4cab8f22002438e83db06ae321465c93791a61325e2518c8a851f026400487190e3a033c0c4828e891700f4050429b8abe02e4a0581e1011a35fc14d848b1a72358c18382fd08d6325a245c29b0abe122a235c0d501ae32ac67c429b8172157c6bf846b1a720bd4a0581e1011a019c14d80c101aa035c67c8d49255e358a14dc0b90abe35fc2358d3905ea078400480670e3a1de444387910f76358c1ed83d706ae0a6c65a8d2688d702e42af8d7f28160784046846b01ae033c6a493e91929325e6938d490fcb09ec39f448b8606358a235c0670e321c7404b93ad057a349c01480370422088c17b8d0f04ee34042f9846b26890a6e033927f04f635541f38d488173023400480670e361c6405c87e5091602649048205093a35d469d84111ade010c23a84a3192e033c65482eb05fe0c246a58d29058a085c13d829b010232b69a487cc89171f9465687e51af602e404680090e3a1a8434c8d4b191a360c1438d3b09164ba403888eb0199122e176828701ae1c6434a85f300ce33a46ba8d791a52085c9848d010f76122c44387cd054533a606b84b319f9328e13d8ca324fd330e1f38d56996b0ddc9eb8c928fcb02340f087e505d60bfc184830b1976350c68f8cb519831a646b44cbd80ce12e498d8cbc9917035c0678c8a997b019c40887bb08be11d46908d45042e09ec12e40b78abe07840468067051e34bc3a38d171a6a033c01e84b904f602da65ac0d7097217e467e40b788ea02dc0604caf88ea1d4a3f2c55f03c2023400480670e321c7434a86a10d3217cc6468ca91ac634e46a48d7d07ae035c176828707ba0c7c3f087e5110e21343dd877d2612030469384b91af235ca654c71b0e3232a2655d2af1a91323638c871d012e062615e8029012e033205cc185031202e46468cab195b0c2c6b34cab998e002438e8d6707b60f5c1ab83dd278633ec9518d56991b06140c3808d00ce323417582ff06160c142348d3319ea350c067803d058a4c9c04e4c8d80121c6c38c8c8d1953026424e802b0199323638c86950be61a64350855f017206240c28187011a002438e8c931ac635246be83db07ae035c1ab83dd278633e49a393e31af234e46b982ed097233f214ac2c111c502e605c8d6706164de46ab40b98012019c38d87190e3a157c14a8cbb06160f6c1eb835706ee0f7465486990d2a48246be86a10be6349c13f8d4901ae0bbc05c42958abe06240c28187011a0024033871b0e32111c25c8c8d195211a46b180cf007a026424e8401013e1dbc3b6888711321d143bb8019052a0302654c6c30d761c6438e830b0d320f6c34a83770c5532360388009030634e46998c8181320f9618580cc840b1c7404b8719060a0af401b871b0939060e36186bb0e32025c9d683050d2a1a6431540b78ef24d240404009816e060c06b80cf0012335c64084a30d424cd2004c20503d2032c004818301ae0f9464e8ca91ad6033c9a78d630cb6323c6a18c8d0e361c645f884ab0d4e35742408d689953002410281e91ad932766bc86a11a8d0f9610281eb03d2079c0c180cf00124f8c1f28c8d1a661b1435d84470a721c6c38c8d67197e35ac64785130946340c6114c8d840a07ac0f48183019e11a23f1c4a3192d11a66b38c8f0abe4b9a147cd3b1912157c14743e5840a07a40c1825f81ae33a2102c18301ae03540048cef040a4b2c67842059a26060e00480b701961c6c38c8c8d0306337c9048d792669060e646825f016e00249f192e303ae032c0338183040a07a40f583e5244603043bb8899103a357c6bc8c9c840b060c64680b700124f8c97181d70196019c38d871908d207dc0fa83e5195208143f1920919561e6c44c8777270a0302655c18d01c232fa102cca908d207dc646871b0e3208146559209270932ae67b8cc903624d3a102c2051952032c0048c8d08d207dc1f281f5030602dc9f192e303ae019c38d871901821dd43bb889711321d7c40e8d6b1abe482465f8cf31ac63594986800700fd081610284689953032c00484691af21f8a234c00927c611a494f80cb191a0f946ad82f504be4b2c6984469a53e002412f8c8d2446060c05b93e325c6075c03380c119524b2c0f98d5b016e00249f192e303ae019c0608777113220740c1871b0e3232ac656920908d20054070930d198911a66568cab0e321c6c90480b700124f8c97181d700ce03043bc88870f221ddc44c881d030632f49a8850708d24c346aa4469818e10042344cad991a354a655c00927c634c2654c777113220749718c9d8e361c646998c9b9ad6357c90492891ac51dfe3bf80c0830732340c181e903d632ea649ccc70abe33120c1cc8d0012032c38d8719195a07dc1f281830fc648246bc93848fc707dc6468d5e87cb35b417a8d5f1af235aa0c1c183195a) (q (ReplayFast.packedGroup 6 0x2dc046817d0012019c38d86c30d761c646118d1704f62a8c33e8aa10c5e111c3a3932125c21d0c060481d8306321405b800900ee1c6c38e830b07b61a6440e807306d24bbc47c80cc903b060c185877d00121c74642881d05da327434c83d707ba19ec046806719fe34ac694828703c2481264ecc85103a0bb4004818319371c745c2c30b07b60d5c1eb83dd132b019c651481d8012060c38e830b07b60d5c03386991952308c69e881d1af20ddc64c8d3708f6265240ecc8500121df40c1830b18461a6469e82870e321a542f98ca91a721c741ed83570cf602340be80670d861aec68b8cff0c564b64681932125d5060e3be80b7011a019c38d8719132e060c9f192c901821ddc44c881d193a32d464d8cb5193a265c0468067190a1df40c193e3259203043bb8899103a1dd444b876b016e4b3c6878d6309462e146474cb59ada060a64ec997011a32143be818327c64b2438c83090d2a19fc2f9860f1abe33f46b44adda3ae35720c1cadd132e02340338183190e03043bb8899103a321405b871b0e32357c68f920904f6358c64e91d71aba10142464c9d81821ddc44c881d0be64ccc6804add932e02340338183190e03043bc88870f76321456e8d1f259e09ec2fd930895bb060c6438997190a023403387190e3a347c69992cf04f6025c2fd8d0104220aec234c2bf24f1060e4cb8c850efa0234033818319124b340608775112e1d7c6af8d1f04f6085c23491d70d32357456e8d689913002405c8d32932f076466189968307060c3be92cd190a023403380c11a3e1de444387bb00ce09ec98485f91981060e22381831a6532163be899926d23502611c303191924de13d8936971b0ae469949998efa350a4cac4471a7634e465c8409190a144c3cb881708b91efe64387bf1ab5233e96c82f31a311df605b80090e361c64187899500e60bec3be88cf193a4b3c06686831331233e17d844719521a84664477d932a0bec004877d196a4abc9bf89968efb265417d93e300e60c3c05b817d00121cac38d87190e3a1df45c692af07ae0f6c1ee835706ee32746ad8c2319520334049899903a2196c4678cf903623252611c00919da32e407080cd2786024c0d88c88971b1df44ca82fb00e60c3c05b8009193a4b3c6548b8d01991df64ca82fb27c602dc004871d1a460f6c1ab83770d42356c6628c2319321df2611c4470d761b142c9853918453316691899500120bec38e83db06ee4f8c05b808d00ce32e465482f5198a03046878d130eed308e046871b0e3203842898c230d0a4d5a691c99505f64f8c05b808d0012019c35093eb01821ddc44c881d1a664b3c6548d0f1ac52e365c68d629a4319fc6af4d0f88124c323bec77d1a75265e0f08d66932b265438e82fd00120f5c1f3926f016e1c6c38c899719521a840668d271ab6025c4cc865b1a2d265e4ca80b70d42356c38e82fd00120f5c1f3926f0e361c644cb8d532412355406680971332196c6984997932a1c7417e800907ae0f9c93780b70e361b0c35d8447051e356c31785fb132e03321eac6d107a933c600482fd0e3a0f5c1f392af19e1340e97980c099d70bcc93f4995816e002438d87191a061a849c2899519d5340e05b808d0012019c38d8d0f1ace330c0ec86a10b56321c4ca85070182357c3bc91ff110e32fc3c88d029a1f02dc046800900ce1c6c38c81e10d42321c96780c10eee226440e89951abe01d49048d63171a033417c8d0e971b1c6c38c8097283e26624cad2cf1a3e1c6c36186bb0e321c7422385fb0c5e26544cb8c3d171a033417c8d3306420a4c5804d15901e344e44c881c9a23025c17c80cc9a1f4a246994d0d991e20446994d0381c24d4267fd2cf0616002438e83d70e361ca48e9936707fd33de06092f5025d02de05b8ce98e3600242d34cc38e3632f68e98cf2996b05f438e81d9269633cc657c37707b5326638d85a6992f0bf46544a738e361c6494747e3a4de03323dfc2f105ee346239fc07305f60332147c6c30d761c64147467f861235e2234c0670be6340413d827f0cfd0a3e17f86950d3618aa05cc305191902de38d8719017202dc39f92091aea0a3c2348d670efa4ba40ec930a8efb36143df82f50976023403382170efa17ec5398d0088d3033c3f1428f817202dc6c287190e361cfc9048d75097634ec14784691acd0a3e05b8d3b0e7e035c14782f91a9529ce13d8d4a8e7f02dc39f80d501ae33ec6a592af1acd204617c93e88e7f02e405b8d851af612dc6b384691a76196c39f87bf9a523534005473f817202dc6c284691a7602340be87190e3a1df46a5827b0e7e4e0c539477d80121c7417e8cc307ad11a6046800900ce1c6438e8097275a0c0c9488d29057a0f6c1eb82bf05ee0844111835707ba344413b825b0f7e1edc42688970efa1f74060831b03b2352c9578cfa85370a8c009818a816f002414d8811016e033c2348307195102de05b80b910224b3c17a940b03c2023403380c10eea225c3b58c970016350c5c28468992f0a6c408800905f632a25c2c2c50915204614d8b851022033c23482fd192d204605c829b016e2e1496780990e361c6424e841108020bac904940b03c2023403380c10ef2221c4088caf05fa326465e85fb126d32be05c92cf00ce32ec68f93031ab924de49b8d1c99334b3c6af8d230fca351a5c2c29b0012) (ReplayFast.packedGroup 6 0x1c7412f8b9b0abe06146b38a431aa207ac3a1c163039d069e68f828f259e357c2fd86bb0d8618bc395871b0256079c48c8cf30abe097c32d8d331a1a20440d881d1146506260d3871d0e32025c17c81888e5300a4010808688d74c9c05041a780121c6c35081a71a6611ac6358d63259e196c6a881690b4e12760048c6b088e01d438d87191976021c0298051263e327c51a446b9a661a840d386bb00121b0c38c871d0c5e31ac6b18d1f1abe4b3c03785fb0cb6097c5cd818514864c7c04341ab80a2021a0d3d317276d02de0048c6a8017157c6ab4009816e002c004871d060e0f6c1b48b41016e1f8c005c0090e361c6438e81ab013212740d58099016e002c38d87190e3a069c66a83031955069e3b6800b19ae334413d87190e3606ac9048489016e069c36186bb08d6356c317933f14e2296425192b688d711ac05880bb016e002464d41ab816e002438d87190e3a1ca404a81ab00664bfc3948009124e1db405b800b034e1d0c6ad877d0eaa4afc95b88e30e8e196c1628c948e8f1c6c38e8095001206ac06d92a7035a02dc9bb876d08d602c46528747007e1e0a3bac8730f0d1d56235800b034e4dc432d93728e8702dc00489270eda1c7433d830b07ae0f6c9a383dd06ae33fc38d871d012a00240d580db254e06b4493846b0e864f0c0f18cfa8e8732cc0ee8cc68e531db423580b1017602dc005800900ce1c6438e8cd119ae09ec394809725220c0c15e82bf07ae0f6c10892bc8e53002c23580b1017602dc004871d0e862e1466a446b8e521d543c9846b00121ca405b87550f7e1e4a3aac0b700121dd464b87548f271ca404c80090e361c6438e8793093b06ac01a849c8f271ca43b687190e36482405b800b00ce1b0c35d8cd119be335c13d82ef0f26356c31784bb0bf6324448292c68e5302dc3948009060e01cc3f2880d812a0332235c009016e0c1c23547e5816e1ca43f1c0090f7f1c7418383db06d2002c66c4729816e1b1c35d87290eea249c3aa8779a7aa4fd41f383848eeb035c06a80b700164ecc6664729816e002438d86c70d761c6438e877505d60f5c1ed83dd06ae1de404a8927254e06ac9a38385035a00cc06d83e7057a233c39447798e3a02dc00482eb07ae002c66882ef271a335a3bac775016e002c0d387790d06356a3bcc71b0e3a1efc04a80090356009c1f280b68eeb1efc05b877906061dd404780911a711dd600581a70eda02dc3df877906060c2c3be8d5b00ce03043ba88970ebe1d1c32d87e51a4d1de638d871d012a00240d580db00664a9c0d68927016e019c38c83d707b64d1c15e83dd06ae1ca404780c10eea1de444b88870f561e44100812d19651efe3b680b70016335c6708cd10f7e12d425b8cff19c51efe13d800b19c2024405b800900ce1c7406092c70ef21d0c66a888706161eec9a083da8edb02dc00580090d8e1aec38e82fd07ae0f6c1f39397070902de00580090e361c6438e8cdb012a06ac01a938f00164e7466d871b0e3a025400481ab01b6009c01980b70eaa069c048876d1a3e4f8c69992c90cb64b3c18487e30f7e078c0ed8cbd1acd1efe03387bf01811f8e2598d208f7f019c3bc88870f224bec096476d8122002c9ce8cdb0e361c7404a8009035603ac65392a7035a02dc3aa8a531a864a143b088990eda1efc0ed8cf3257e027c64747bf816e350c005939d19b61c6c38e8095001206ac0758ca70eaa4a143af88970f1a1dd4177809101b6019c060812f096a141c2d58d668f271c6438d920900160024033820514e600d4208926119ba335c66f8cd119aa010c23a80d704f602043af88970f6e4c242fc869919c919fe33f8cca8efb3524697865b1a9d1d5600480d501ae4bf464547478e361c7404a8009035603ac6978ca5250a345a05bc00b034e002438d87190e3a1a8466d92cf012a06ac01a8c55016e0be4699446b8e361c74235474380164c72394ccb9278633b233fc65b197111ae04a81ab0307009c06640b9a5621d7a05bc00b00121c6c38c871d19b634cc04a93010355002e004871b0e3202dc00580d501ae02e40c18c8b19de024c251846b0e52356c6118d2f0cb619fc551472986164a8c3f141838172002c06a8cf08173060c05b800b019e02e438d8719191e4b3c2518d630cb62a8c0c180b9259e02dc00580cf191e128c6b1865b0e361c6433fc07b17e1097e68f92cf0e361b0c35d87190c5e357c2fd8c3c8307002c06b8d430016033c68640b984be002e05b80090efa060c05f867f0172356c005874309764d6c6118c7f04f61d1a05cc67f03061df405b800900ee1c6c394871d0cf60c2c1eb83db07ba0d5c05c869919521e4c039836907fe474c066875525de23e23c9c0bf19fe1d544ca880d1a511d566a484b51a9502e6185867b001202e46548d39096a33fc69d467f83061d540c180090f2619fc1848ca91abe12cc6b1479393321efc0c180bd017e0024033871b103a33d468f8d671abe09ec2d5852b0a0e32fc07093510f1a1e4c44b88730ebe1ef403e9309008617cc56e481d8306002438d84b90b4e359a3dfc18319121d56a0592cf097612dc674871b0e321d523a1d2d31a9d060e3be80b7190a060c40e8d5b00161efc3a189370e8f019c03b871b0d861aec38c871d14da2a8c33e82930cb62a8499592090c5d1d0e3be8183103a002c3df8d5b190a))) (q (ReplayFast.packedGroup 6 0xaf604b82bc856b025c15a42b7812e0ada15cc0970571316e04b91c08577025c15d43b38e3a0eca2bbc71b0aed19c638c86708af31c6c2bc457b8e3615ea2bac71b0ae9051e0388146815b024c056466f8e3219ba335c7190cd50ee638e83b8876b1c741da43b18e3a0ec262cc0952361069604a81a4834702540d141a9812a06a22bec71b0af911b603a846c801712240054c5780124aa262ac6ed2439314e20b91ec9847002463d4b9b801231da5c7c00918e92e360048c72970b00246374b49801231b25a0c00918cd2b760048c64954700246314aa180123182538c00918b529660048c589487002462b499980123172060c0c1215a441c4cc90432006290c7268a531ece053489347c98f920a72529c0d903b206bc3c692849487055c893499982a6449a4cad35500f924de1a58ec8903b035c01f80df10391d8e3e688870ec61f92493cdb9036a367a48cc08d01be06bc0c549058b8e00e2467c34b20c521f601f882581ae20763c192848fb321e43ec481186963f8a14dc1af053608023f2c0d725091f46377870e8f771eec0d881af1d211eee75f81b51e6d1e6e0ab8ffc8537023c3d887ad10e622643e7879b0535030606090ad220e400c87282ef011a085c3cc904301b21edc78082c503620a743e8884d0ee602740228f6702c6449a3dbc05123a91e660b491268eef05a486d472982c63cb233fc1691ff9030639490ad220e400c8728e4d1f82449c06080d7042e023413d82ef0eee19fa3c8c1df01ae1e363b188870f5e080a3bbc0e103be035c10b808d04f60bbc035803f250a1d7c44b873d0f1a1edc99e8019025e097420084570a0e458403a846e8183035c10b808d04f60bbc3cc9043018206bc33fcf670cfe1f7c14e467f85821f92237c06b0cfe11bc3af85f3112e4c4233fc07d00864b5c8ae40c181c2077c046806b031a1e743cd888711321d8c3c887bb0eee01f4042935104ba0304021844f0be619fa3ccc0e103be035c10b808d05de1e6414e87cd110e1d8c942936f1ece1f961a590728f33035c0468093057e0b0496e90731ece016c94280ad0ebe06b444b879903191f2e1a5905a8e871f343e5888711321e443bb8743025d1f8e0d787dd86963d1a3dfc1ad02051e7e160823a8f270d2c7ad478782be3d1a3bcc40108ae141c3b6c5f322261d1e03a846e8e8716540604729a15a441c80190e51c9a3c04177808d042e035c01e82c5053a1f444268773014119fe8ae91d722c1124e2d385a909aa15ea205d3bf0f3d07e639683fa835743fc13d8e408017021c36386bb0016249c3bc400b810e1c740d583d31a5a07e49db808705fa06ac5a4871b0e3230d4043871d07b607dc00541f98356021c5a4840b1a6106ae0fc86bb0d8e06ac1c286c7081b052c1a742638ff220920fcc75503570d5c04392af05fa024438e83e727e20f5c9a580c303ee07e4206871d010e0bf41f383d7018e098c0d5808705fa0f9c19392d105cd098e1ab8263010e1c7417e83e707ae07dc957800918c6476424980090e361c6455193b918c209e43538c788927002462f93b70e561c6c38c81d118ae06c451a426383f2021c38e82fd07ce0f5c0fb80c3255e4fc49a5809104c610369ef881125221db415f802123aa002462e8c5f23b2318462b80e1008e06c4068809d031a1dac1efc8970f31098e38e808705fa0f9c1eb92af04c607dc1ef840b8cb61a846ad43df8e561c6c66a8d3b0abe058c0e79363145d098e004874683f3021c38e82fd07ce0f5c0fb93f10e860c3c048871b0e3232dc6588c5307be331c64984b5064e0afc33f8cb903f20bcc5e4829d171e0eec3e687d107420f84443884d0ffa1eec411889f04c6124c43e86e10816103435c467f8012021c9f88c5b0e3a0bf41f383d701861ca43b641f98d4219fa043cd51001207e4043477d81ba04b23bdc09503e203323b6c7190e3a4f2a3aac00918d11d1e632865b0d4231ea043c087001231ac8ea8053012a1cac38d871d27211d0e034806b196d0a3e0f380cc831308841264087831201cc0048c6b0e56021c02880570961062666d828f031107e60b48c6a831306246b1808d19e607640fc93851aa2350c67980d91a3e01ac17780c10eee22643e592cf001231ac0378743010e34cc00e87468e870bbc0048c6b0e56085c32d829d057e0b14647874326451d1e03787190e3a4b44043802100a20ba415d41f99aa2350c67980d91a3e0bbc035800918d61c6438e81f90e8e4b4468482131932030c06586950be609743db88970fba0c7415f82c117191d1e0048c6b00de09d404380551a1107e667981d9001231ac0468d67096a1d1c1828c8d02ae07e23a3c00918d6350c06c806b05de01bc34c8d6904fa49ec02a8086893b025c38c871d256a0ae20d3c77b0181062666d81890196030c00487190e3a31ac0d38d330e520af20d3c6a1270a4b3c64381891a3e480c6b1800918d6069c0eb80c70cb612743a38ca1035601ac0048c6b011a323c06880c10eee22643e58087053a01541648d08893b079c0fa849c8e8f07e4147c00918d605a46a8425f81a24ca20d3c08d0312075c987828f1992321c6b18d1f259e357c90184090bf6069c65f80e104be196c6998d0d27be342402380190e8222643bb880f01824c14068926a84bf1aec68f828f259e357c2fd800918d61b0c317872b0e32) (q (ReplayFast.packedGroup 6 0x381416082910539116e0ae87cb043e4b4422d4897a29617dc63b914c88b7085c176829d0f9a4bdc43b85f3016201ac047815102d605a47b18fb920de451c06f804b025e143c3a28507227a10043a3435b843e085c1ad845b19123afa3a6cebf0f76225c79b445b842e01ac176808f1922367c1628877053a17cc3e692b325ee1dcc65081491ba2077c070812f273e141c22d8e610e8e1004207874d00923962650cd9f124e225c6dc4c9182d2085c77b8c89858a0a6a638c045036a027244bc04501390d6e1ad88971be6058c81e489782ba20de0af8e4086b7087c10b835b1be620dc14d47df842e0bb416087df053920de15f93230a1316440e7435b843e03042848e411b72037c63881e9042e01ac176808f07d20a7c15f82c10586381402d80ad035a07240a9816d1ba239ac1c3835b06b20d5c2558e590a0a31dc02684e90cde04145dc878107c64aec39e87fd265a16d42038d068fbf085c148c7cd0f6a0a42284c5090f9705a43e547dda3e617723e5c2c10f0f4b448374509843e0a7e10b829b85da1f7c14e4291809608ea10fc787204a14246488e152142036469282ed043e3b543e582c5036200f40a6809d1f4a1dac14f81672185087e6488e15050e431c850828120b60364176805b043e0c543ee806703b2023c0d780df007e0a6c10082910f5e1eac39e93490f0a100403f8105084a138485a87e38bce111210fd0a120b61f7482d87e32142019c0ec8d25011e037c64490c302b63e9444b8ca125aa0f7c9b5884f18c621fc48c818d053a1bac227859509920e8410f8515106e21ba650c03f01be326e3c081029913322444b47e38fc6428214fd2d5053e318a649c09d000a0a723f0c0e103b21dbc3b5877125ee0f7c3d8812d031608041ab839f07ba0f423e5c0d91daa0b140d88f4701be01143e4d283013914263c390250182324c70a850921410c6e176808f06361f243f0800518cd142664d87cb1e8d0a7e07092d526d621fc14f829d0dd614241d0821f06be1d6c35c47cb99420b043e54ca3881e1112650c2ed01b21f2c64fc2150082327614e8cad00f9326e06c81d9035e00fc03e89950ebe0f7496a83df191a246464cc39f07a5324e3c38c92992f011c10a8c95813a4ef414e4c93a04a324685081d902c63d1c0d78c9125a2416a648c0d905da0b0410a829d0f9e223e3d882028f0f1e1c76a82c501a631cc70a803d2142054c0af816d1f4a3d1c86181df01c206d404e888f0ede1e1497b8c8f820a14f40974c8d86ae0dac6318fa499171c9c40083e28f0f03043c388a71e8e42841ab836b02d23e9470a80d7007e318c8fc876500fe05b48618c8988fe321625590b498ff105420986ce98f701f494c8c628f0f03046398e150f0e0a0482d90a107d20f4c1a383b68f0f1e1c8504c7786160f623c3cc731c2a035c060878707d207a463b8c79835a083a63bc03f01be31a263ac2ed00820b0410a829d0f9a1ed411d4c7382d24282637c4db0af51c5e39b871698db1ed43e64c6b8696406a634c78300f9319e9a4807c9157141c23647998f3239321c3cc650f7a47e4631437f86fe1b041c348a782be428214dc1d905351d0e0f18742914b078496d47c985da1f22235c08b08d5228e0358d00914301ac681489f80ea47da3a7c06d0e9d14c62988532913b04748ed4899896a4c1244bc0df27c9223e04593da910f1c74906477d83b61df2442c075019921fe0ed935090f3076c685448b8116122a43bc2f3266121d600491d88103019c040407d80ce01f2041c067010501fe033807e810b019c04245db8da6176a2eec6d30bb9062e046818a84b701ac12d40a181160282052c08b01490a8604782a0853b023c14e418d811a06320c7c08d031d1186036846088bf01b422f409d81160272247c091091d1176036845c88cb01b4232446380da118a12ec06b04b909860358260826b01a409a412f80d204ba098c069026104ce0348132825b01a4096448d81221232248c0910921027e045809e8147022c05144f18daa13c2277c6d509dd13b636a84ec8547023c15146ff8da21bfa381c6d10e0513ae36a84ea853f023c14f45df8da6177a2ebc6d30bad176636985d890e3223c43f4835911e20d23f5c88f0fd52156447885490db227c44247d5913e1f523d2c89f0f491d1644387448f6b221c3da4785910e1e12427c8971a091cf644b873c9037225c4384803912e206a400c80310011fde40187f68fb7200c3ed47c790061f1a3d4c8030f5121164278844906f213c41b482f909e20ba433c87910d9218643c8860903321e440c485790f2215a3a8c8ab0ea1217645588668ff322ac42e44cb8ff2132a439c7f910ed21963fc886490171fe4405484d909a21d2431c84d10c5212e439884a907721cc41d47b190e61ec233cc8990cf11d0644c8740900f226440347b391321eca393c8a70e4d226e4528726910b2274393488391361c9a440c8a30e4d21ee45087268d73221435c486f91061ae2413c8810d711d4643d86b88cf321bc33c44cb904e132a00cc75100311d363a680188e931d2400c47458e8a00623a0c74100311cf639e8018932b0354033899498cb01ac6754c6381c201a4960491983b22462630c0732755317e04b921298bb025c90a426b80e609aa336c7190cd909ce039827284df01cc137426d80e609b2138c07304e1) (ReplayFast.packedGroup 6 0x1ac10b82f3011a1db481981d901aa116c13b906910221de47d8807103e605347ad80df035e326c427873d08020334185911f097a12ec88d9113104b14ac8f6477981c203540ec808d0ef201fc3af92d5109e1cf40978401103b141c22a91ed22251de604681d901c241a406a834b1eb606bc64d92d5109e1cf409784010a0e47b4224911288b703540ec808d05e6085c035809308b601f43af876107be4aec9b5884f2526319499682a306561ba43bc8fb106c201c40f9814d0fd203347ad87ef0616037c0d78105223e1cf40c684c5097a16042b04779811a03843bc445b8086116a3bcc2f3042e01ac03e875f25aa4aec427873d025e1de49964811807e1e4a3b6cff521a207a41f4815302be3ec47ad803f0eda09fc654911c8f7f04bc8fc87488edb02340ef80e105e6085c03587bf01061d7c96a92bb0e7a04bc99684010a0e11643b647bf82da12ac88c847f2219116e255910c80a31edc0608051210a3fcc71482ef011a09ec06b845b1ea205347d581df01c2233c035821326de01043af87610e824b5495d8401025e097428384590be61d1c876445b9fe6037c01f845b205606bc412445b807e3fcc06f80d704f60234177806b03d20fa40a98fab03be31ec3f283570ebe4b541ef884f025e141c63b90f7097a43cc8f3845b041d1d8e3af87e480a31edc0608cb7042e014413a827b1c0a37840d58cab06960bb46f08db9035e076406f840b073e0364702805b0ec637441b58cac8ec70bb40d781d901be102c1cf80d904b60a7418a820109561ebc72c87850a130134081425b8f9a32c497b835718c5014665b87b700a2096a148d353110501461488cb700a214240a6805903b231d43b182bf015a06b42558cc118ea03643df80430f2201f23dfc34b20ed1d8e06c821700d60bb4047829d10ee1f3499785f326924bdc9f3807d010a000c021845109563f148bd88ab10fd14263b1805b03f614246354291996e1edc1488de11fb631d40af815302da3f8c7968f91103a016c01f87e501ba0afc3b080ad25261efa161d1f10499096e6f0825b1e5a31d4408425b842e0bb401f87e518ea1d7c3b08fe325764dac949805b04b64cb414e82a30dd20afc161832b015a0e940d687f302061fac06e836099830d2c7ce476398ea1d8c0d78f3c997f143410193c1025d32f617785f7240e097265dc12f19734b543c04cb7843e3faa1adc4e902090146060821f035601440b180d906b6085c160829a80a303640ec81fb042e0bb40288db90e9a06bc06f840b0fbe0e7c702805b195b32b4658c1d90f9e1ec4650d365040101460fd821705da01440ab816f194232b614e8509857e1422650c0d903b20bb43e687cf25ee4d7c3d8932d0be632840d7820299433df479180e1025e141c287846d1ee51d361ab836b070e3742284c509015906ae10f821705da03041488275195a06ac75f901b207a0b14069829d25661dcc1a5874c835709ec13a821719420574702834b035532861768ca11dee3d8c16280d3036a011464a4ca185da32c414e92b30ee632840698cb59b3e32ce9688ec8994305a46504cb1858a05a46cf4cad84f632ac3db8df2995732ac3db81aa99570fa413e827b02d239bc0f48b8d1953083c0e48ca78d461cba41bc337076d0c6e1ab93568523087c10b82ed0522035c18d88371d7e0b1414e8ca5a5661dcc2454c9d82be3bda648c07d007a3bda637c21725764dac12d82a306ae0e7c1e8483786360a4406b821f042e0bb441b815f1dee0b1401e8c9c98d7035c14f483786360a4410f8837042e01ac176808f02a605b440e82c51d223a8c78980df007e1f940ef875f25aa4aec39e812f265a1004283850f0be61d1c785481d842e0bb443b829d0be61f349a4881c906f085c1768ef71ec60b143f28cad0539116e2a981ad03190c6e18d829108b640f463a8c6a8817062c20582a28f970e7c0c5445b86360a4463a901b00b6087c10b82ed106e3cda18dc291043e03040f480d708b64b740e382bf06360f74107445b8f96116c02d821705da3d8c41bc0df0fca00fc3af876126d64a4c14e82bf0f7e02b23e5c45b00b60fa40af815302da20dc946876709561f2a41bc1e901ae085c03582ed011e096c99683570be620743af876126d64a4c14e82a3057e0e7c05683d1035a0c2c41b80df007e040a41bc3df25aa3c8c7c181df01c2213c097818d097a141c2a991e71efd207606b87e5010a1f2c7be847923ae3dca22dcc7520de31d410b806b05da023c0af81530ec6116c79e8f9d035a0afc06f87e5007e077c056875f0e7a008c02e92d5257641dc097932d0806141c2f9874720f11f2e06b87e500fa010c7b5476388b60b0440e8f3c88b7035c10b82ed193e0a743b18f3c86b70d2c702429186b6034c1488ebf1b3e034c0b48ef685230d6c058821f052237cc22d92d12035116e10b82ed011e0b0414e87cd207a4bdc035816302ae05bc79b8f9720a6037c025812f0e8a141c287840123da4132148c21f0182116c5c6829100b61f2c15f831725ba02b40e484ab0e5e39041f88e591b7207a40a9816d1ba239ac282838709d20d5c5dc8c770cdd1f2e060821f08b602c410b82ed10ee0a742f987cd25ee39040f483e902be36e406f815302da3744735812f0a0e14342878e6d1cc2479c10787470b1631ba148c217052220dc6dc429185da))))) (q (q (q (ReplayFast.packedGroup 6 0x24640a98df284b7390407081df05fa0bcc10b83e718e2367c3c38df30362096a3c3ccc102be249a12dc40b073e096c3c34c71971a12b46364787997e0c9a257c4af18e2085c1798cab196e32243c34cc58b7617a265bc1b1207932ae04d82fd07ce058c19387bb057e32aa638c16907da0bf4179821702ba0c9c15f829d25661dcc6388f628e8706d40ae8f62895f0bcc10b8cb7095e1d0c75f81d902961eec74880df08160e7c77b8cb583e60bf41f3836b07a11d0e0f9806f05fa32d2257c2f3042e01ac66187b71d463bdc07082fd011e0f9c19382bf053a1f3497b8c6306ae058c3dd840b0e860e7c2578f148e871f3c96f80e10e860632661c1d903be3e5a660c1e907da0bf4179821703be0384205839f07a20d5c6608c62996f07a417e8169196e3bda660c78f064e4cbc65fc2bf053932de0378cb581260332642cc85200524de49b878e996301ac3be804b01ba22aa3cdc79b1f21326e0b18ffc990b08f46428799193639341798c8925a241ca64dc1b12085326617f8326990b39343db8f00851f01c41474c7383be3f02453c1d920851e360d69323015a37cc02c81af1b7108f60289085047a0bd435090c8847b42140288feb18e6385411e8ed5215a1e348128c8503b2229c17e80cf007a019c04686a121920c9c15f87df013a004c3b583df109e063425e84bb0aa6431485e81f724021f847d24c8587ce4282453c1b1036a40944538f468f97154c0c7423d98e638546938051047a42b417e87cb112e416a3e5c28519611e360288c8d215908f60288c731c2a3fac84287cb204a08f43c6804319091e3606a81d90f1a01f2257c1f707a10a8603881f3019908f606a8067011a06b40d793b51e8e416c02c8215008202b403e82bf0ebe1d8464f92d526d61ecc17582a1047a42b41cf818503021cf425783d703e63e949618c62895f349c1f7872f0b1a16242578a8f085242d23e5c7cb214132360f483ed05fa32b23e5ccb518e638547f580511932071c7a380df007e326c7f580df07e64b541ef90ad05fa07a40a98c8d1f4a0f440ef87ca996b06b48508c9980a23fac63990ad03d20bf470a93b520b60104049815302da3e9486181df01c232644428083217a1d7c28792d5025d32ce1ab83d899333264658c6a7218d3266241816d218531ce7f580510f6e31cc8128c99214132b61eb83d919530cf41db4c999daa03440d881d9215a0f9c17e8327057e058c0b781571e8e430c7d280df008a32fc04e90c503ee1f8264bc2e7064d32561e580cc98db1aa43974a5385fa26560fb80cc912f4ed49dc83ef239120760fb83e49023085414e8c6d04791eb62e086708183100c22e405180a2030487f479381d2051a3c8c1f300e20f92394c2f310ee4cb415f928d015a1d9c01d80828b2b080c04f93430f59030602880c121b514b663f8444889300f40d88994853f0bbc2fb868a853714ac236421f8b7619c20d5c7850edd03060288ffd043e085c17780c1058a0a74959877301a606ac0d880a2818301447fe80511dee06ac10f805101821edc5c68e4103b2112414f8fb903e609ec02c80d905de12b414d80ad035a12ac8998043132a01f41ee875f257631949968357194e225a14dc217057e0a6a14fc27b0892016406c829f057e02b40d6879100fa010c25591328893294c7b140518182014439490911fea434477482f3102240cc0d880d1191241a42ca8e350f260bcc10b81b10fbe0afc01e80d1191241a40ec808d00d6352406f876d04fe447464d92d50e7a213c200881d1f62056c88c8c8f00fe112423f9113221a47b429680630bce149c1614c8f81a231d240ec401103a21fa2cacee921220bcc7fa903303620344644906906963ba47fa9033036203447ad804521220bcc0ec80df011a01ac64d92d507be213c0c68595025e055c7d845958aa6141c2ca911b03ee16aa644c2c9192d20467fa8ee902d238d4408815f1eb5233e64c840a902306d406f803d019e054c0b68fb12232077c408876f013d22ae65c810290234d243c292f7191e01fa3efc03d019e32523b6c1b501be00f40678c688e530144060821f05de1db406c87df1fe63abc10b82c5053a1f349a4881105de3fcc75782170e5203640db804511551f7e3ef88cf1dbe00f40d8827b01b201f463ac761126f4d0c04f48cf85de085c49b803d119d24de13d8a531d2231d449b47df8fbe38a46448275195132263ef8edf036238a40fd8163039a3224654d2d120c5322611a82cd05c2270a635c14d1d211f7e10b80d905de1f7c13a8c6b195232c464482c5036232ae14e92b30ee6028a654c2ef042e09d4635800303b203646558ca9196531ae4678cb48fbf085c3ef8cad18d632c66cf8dd1008a05346dc4c6b82c631ac0228c88995b1f7c10b82ef119e367c644c1571d451f7e10b80d905de1f7c6558163042e3224748804d24c63c1a655c0e103b203646cf8ca9858a06c414e840b073e096a635c0d919123a423efc21705de233c6cf81631d221f7c65948cf81b206c4455c2c519291db610f82ef00a21db47f98eaf1fb6085c16280d3053a1f349a481691023378413d8779807a01f23b6c21f00a206ac76f902b02d238a413d80d30eda054c7d5476d807a01f43b0929301c2116c0af8f5088b706d4081421f9fd6087c84240518182024c3db8b8d00a242447fa90d11c6a) (q (ReplayFast.packedGroup 6 0x1ca43af85f325aa1cf409784010a0e116422bc74720990fbe0bf815d01aa410c0ae8009047a01441f7827704fe115a1f7c17f02ba08f402883ef224d0fde1fb872e87df054c0048f6701be00fc7e083ef0f3641ca1f7c009015e02c405983ef004601748ae84c5042e01ac24080830ebe4b5495d873d025e4cb420185070cfd0fbe0e484c5016602b415f84ab102217548ae415d82fe05746f087b71d5e0344638415d82fe08f402886b907de116c0ae8d9f01a237cc720814d0f0e37420aec16302ba1dca22dc3ef08b6390402c82fd07ce05349dc8dd11c0a057c3a682790e851d3607082fd07ce4ee47028217016202cc3a688cf0f1a0afc255829d1cb21f3402787b50fbd116e02c91d487df085c05983ef08b6249c6cf80d11be6330448c47438d4e39ba22dc45b0e861dce77b80d120791d0e22d81511dee1d0c6608fb888b70bf410b80b5016202cc1f3815702d20c9c3dd845b057e037c14e840b0f9a1f4c959839f25ee4d7c43987cf0ee603447518c630d42095c3458f188ee71dcc75f804501491f3e9618c6487df1edc6dc88a707de390405980b1114e37cc06f821708160e7c17e83e70f9e4ee46e88e05258632c2453ce4103d20fb40a98dd118f2330244bc2fd0f3307a406646b982fe39343cc87b71e020344821445b9e6e034474843ef9b7206bc6f9417f847a01440bf86b907de116c86d488f8986158222dc45b04fe21de35390f488b73fcc22d8f5110ee3b7c01e807d0ec24d0c04f81b102be40aa43bcf51029a3eac07081df07ce0bf49dc805920c6084c020936f18f61d7c3b0876506ae0f7c3d987b10fbe062c1cf83d103d2080c81547df835a1f7a22dcff301be00fc03e8761252621dc22d8ede90ef00fc03e876125263fcc06f8103007e0f9c17e8877035e3eac8158c7b03d232ca43bc1ad276a054c831902b042601049b781af0ec23d443d980590fbf02b415f823a8d7305fc7f980511c520fbc86d82fd07ce055c0b187b7064e3eac7a88edf02d20afc0ef8045036a40ac257c09d111e1dc2237c33506990fbe0bf90e484b71cec1fe417f847a014412d817f07de11bc75784af04fe1a9c80744af807a01f43af88771ff911be1f782fd08de09dc7f18ffd07ce4ee2237c3ef1ffa0bf417983e727723f8c9b7846f0ebe075c637446f85fa0bcc047806b26de1d7c4278c6f196e07dc80643ef85fa0bcc10b83ef03ae07640ef86b904ee11bc257903d1dee0fb419382bf18f21f7a257c3ef03ae0bf41f384af19860dac1ec44af87ce0fbc0ec81df0d7209dc23782fd064e0afc0a9821705e63a8c25787df036a3c8a237c46f191a40f235cc3ef03b2075c17e82f3042e229c35c8ebf007a01f43af92bb26d631941518357073e0f6a35cc8a7112e0fbc0eb82fd05e60fb435c48a787de323404982fd0542330a44bc3ef03be07640eb82fd05e60f9c637875f26de01f401e803f08de31ac751446f87ce0bf49dc8f9d02a6406a1f7c2f3042e0fbc237827f112e1a9c8a5489787ce0bf419382bf053a4acc3b9848b0edb1a9c78b446f87de1db42378c910ec24d0c77b903d007a32123b6c3ef08de0bf417983ed03d21ae6637875f192111be10b82f318e61db21f7c2fd191a0fbc3b287b108de09dc35c83dd07ce41bc81e935d276911be17983ef0ebe085c9b5829d057e0a8c1cf87650f624aec6328357112e40f4453846f1ec5229e02c80ad035a328244bc3ef0ebe21de179821726d61db614e82bf05fa0f9c19343ef85fa00249b7876d0d720fbc1f3906f23924ed23b6d36f05fa002403e8085000600fc3b6889720dd1db617e82f3042e023c03583e727720c9c79e82bf029a0a7443b8f9d0f9a4cbc2f992f727ce04bc228850708da41e235cc27f277216d6353907c82ff400c12d823d02fe09fc02884c58d4e45ba257c2771f3a0d2c7dc4457a0e645bc22ad3b50b220e86352872e82ff096c11e82f3042e014422a812b08ae0e84780803d00fa1d7c3b0936b26860a8c0bf809e8743358445382f3042e023c03584af25ba3d9c06f803f00fa1d7c3b092bb26d61cf49498c65265a0a8c2da86e9074205fc08284c50d721d6c1b0445780a208f412d845508ae3c0401e807d0ec24d0c3b68f670292410c642c1b1013d31ce179808f00d61f34997934926be4f9c03e8085265a010c01e84510be63c1c8eb8f0a88af014411e825b08aa449c17984af08ae410c237814d1ecd31a691f83e088df037c01f81af18d1115e049807105e6085c047806b03ce4b747b380df007e01f43af92bb109e1cf4996840108ae03348b082ff08de45c429584bd22d91db60da809e88ab3f043b6904308aa3c0401e81b1191e01f222ac76d18e6449c070845520e64ed42c893748edb31cc89380e108aa41cc6428f010eda0d2c7b34c8580121e6e9da81c9839231b222ac2f3042e023c035804126de1d7c96a92bb109e1cf4097932d0802141c22a867f8be61d1c8b044af857e0b7c64f907284b708f40288c8504b637843cd8c8900de0bf41798217011e01ac2578327057e0a743e6932f25ee4f9c33f8cb7201a07dc64d8fdb1e5a32ac1ab877c996f12f4350901099573cb47ed80cd07a2024c1db8eaf039a1b2c0db867111b932260ed8c718cfe3f6a257c3e71ff9096e1798217095e096c48ccdd11c821f3e0a68cb51b720e7c15187cf25be) (ReplayFast.packedGroup 6 0x3fba78bcf171f071cb49c44f179e52054c778c093012a3bc2463c92f1e4615fc3688f47128604ac049809706561b7c78b88c707760d843f487eb0fe221b43ff91a907c20c3c16382e511813c5e06180c507a23d1c049820f1e52053478b4f298126025475dcebb1e513c8e7c18f229e671b7c7cb4f23818600b40a38f7d13213aee7918f33036a3aea7d2c7f10fd13ca67948fd69f3b1fdc4724f839e8e250c497812b0dbe0cac7c188d49f2f0d849158f918eb622527c1c3bf030a0e9490d87f29eff0a441d24f7d813202547b3c4d50af53d8e01e807f27b2122a7adc20d1ea13d1e04980951eb605247a34f5b812602547a8c11903993d363ac84ec9e8f16440e94f3d8dde1c4a79bc36106520d3a64ecc9d10f533e667c84ea920b1b444824f2d8dde153439c87129e533ca40db8eaa9e4706bc0d88e8a9d8306d47604ef19fee3bc40da8f5e9e2f3c5c78ccef1036240da78bc0951fed3c56180822904d93c4e783822118c21bd417d832707da0cd41a7814907053c1e17d8e6c9def19d4774c67d10da22b46b94ec98cea0a4c441935307453abe11782310d9d3a8e3678231076d39b6110826c9b0b01ac109873c9b070fcc1934d7f896e10242fd84649afb038467b4d19a51e162468c4d7b812212d44274d7981a603646c64d7783de0ebc0d14d758ca60ada6b9c6e10e6535c617c82d91adf088c15a4d6d8c72467c86585fb232535ae8de86fe9ad30f041f14d6789ae14a420d86ce86cb01c41b24ca189aa32826b2c5b10bb9358e031852c9ac31b448d683c1274920fe41f856286cb01d429b435d86ba1ac41b24d5f85de0bc47a64d5d8abe12326adc65b091d355e0ef80e10315355617e83269aa70bf41ec4d51819e00f410781ad013d0d6e026835a9a9f025c18180cc9a9b19b49044d4b860e09aa6a4c0dd01c239f26a3c0f7237135163a0876099ef01a467b4d43858a085c9e74d4180c600e269fc5c31a7b1bd43674d3b85da0854160829c88bf12ec2fa845e9a7307b407881469a6f146c2364d3583b64be40994d3383de0ebc18183d09a630ebc62e4d2f878e0cf41d845998b321a0c398475d8eba46b2696c59101560752695d1b30e6134a612b909a9a4f27ec1e18b5c9a4b16bc2ec4d2387364e52690c6f10c9e347e39b87109a3313542bb4d1781d6068a687c32507fd343636092389a170c0c1ec4d0987760e9a682c41723dd340e327870e9a031aec3974cff8e6e1cba67ec64f123133ee36585ee99f320bc44d4cf58b0e133c27f48118ce62042679c7190e5d33c641588530bae1acc27545698b2e15a2677c67b0e6533b6267850299d7091c1a94ce9866e0d4a672c39706a9338e2c480ab0336074a66bc5890db216ec24c857519ae19aa66ec43d0a05336e09f86f70a71336637b838299af19ec2c98730999b220443386629997133427f4cc9866a0d42663c59324ad330e21e85ee99831bdc09f8382997f0ab41db4cb7915a1cd265ac5bb0cd532c62c484990ae932ae2c58ca1833615da64fc5bf0071224e41788932455327641684ec99371b649158c938db21d763ae888899231b649154c8f86060f5a646c73b0e5d32260928502990b16fc2de803890bb21744414c79899e15d2639c32101991ed62c087b498e34ec41f14c6f824e0d4a635c2ad0cd931962bf872e924f059c0e749198b7617aa482d3a50df9233e15683b0914f0ab443bc3370761209e11182b69023024404787ba8fbf4e8443547cfa74248aa3ddc5b10cc51ed626185668f370c0c1d7937c8f1b01ac40a9313251a1e1e98c800f04b91dde04884b7109d1dce2c4857a8edb103c8f6474d8bfe21844134743850e102423d872988be02e404046b983d6033233fd2d50ed518760db809c8b6b010c06b8287090202022b7c5c10cd51316021847508be02e403f445b88ea11e4887445783da03c40d144558ade3162205d1e5041d0fde1268339069d0fbe2078824870f068c95280f90ae908f69a1932f1925071e2e4890482ff185c30e86ce82bb024c0e940af88361064367405180a208f40bf80b3015e34e40ae8e2901aa033c8158edf070e071c25683f7041e07a487243879a720e1c3cd9062870f3d4401f8093042609dc87282fd03d22214876887708f617e4041929704b90576057817f02ba40ac06887b71dbd05763bb80af82fe02cc11e805102ba002406a80cf015e3f6c75783871e5a071c25683f7041e07a48014387870e024c01f900305fa0fb40f4888518de40243af808308ea12ac8034387801209dc13f8fe308aa403a057c17f02ba033c06a80b3047a01440578ebf193a0e1c13f876c870f3a4478081e907da0bf401f8c6f0ebe020c77b86a71e2e120c0b68f12815f05fc0ae80d5015e02c4059823d00a20fbc22b840b098a40f417e821707ce05349dc8f97203603841c3804106ae116c0d688ce898b0fb40f481c7041d115e004827704fe115c96e82df0b69102e1f7817f02ba0354821815f224d0fbe0bf815d01aa002411e805107de102c13b827f191a115e80d845520a9102e06a80af016202cc6468f37207a00fc06f82170d4e415422d81ad08160e7c65a8f9708ae1d7c262808288af085c03592d525761cf4097932d0802141c22c85f308ad116e17e83e70d4e4154262808308b61d7c7cb81f318dd131624084ab2091116e10b806b0106))) (q (ReplayFast.packedGroup 6 0x26d62fc89b5137949f673c84731cbd49ee2d886730bb149d62dc85ea936b18e431f89b4a4e31b2435e8534a23b447470d44f789ee329a45cc07300e201bc7068dc91c9238b410981db097617ec13a80d9117242d2902c58d194d4666046825ea1271ddc3af505da0ba09dc14086a72125417682e827b0d4e41aa8c8c47508f246148ce849f1e9e46627b8c0c700ea46442d486f322b93dae39d904c9eaf01940ed92769e9f102425980c70be616a42d385070aa64814232462d8d3a1cba314c62d0d7a18a27a1c58d19953cae2518e8e90471a9c351869900e649ac7a18f711eae035c13d882324de3daa411c0731e8617ec17b84bb00e23c7c06480c700ca009c01480910812208c329865b1e9e0adc15f92790e5e45340ef8591034a3caa937c4a1194d49ae351911aa4834904240847522854906898847b227148fe13d90fa8fc700ac00d87e2a1ef43d487b521da1860044232451da3ee01d48a0851d2439488e03a8073213e09fc86886a72285487606385a700ea01cc84f8589229a329c636869d228618b486891450bee240a86cd0d9058a43f27ecc08b007a027c3b7876b26924bdc427807d04aa04b20d5c1b703553ab67568fd9036a3af2756c1b7035e3ab2358c6b70d62145290dc58923fd33762c68cdca42b192437990eca4271b64398520d893219aa903c5710b4d481668a848ca407163c3d05201881212326bec1df1af947fe0638027239206928fbc0c700de1c6c2d38b9a9b17362c6c681b51bad362e0db81af1b1506ae04f81ab0209479617b82ef1c921a6c71651db9a8a01fa394c017000a1ca26fac5a91be9476603a806f0c7a114c73351c1808601fc21988070ec11b9e26086e6a363031c2d45171885220821c9c6f107263f8a8b7c4c109d5131620184c4a2db259429e89849ceb01d40378e750bf6398a8b0d36106394576063807500e216a48ae85a692fb201c218495d873625f403791611c8a25f48b0807100ea14dc8a791411f7a11e4287895ca2c3031c03a80710b52169c377915d89aa14d28a6c71b2451451e0378e5092fb15348a3870d018e01cc2d490a5228e25f406385a90e1a01d434c91410bf6455a4bed1470e1a031c2a7854d0b5200ac00d864d0c9e25ac4be89b5088a10ac89b51478736451c063854d0b5203248a683d922554536063854d0b5245347f186ed12ca26942298984a29b01d48a051478192031c039807106fe1bc41c28fe3067a0f5a89dc3e1223f2004459511d84ea38e288dc4a90e5d44666f2827d1bd1444e13f82872039443e16c8326a20f3d746d8827f1e7d43de039806f1c1a422c1409058a1eb09ec13b9066a1e7091c67d834ca1db01d403990db8b7218aa868c07500de38fc13d90fca18b199c3348624a1870bbc3c650b585de228a3a7c74f04b942b60ef9240a1331b243668232a10b100c238845ca0fb084c83cc2f704b941de011802b006200dc8d58500a0e740d413d9026995f0c1c657506f81be06d40c6506985e2034c98c5063a4ba09aa411c48f0d162134411505ba39202b282ac06903c64e7a20fc41f0d9d414e14e87d310e61a2a7d8cfb10d15413638e872ea0931334821c6f70d9d40f621590338b62175a815c38d24a140960f48d4e99e310ac678501b893212c2808c33b022a0d4a807c0ab05c9403633b83c104720c5416b47ad8132025c3d65009a276392423a9144a00f383484e8475213d400e42d87c705113ff633e85fe9feb4204850865b21513fce12b90a69fd71bb47f1c7390e213f867d582918522250a7edc65b2131262604c80970d7a19c2148c291131226ca796c5eb0d960d324c8c2cd1db526264c883971e5a26227adc099012a162c2bc444983b211224c8c507072e03140618f5b0b4a0f6c895859713213dfe017826a9eb7141c39c839711c2248c38885890132024c018801d0c9e111425849238186026404a86bf0b5215f2165c6cd069d0a46497839712463d6c14888e111aa26443688093012e02542c1818506560ef47f78ea905963dfa78ccea905923f82148cf19191a248c7ad857f06561b7c1de86d10132025c46a89790b1226442618185052226b410f8671134616b433b91c285230cac1de8675052121be437882f905e13aa7adc093012a3d6a7ebd2d102f13f060fd81749e6321b444587029e4f3cc479381b11d113e767ce87269187024c04b88c29f73024c04a858f024e074a7d8c84d273d3d1e3e7887a9e7b030c04c80951efa16a42bc429185260a42794c5b10bb13c6606280c301320f6c0434ef1898613b2470c099012a161c267857a91833ca406280c31e8e23041ed88e099a704ac1b048e1805a030c0a38cd31e5a238404980951de23fdc0a48f1899a70e7466988e09e5323047a38943005a030c0a380c507a224bc7948cd307362382302c6050d9d3ca679188e1077e0cac04c80951e521fdc1d28185133613543b94f29812a22cc794899b030a3fda794c099012a13542be859324893c8e2a68f178e6e3cf2669c153029a3ca2148c097012a0ea4669829091bb220442b85d6918f219c32f48c3848e0b9a42ec85d0cbd23067918f471286231c78b88c30dbe0cac368857f0132025c7d588c1077a3b2446e821f0cde236433d8677115322a43994fab8126025c19282e49d930ef47644f17918e3c8c06180c507b63c5a7cbc1850526) (q (ReplayFast.packedGroup 6 0x3eda411c15f0e1611d423d81670012208c7b748b980e23ed40b38f1e8e1722e40af816700de29643858423043601c44c685131b5211ec4118f24931b01bc52c821b0e1622e4211815f131a11ec411898d097201cc0388f4b1e4a127c25581e31f023a5c0488409007a033c6958d7f1f121a847ae827b05de3d5c0b68f3a9a57033c04880731e9603240328029101e4c4c68993432632123c24582f30ca60afc15b8f52931b01bc25c80c700e601c403280271b5236bc4c684a9093e12ac0f18db91b0e10246958dbf0bf222644078d13091a154c2af8dab034a36c60b681d49a5701bc0398daf00ca1a643538dc11b6235fc9899068931b022c0488d87094e36e24bfc07300ea3d1417782f71eb21a6c7bd48fb852646a2479c07500e21b2435e85388e1701d445c815f0436164c03884a9093e059c7908f7303c612d438584f30aea152c4c2859713191c2e0378075170a059c2558e8f011612a4397807500e23c840398f4500de36dc032870b0d5215447ac85071f6d22e603a807300de1d5425488b91c7e488c3978ca70e6e1a748a1890b0c5234aa45cc8f3095201bc0af821b11f636cc037849f1c8212ac4bf8e470fc6058434c86a71c0222e46f5497f881201bc0388dc903c601cc70684b90eaa031c03280270bf222644078d13091a154c2af8ddb034a31b40de8e2d1af209f486148fb843612e4255849f00e601c4032847b11f6452c7df90a71df602440f18513019e25fc7db910292ff01cc85380711f7e127c8a580650d42456417b800d1afd23ee47987e30d4e43dc47d48f380de057c10d807500e601c427c8db31ec23c747a0847b1eca1a9c2a588f31ea90e76360853882bf385c0af839d095201d4037897392e638fc23f913092e711e42388e3c873b057c70b807500de390c89f84a908ea44d20afce170436164c1b2807100de12a42c6859102be25fc4b98173073a477a4bfc07500de36ec7ba84751ed9057e70b872b0e5a45348ff84a1095a1634254821b0b260d94038806f02be0e6c4b98dbd130a144c6e984751f8d25ce8b6897f12e536f603a807300e201bc0328e631f9642fc8278f0d2316402c0f180d5096a03846de4e17a16e086c70b8e6b1ee239727dbc0d704f60bbc4278cf70ebe000c03e4e5d8b260d947db807300e2397423d9121219623cc7e74e5d8b260d947db807500e601c40328f75222a3f2c85f907b01ae078c13d82ef093e12ac8c58f0d012212d493c82cd1cb93ede4c2847900ea01cc038850d1f5e49fc7d14e6b9c2e01d485b821b0b260d9403980711cd644fc7dd90a3220223ce289827b11e539ae03a821b0b260d94039807108f23edc84f90d10a1a23ca70bd0b70436164c1b28e1722fa01d4038806f22fd385e03a807300e201bc0328e371cc6374c70b84b903c646c473984730bf209f472d849f095639ac6d0889901a6430a8d8c06f171e329a8c2c47708fa395a8bfcdcf0a1a26128bec50b130942de28e8c6ca0f741ec8be848322fd41ee23f84812325417623a847b08f246127c3c21711453dde179932c9ee30024653497f8a8214f44bf4ef1859a122c9ec807c9cbb0d2c83d4d6d99261c02695c6391205234673384711cb918b613a90b48bc301bc28e8b40852b0a5456e451d80e601bc0158a730017002c5c644f78b023bc210dc21b12ba26bc28e862d0a7613dc4d284530c721b6c4c286fd111620ac2f084750a76152c4bb84f10b0a046446845e18c5a086c0b3895d135e13dc4d286390c5a14ec36d86fd111246cc28e807300de38342fd873089ef18b429d851d12ba26bc10d807500e600ac00d8d6d0c6213dc27c8551088a1bcc2f0862f0cf6499227bc21b0a3a18b46b68d2b23ee01bc7b88e3d0c92267c21584f712ed3dc610d81670c5935b6695895d00de35b40b38e759c8e11cc71e4d6d935e01bc0b384f91c8e3dc42a84d2b92ba01d4015801b1a56059c92084f90aa248542224d2b8056006c69584f90c921112695c47500e623ec0b3909d0d4e48fa316cf770c5917f64ae89af0bfa17ec37e8d2b111118b628e895d135e01cc03789770a8618b470b8d6d1cb611cc2158e731cea267a6b6c95d135e25dc2a1806f0c5a39c428e802b00361114039806f1c2e127c7358d6d1ceb1a643248e75134935b6039806f1c2e39cc7a785f9134918b64ae89af12ee150c28e91f700ea01cc23d845b1f0e46444d284a90c5a35b27c3c7e300e63e1a22dc47b08ea01cc8c290b70d4e49fc22d4f718c7246c228ec95d135e086c7bb89770a863dc40b3851d0aa13dc64ae89af00ea01bc731913f20ba464c7b8863913494176039834b1f0f417447d4f778242086e10d8f7700de01d46db80731e8a1a9c93f8f589eef01d47bb80c71ef225744d786390c7e26944cf92150b51086e0378a5900e6086c23a847b250a3dbc7a58f87093e12a47c08f4f134a17ec3168f88a50b086c23a806f14b2208a93fc27b11f536f60d88fd8843725746de806f00e636bc4d7821b1b7e17e48d8c63f134a48544cf421b80de36f46d9850700de01cc6d7807500e21a646af8dc11b5a17ec0b689a50de618bc36485348433086c10c87508eb31d6437e4dbd80de46c46de4d5f80e201bc6d481db00e636bc03a8db700ca1a9c34c8db11b82357c06c84bb0bf600342328011002a33da006c813262647e498c800d025d) (ReplayFast.packedGroup 6 0x1d9c976875f10364aec064807500de00a434c86a7201243ec25d85fb05e209ec18e932d0d160afc6ba90d68437057c03a807300de2e1410d850907e6427c3bb92410d32488c353914521fa0bc406b87e50ece4bb418f83dd10f91dde10d815f00ea0fcc039909f0a1200fc06380270eee450c13f84a909563bd4067807d0ec24d0c04f81ad036a477c7fd873b209a068a3bbc21b07e6057c01f850900ea01bc5c280c71b721a6477a92230d4e4514067807d21fa0bc43b0876726864bb418f83dd1aa10fce284821b00ea0fcc45b8ccf0eee44542418d43222d1dde66788b70a12057c10d807500de2e1445e8db900ea1dda45ec0c700ea01cc6a18d9d117a120c86087e50ec24d0c8b383e91aa122f6063807500e642fc45e87e507d21d849a18d509b3b3c3c2418f0c9a8701d40378b8524d51f8e3f184e1020d333e0b68508994b0b3404e48b78a12086c03a88b702da41ea45bc509043622dc1f4807502da22f423f915a917b01d48b148b780ea01bc5c2887d9046329a1f9c3f3104601d40378b8518d9208e0638591041d1dde255907a8a13086c0af80750a1240ec41190310eee01d40378b8510fa414425683a08eef01d401f8ebd019e22dc45e876f013a0afc0648776917b01d475e80cf00e6408c01f934900fa09fc3539050916f01d475e81ad1d5a410401380c703460e7c064807507ce35dc81493ff00e601d4811821705e6033c65293ce9047057c03a850900e6408c10d80c7004e1f94177875f26d6410441181ad116e3af47568d77034640a41cf8d42916f057c10d850900ea208c0d6807320461f943b392ed05de09ec06b801b199e02b243ec4810956411a411c07500e23e5406e807310fa408a3bbc397064d142628481db00e201d40ec8f8f0436057c038807500e63e8c06a803f00de2e143b18fcd090209fc7e1807d09561d84750934319751d8e65386a32435142610d815f01aa00fc0638075004e208c28487630b1a16442c484a9034a3ab445b88cb0eee12042128d9d0ede32ec78786a71dce09ec45e4d9d81aa00fc03a807100ca4d2403e87e50fc23f343538fae8fc34bdc06e877d04a61d123bbc0c9018e01d40388f051f86401465d87e122b51d8e06a803f00ea01bc5c280650e5e329c636869d0ec6120413f807d0ebe1d849a18cbb1dce3c4478282ef093e1ddc7854763807e3c3c88b8cbb27b21f92284c4ab094612b406a803f00ea01bc5c280650e5e329c636869d0a120bdc3b1848104fe45ec849807c8ec70bdc06a807500ca463488b87770ec5208e10d807500de2e140af807310463b4c25584ad2166329c24090c09047035401f85948f2b06dc9418cba8a1346042409196843701bc03a80711b9e057c71f8823043637c40ed80dd025e1e54976878f00de01d46f885091b7601140268d9d0956395a6ddd34300de01d40388dcf01ba01cc7098065197636742558e57094636ec7308e27080a36b26ddc01b015a0afc039807500de384c6dd82db1c0638cc13a82ef01b20c7265dc1b7197536ee00d8db785ba02b2284d293268601bc03a80711b9e37c406e81ad1b06367425585091cad36b604782170e81360e0228cbb81a2027a10dc07500de086c0b68e6287eb1bdc1c4421b87ea150c29d821b0b260d948b643f580de01d4038853b01fa031c0138dad197636741fa8ddf034a06fc0b943f580de01d407e8dad197636745c28d831b6e12b439783f523bd36de03780710a7603f40b94d8380de01d40388dcf01ba077c097878f25264ae465d8d9d035a04140c6804d1cae129c730855f1cca031c2d34cbb80de01d40388dcf01ba360c6ef81df197636aa6c1c04500de01d40388dcf01ba03240638027034a46e40d681050f021e1496a876f025e392c05881db075e02746f88e27057e0b146c18e329b5b14ec67a89769b5701140da8104937b1e143ce4595836e165247fc045035703440d548238a0e01bc03a80711b9e38fc5c288231cc623fc38692050aa123fe03780751c7e01c46e788231cc6141c733839b0aa226f447f4da98bd2357e364850291ff242c31f863911fe240c695c43d131926f603a806f1cce01cc709864523b209f44de8e3312ff1a8431448238a1a1c2e2a0821b92ba26ba0afc07500de086c0af870b104634ac4bf81671b6d25fe0378dab1abe01bc239897e9abf01c4037816d02ce36a46d685131abd34ae411870b043601d4039807100de01943aa8e3f1c1a372471e84b91cea078c28984030d321a9c8048e2d0bf6119440b8d2b1b2e36e62568ca69b6b1a5c3974dab82ce36d2695c08b05de034c3bf498380ea01cc379862a91770bbc45d48758b26031c03a807100de00ac01386c50d761c6c5388a7324c214e42898875130525fe0b38dbe91770bcc70f482382be01d403988231176427c0b38f449177208c0af88bb12fe01d40b681671e6929662c8850292ff208c0af80751ec2058481d48bb94b2010c24088230e16057c10d807500ca03540ee897f2482488c34c807d228a1d7c25e82f71176213a4bfc1dd01aa01d403281671ef225fc34c86a71ef63d6425e827b00fa1d7c6bd884f1ee6022c7954a5990461c2c0af80752262059c7b4498d8b7217a245cc2ef04bd208e23a821b09721c2c0af807500e601bc03288b903c6144c4119241213a1a64353900921f617ec06b827b243a)))) (q (q (ReplayFast.packedGroup 6 0x139469882b51bc20e7c0d78d5689cb0afc16e861d1b3d11a60ed80d919ed086610d8409096602843b380a50012147405d816d02be01bc23484b10ec61cb42c885890b1a013423991ff1b16232c272842b11ae1e0c10c854d12ba144c466421983b6232c36a8009014a14ec0af80dd00e601bc032855111be141c90a8703025e236c444878f0db64d0c3a08cbb043236423c1c06f1b1601cc0328de51bd237dc6eb8d7905de1c340ef845a8ec701cc03780651c2237bc0968d9a88d312cc06e8469096601bc25687830fc6076c3f2878701b21d8c71c47e5994e01cc0378e3905de386a3f1c06f0ec637da3c3c4090966031c037806519ee0c7428385131a2612342a985a50ec639da3c1c0c9018e01cc03784731c2237bc718872f0bf2076c06c827d05de0fac65988a088d303f4039806f00ca006c3c184ad08e6073c7088def1c6202b40ed80d904fa0bbc2344783895a031c039806f194e38e46fb8de31c36124c06c82ef035e229473b47678192031c9b380868a3b01bc01580910a3a29cc5c6451d8a3a024403784ad0946396439784730d4639ba28ec091011601bc6cd8a431b3e11cc2508ca71b490c763c7831d27cd116e06e8cf7109e141c3c08782863b113c09740bb843600240af80a101760292129c3e707b102ee28e816d00ea01cc03786a70d421aa4314927d216e45348ff8591095a362c46d85f50bf6386a004c0a5014205b410d847508f6094c05d84ab209600246dc40bb84a6086c23d847502be00fc05280a102da037403980bb204e408475a845b019e404c353901d05023bc205dc253043611ec23a80a5014205b405d831d0d4e412a18ec00904ab12a463640bb84a60294050816d0436057c12a80bb019e035c75b40bb893e05b418e847b007e03740328eb7206a02ec22d9016863b11ec01f80dd0fca09ec177875f0ec21d9c94992ed063a1e1c7618ebf0fc602442048d851d651e1e15f80dd0fca1d84949934308f600fc0328027005202ec04f82c5035a06d43c387e31fbe4114698902c8f0f406480a8d771fa50956129821b08f611d40af80a5014205b406e904b205e1c343f2827b0ebe4b54411890a84a7086c23d847502be00fc06e806501aa076c12984a9095a128443e825512ee3b9488681b709663f62129c21b08f611d40af800900ca1e1c12a825318da12ac653911084a7019412a847b08ea22f44bb82531dc925de0ed80d501ba1a9c3508f09231206dc25d8fd8917b019412a80d508f600fc00480dd117a1e3c8fc934325261d9465d936f18da3bbc3f18ec4917b019412a847b01ba031c3bb887f0a0e112c227812d0b523c6c3538eec8f0f086c23d847502be076c06a803f00e61e1c7b885951db122de04580911da921f6039806521723b4434c86a7011632ec85d908f0ed612ec178884e8f0f002403984ab194e42e23c1c783020917f62a9848c84ab076c06a80dd0fca09ec177875f26924b5495d887f08a6113c3c34253836e022c06a803f01ba01942fe807d1156076c06a803f01ba1df443f825504a6112c22788208f0713842a845fd836e00fc06e87828177022c10980bb26de112c6a2445b819e00fc00d80290bce1f8c1268785057e1dbc24540bb842609dc04580cf26de1d7c96a92bb1b0a04bc22680bb04b90d960db81af1d61029610d80a508f2002422d84a9194e086c1b280a508f211ec03990cb232217f44d243658b26144c1b2898490471ddc6b640a58436057c07e80a50a1e09444c247e187c609663ff93a10e01094603a80710a6e3d0c2c9895d12ee150c4d740a582be03f4038806f02e602841cb815f043601bc06e80c9018e083c41181ad04a2368402282590a0e1f843c79343014a027c15f80d3064e38da3f0c06f0192031c0988cb31c9d0966037821b018e083c41182511b4206b412c85a91ce109660af804501ba086c455877684a301bc5c784ab194e396c2398e728143086c037825904a239d43aa8db91b2e49bc10d806f04a23904259809102be096471e804d080639d40388dc901ba01cc706875500ca02848f286a70ec638b46ed80d303be4f9a12cc15f00de01c41288dc901ba01cc7068755043612ac6cb8045093e12a472084b3081202843c7825903c639146538c6d1c8e3d3c71685f904fa240a050c08b00e601bc70680c900ca00a468993430e8236b424782131c42194c70082b7057e0b6405080d31c590966128806f02be01c46e4821b01ba031c09785070a2616a4722412d808a022c06e81db197603443b7876b25ee1d14427825902590fce97b812e84a3086c03a847b04a2033c1f9924109563bea1f9c25101ae033c03787550d4e36e4771425182be0fcc10d847500ea01cc1289241213a1f9435390fa84a301bc3aa926b043611ec128849f2295094610d847b07e6057c03990a70fca440c9b7907100e23efc06e803f00fa01bc3aa8065012212cc20482510f1e44b443e903f0efa076c3f08255263121f61f6882318d909460388fbf00e6429c06480650e8236b4129825121c21d2c16c81db064e40fc1f6912c87e7086c23d815f007e032403a807300e20194014875f0ec2200c9a183f32482429c7df80dd093e12ac8a58efb0966102424780a11b5a194c15f82b721c10fce1f9806f0eaa49aa40dd1572292196c86f477783c61426289812e87e7086c23a8073213a) (q (ReplayFast.packedGroup 6 0x47143da4dc18462088c2f54dbd857a00dc9474dbb8a862fe26d6c6c90d7a14ba6d5c3831b4f07b407881a49b47108c2f74da191161bfa46bc6d911ae21aa6cfc42309dd366e32585b91b352636325898c9b3b0f3c1c14d9b8dda18926c6c039068a362e26c86ce9b1304e429c4d838b2e309a6bcc597225535de3398bcc9aeb1d3c0bc4d658052032415e4d578b6619f43324d518856483a6a2c0c90071219e43388b10e65350e63891ac8493110412485ee9a6b21b4693c88b0e01343e0348d3499cf1b648df495b8012256a670c22906020af266fc1e5041d335633e8b9499a31b647a34ccf8e3a416a3aec6e50eb91d0e2598742895f034425748bb890622ea18ec0d90639029606880a4997b444c8394cbb8c763fca659c27d1979145e36e85168ecf024c3b34caf81be36aa652d05d20f53286339903c98ef162480d4c5f83d616a230ec0450c3915a62648568913301b444c49778b1625da62dc1f1240d08660f882189737011465d4b8d8e76343a491c6ef12452e163398d6494e307cc65748df83ee31da43ac58b19411df60f5820e8bc301a43be448b819e122a102c08d0e321c6c0488ce12412337c0478cd527c633441028ce70d861aec46f431b8e361c740d480350e324a9494781ef010d00ae38e80290e32032415e8027018e4984971807100de29c44cc80e100ea2e14015871b251e2e3425985e100e62a8c1778875173616ac28381df010e4d1c9a6831b07b526d608c902a88ab07c422a49a58602316a4c2c5fb0e5125de0cd857892bb066c2bb86cd076d242e18280cc91bf17ec31789a691b7023404884bf099e159c4c748d7a7421bfa466c22104d5232e31b82390cee349245ec2fb04e122ee23f84792172475c86048b9844209ba43ec6cd07091e4e19b83b28e9f1e4c0bd47298e521d3a411c1f70b4d1f9669383bb077e282a3f1c3bb077e28323cad14b22b2196c87045178a7e130428b436586ca3b047ee47878dee1bd43a347838dea16e4312476780de0f923b1c22304991d0626785768e1707c468b462d8d9e31fc28ec5c5007113961db83da889718348f7425f8452317a128c0f90ae646e210dc737031f0e6c388418b8b8e125c335415f855a0b8a050d3f3031d017602e80ac80cb17ec83c400980e201bc0af821b001229c403280a108f211d423d8fc724d63f3a050c07100de03f46e98251130a142c385406580e201bc00480a1043601940c5816d1b89062e23a818b00e205b42548f92831711ec038806f14e205b46538f9880cb002410d815f01fa07ec0c5803f08ea11ec12f845b00ca01c40378a7100ea01cc3978ca70d3a3a947d38fd10c5206dc2fd88da80cb01c40378a7100e60194396858923fe12a42508fa11f923a7c7c68fc50d4e022c25988b91f59097e256847508f601c40378a710956329c7e4418b82be0024038806f089636240db8045011601cc6e381fb14e2086c07e80c900ca00a465d876b07be200c22d84e50e5a12a42c484a11b9a47fc6e8840308e6370c259848f1baa037c0ec825f0316194c35388bb073e0af2272c06f00e201cc6e38a7100ea1cbc653869d1baa18a42fc88da88b716440ea444b8012086c037807114e212ac2568dcd194e11cc6ea431d836e329212ac58d0a0506ae0df81a4825b04bc3c79293020d02ee2c084c309d5029602285948037084c3164009814a057c050821b001202ec225876702da1394015801b088a153c2a5812d03560374063806f00ca12ac6cf8d8d012212cc204825503b6365406c82ef08d2116c18e41ab80e601bc2558d90825b006c015844509c20374039806f008a04b40d58de4825b026c063806f00ca04b46f984090e821d8c6f48d790a3a078c6fa476380ea01cc03786a70d4237dc31489b48e830bbc17b8de90d4237e2272c4e50ece05b4254843d18da011406e807300de1d043ca8de48e83011404d80dd00de01940968de91be635e417784b3081214740f181df1bae37b44ae85510a0e1d0440784651afe17e46fc86991bed1d060378065004e4d0c6d6809f1bce06b46bb451d80ca04b4022809b011603740378027063a4d0c6d68ded013e379c0d68d771b1504b6022808b01ba076c068812d197513963b3816d01ba031c039806f00ca12ac6cf8d8d1b220244259840903b609546ca80d905de11a418e850708b7144c6898da3091a154c2d2444f8d1a18a2225c49f017504b63b7934325ee0c7409780bf089604b210cc571034902ee00480a5014205b40af80dd043601cc03780650176147410c874103b6128c2278e111c62366c17780d9036e360c9a1831c889f128c0ed80dd00de0194201804d08e6113c2c9895d08b602fc05a84bb063a4d0c65d8da50d32369a22dc4a300de116c2728da488b7076c039806f00ca06dc068812d08b6386c70582f10d323872227c04d080601cc03780650ec6144c2278da3025a38623b1c1db01ba01cc037812f0f1e4d0c65d8d911b2a368c17784b908d11d060378def08e637dc272c02b14e649ba10cc21b014a002428e80bb014205b40af821909ca12cc0378ded00de38bc039806f1c1e037406382ef08d2141c28985a9228d13960378e4c8433086c05280090a3a02ec050816d02be0374064807300de019401482191be6385472c8e3503b6100c02680d905de0c7495c93430e8236b41098e291c0a) (ReplayFast.packedGroup 6 0xdc1264317a4860c5c0938353110e066c61b82350b1e312c2d89009135e30ac77186e30d6214ec2828423266e1772358d2430f422f4c18b812706a6221c0cd9243046a05f461b8c4b201226bc422872518561b8c2648ee30b1e16c458686d30aaa2ab444d83150d7e1b24268925510aa20d44388f29170a232c3588631084631242238f1d0c56029c0c449af824e0d4c11a858f0b6226bc26685030846018c2ee885123663c4462486f30c59211618b858f024e490c6258b0d20123b8c42287a117a5158e35b85629e0b19cc11c8fdc879716c433983ca9beb37d42ec4ec183363b0443a40299e76066c4438ed1076e097c0144ec18b42342a71bc4cf1e09375e3398fd8913708d438e85030846018c5c2824d10a247c48d986d70e69211636983c1113621ec42288550ac62e1425f8ec08797190471b4317862e490c2aa8c448053066c1db823107660f2c01443178f42490c62585b1161a402480286d317a60f047d68f5d186e3d5c43688ad1e220c5c4da8b52862f0f0443688ad0fd226c437292451b92470c2cc91cd1bae166c342832d065e0c5418b90b519ee0d727d6d243161a2f4c1e083372012066c1db828d155a08e418a8fad07c13ad626b85c31d69402e26b8d3ea01319dc3398b10a00b490c60a4ff390061daa7a6cf4d0e053f4e11c8fd30e053f7e19b8f249fbb19047ec4af98cee19cc57c4fd98dfa3f4e8de8f289f8b214c4158f291f8a13b2425c1a71096167a41fc6e30992165c41f87349fa3048c7e6c0a708b5045e2c5819b092a045a7e5c31515213f261a28ed09f8f164467f4e1b8e6e1bc41c78e1a9f8b03f49d7462d832e025438e8337024e18b4281486790ce16c432f4117822e3c82751c71d1d463b42782c19b19563c142d44fc3a3e640ca08bc117014e074a463c8810b62231a7ddc14d1f5f054c0e74fad8ffa1f541694fa3806e137a7d0c0af0e8d379e3698de69f2b169c2994f938612418a7c7c19b1f1d226e33a889a8aab15540cd83371f1f221c792c11906a53c2e8db922a9b3f160426183530bde03f46cf4df989ae472a4a9cbd1123f0e5c9ca48d789ae1b3a2aac5550f431cec7334555a4861e8448f8c1515ea304c6058bb317b61b447c9867507821924608855511ad247e921891f18962f4458586d91b761f3e1e087cf15561ffc7ac491fa486247c5f78c371e4a19247858c32923f160436a8e671f2a1b647c785810daa254c48f8965078219d46fc4f95961a2f4c4d7867507822f7c441864923663c446244f9392b62f7a7c7c6a317bd3c960048bdf866e3c940cb8f791e762f7c2f485eb0872472a7c6d293101d3e061c792509ef720f42b14f798246092c1a94f75872a1c527b9c25f06d20ec2685c3b71a160eca7b8c6e117d1249e0b689269edf08843154f6d861209aa7b4c2150e8a1f349e74f1b84463c6a2f6c5b90bd93d860be86491e4b3d8444385ea9a7b16e469e4a95952a18e431d8a8097bf16fc2de8f24952b2f7c3228a949ec31b2c2df8ed09ebb160461b4f59862a0f827abcc37098630527aacb370a862cca7a9c58117853c160618f049e9f02540128f349e8f3c841d84029805208cc15780cc9da73d3c7a38ed29e9f301c60a854117b53d1e29f854317c93d168f686289e7702540178ed09da72fec29e8c2a8f4310f43d04de18da23d1a3d0c58f1bc2133c3d048f3818e169c4794de18b1e3b4c0938de10a053cd61d983b5012e3c82795c095012e0ed2792cf210072065c7684f2186860d1401c415d812a057278fc6df0dba2c8a78ed28f09613c6e17c82b69e2319f46b94ed38b1e1c742588ca70bd217c436486cb1da6221a786d13b0e6515862b0859717753c2e33e863907a9155631c87011a6a22248d985551cad3c268f6862a9e0b032c0fb92189de305f42b34ec58e3a3b12776c315278d3b9e37a85c50d9d3b9602c80ac9dc7165c6154ed5986e160c51f4ed38382140a768c3b707660c0c15b4ec5867a4122761c6cb07613b0621185029d7f108c6504ebda37a1bf246bc63911ae384275bc5b90c9217a275ac6f30d9d38d63398e349d670cf41e683b09d63036400d4ead8b0e133c752c06300be140a750c31523993a7e6078af511962a4273ac67d1c224a2c6b94d6b9816160c51447578eae1bfa650c6731ad640ca42cc67710d920be2158ca1105e2162517c585145d39c61e08d428b9f173c8e14e6b8b0230d2517c581145d399e38e91c89ccb21543ff4e5d80c6111272bc67d0dc21cc271cc4c319f138de11c91be91370f0444d4e358cea2b8a431c863102938ce3fc888894b716bc36d8a5a993f17c42f58441193d38c637a83848fa315343e84d038dde1cdc6814cf98daa33e2714c6f7027e14ca70dc64d0e21386631f8ca09bdf1b6c6f7495d8b16257220fc41d083d385e29f8c249c2316cc33e865c9c0b0cf41e383b29c070c3c1714df98a863d1a6fad1bd0e0537ce2dc86490bd537c626e81a10aed37be31986fe9bdb1c7419e8d3e9bd30ec40f781a49bcf16c43398de5a3e617626f0c41d251d377e376862e955f191431c8aae9baf1b8c2cb933a9913163421f8c889bab15046144971801225c24a5c0091295374e01a928e9b7b032c6de4dd18606373e0f783d69b9b135c01c47bb8ce61eea6e4c6e50e65371e10380cc9b4316cc36d8d071b4137163fa87b49b87))) (q (q (ReplayFast.packedGroup 6 0x17bc5bf8197038a1cbc34b866d051a3cc44b88e709e6300a411a809301361c0c44587d511da39c60c591ca91db21d4476894b1bf30f048344b7f81920cdc3c98b7f199f07a44da8d0a96ff12ac06480290b7617bc19b8f79199e25c45bf4d89a0ba37e2667c4ab019200a42dd85ef066e18c47bc8703112a20044798b7f96fe1a5c6674b7f84863de40498b578b22062c82581ce91e721d4476894b0fb30f047ac47438e6a49145ab455d9c86440413d90a287531fc4683855d07490e7626f80ef069d0b5e09f901919b20646183826c819343dc25580c9032214ec76987d909aa12ac75b809323de44542f486bd24e214bc8ae8139239506460c880c921ee42ec25587d90b16024c04d823500b60b5c8e590470222066426e8e71069d0b5e16b894a8323032485d84ab0b7617bc24c9116819343dc85d84ab1d6e024c06488f300b6164412190f50bd21b0c39786a90d3a47bc25181910a763b4c1ce83a88323437c36586c90486016c3db80931b12252c8e581110322169c1d4855122ea44248bb91631c9e457c2fa804301ae1d0c8b5419183222dfc0e74d898d961b2412182bb00b608d43db809301360b5c8e581111b1206fc07881910b4e0ea48684d898222362407d42d790ea0024476831505ad39c67d780fa9b13435c0f3830c96ff079c07d4a758a7614dc76948f389561f662f785618d963c921d4c6bd0d923624479439da4e207d42d342d58da23cc2064d0f7217612ac75b809301361c642dd85ef0bd208d402d8631222e122468285910486472434b866d051a0ad462e80c90196411c8e585a70fb22f4c088834f0e022d8c44587d50fe21fbc57083bd05aa1c841d4817d1f760e7407d84bf0ac22f0a1d4c3bd07521adc2b38bc28fb304441a786310f6e1f640fd81bf02da3eec29b89b51da629d48b9916322be393c23a903494eb1c0444a880110862b44738821d14bd210e1dd83e28fb3044404d81cf02fa448483c8b9115ae2dfc53a83c10f6a0c5442187d905a141e61dd8b0d20f22ab2890c70111161fc46848ad107821c0444a88011eb229ba88bc5bb196a19c4111905aa22b1c6c2c58ca6a2270eec4725111866a410a886c3bd11c9442e24d8cb4a1ef12ac2de85e921eb1edc2c88ca709461d549b48086861b033418689b51171437e4da83d2a1af04640e750d18aa205ca85dd0bb0d96430e1238f249cc711cc73148f391e600e285dc4ab1881044e80e8113032e03ec0aa81cea16f472c82390b6a1731bd482086cea16f04441a742d785ae32445fd42d7a16e222c44a87d510020b5c33a83e1175942de1de83c116b542ce01f807ea12710e4823508f81ba076c67b507b881e411a83ccf5924920e9a839c2bb20b632d27eccfd91c0243d482c5069862a0b4282ec6f71b15416e338868f056941462f586cb0b7a16fc1a9904b822200e2824cf25208f0ce419d803899a31b446685041867e410281ec697207a1cba822d04502e204f48dc439d821604e426c839d01f5411609c81709b431b446d0502d89aa3cea7ecd02d1fb141061a080389ca7442c729827b216123b600488eca07b497c0434f0b8db23c2a81acee317e53ede0358fb687430e842f5503187761cd49e283a6a05f10ec08d8b9fa0220d4c19c8038973b2e7c33e8b9ca05b0a0413a8e0ca0530eec6a15023824e0d52810ce47220609ec853501d8b1e46ac01c811309fd406e0ea81d3040e46e21fac8230b4e168c0fa83f4a0331bdc92c501782320d5280ac6cd0701404e66d8550a00b2f4c5d98543174d2d5e3708b569fbb301c2cb8c0a9fb3422c87a8e2c832b162c0ca857a915f1fac4574fad81da03bc36743178db20c5a7c7c58f1b6213fa7bdc1e907ad325664a908b04fe38b27abc59109613cee2c585749e530cac773c25724213b0612b90b09c2f2ab412b8c48992b09f41438e0c9883091c2f74c09879232524d1c6d909cf1b4c65084e71a69267e4cf85430a7e2faa4cfcbe10a8230224a9c42b1f85244e379862690eb00244894663851a1224331465d8b62197241ac6310c6618fc3208f09151118b637a86268aab3dec44143178dc61b945a14117a23e1cca014c55524860c5c6228029022e097c91a8c2484bf15045fa41178052254c18b8555133e268c9218c45181e385c2c08c31033613543b98117106900a619b83170aaa254c12f8029186215fc621899f248631140938353110e1b64915888923663c446208875184a13343798c890c5921d68d986d90b2e1cd212fc337062e15544a98c0f0b0230c40cd83b704be3b441189243188a1b64621922b111246cc78887351882164c655897710ea1afc62991ba92a70cdc4a94ea18b1e13fa4a9c3170aaa310c583867524863114368891f179a2a9c358c3c11d4100a601486b0862f0cdc18b47cf8b022d1228ec6f30d9e0db62e1851c862f0c5c36c836d1d822c2c4a981270b1e1f3c29d8ccb1baa2fe271bcee700711ac6267819b0d6238da1b6c91f1d822c2c33b8c13062e1b4c5e883c11e5214fc614939506da2aac73586411a693ca65858bd10782304c6688f8f1cd53c760cd83b29d8316c433983170db204641a98235237e3a8e31f8c938c822a121b6c71d0336135476083b31da20edc1b68eae935f165c649489b8dbe0f2a422c4370a0520d60cd84d500521ac644383b31d463b041b6834c8bbb) (ReplayFast.packedGroup 6 0x1a43a5504983b242b2452c08d11490036034800ca05f076c798501d8f7a1d9403e800504b935f60468d7c90b31b4c42c4f958da621b27bcc17d246d3d562e191ec9e9f051c19d834e98e331c437f4dbb9b76304a739c093013212c2731c095013215ea72dcca51cb6398c7394f3782860e12770d04120b932b604a8097018603146568f4e92c33c8401c810b032e13644b04e398b7a10ec2f44d658b0238e26a2c0c51a892a8695c87608743130c277411383ee0f5a064cf21022500ae7aa8b52801303240048ee1048e0ba42c88aa107420b9c6b2914700553b8600482471fbd370664781e903de0742089c58f2356044c01c4db18b7e09042f54d699b820af2015c59118da00ac9cc8086999f07948dc4bdf868246e2550c94b0be21a94826499183d207321d0c7190b760e824b8c039032e3cd24b0c13901f5252e17382e90bde0c842df85bb0579235e37b88d691e70b9c174832105791eb612590b6861b1e4c0f48d0a82e7088480c40098b22002429d81731d6e37cc3248063061a090c09384ff02ba1afc87691aa861b05cc75b8df300c616e432480090a76164406482431da61bcc4c1843902321eb4186815d17be23cc0cc91ca91e70464835820703a603e47ca430d83aa0744088830c8f5b37cc3d68f791dc2472a3fdc3351a7d05ce0b981c511e505ce0048591199e03243fd80090b22333c0649005152a1c0444a88011296071438088951002222c3f887190b76264421c81731f76210c1ea81fb0cf60744336817d154105ce19b8ee120c205ca3fdd005161a0f0408c89b503a607545a9817d03f61b946b487fd0ffe1fec3f887eb236623943a18dc90b2619ec4b08a751a0a32d40148b9c92c304ac0a98f36929700a48af81fb10863eea169c29305a524ae8388efb05924382471cb4111c6290a14ac28d02fa0e9a004c295199e1644064812703aa0024479c591024e05744798875019224ac0ea48f38a061b24479492b888640bc12190b702da4072479c8750a0617bc26991ca90eb10ec2688502801307ec4a5887512e200241e08d43136a24aa2b0c68d0cd90a562b089710b2203244b08029052a3adc6f986490b72092c861843924c62c348288b8f0e5e31b434e88f31e8a4f748738c4b05262e626c5c6f31b150a564b0856112e2164406482950962448465386c30d8e17bc6d8915c861b025401c429592c200a42b08971199e16440648b0d0872110414a90492186498c18690518aa236c48288f7d208d0c365c7872f18da1a74479834b02ba074c22d81e521be0c32828cdb1067641aa824c5eb20a21b2c04b91491b623b2a14ac441087200a42c885e7052a026482442958d4e0a524b0c56112e2164438c85bb12c226427bcc5bb1be6192434691170cda269488a49619ef216ec24f821f12c237048394f798b22032419b8ee11ef2424c75b8df30d1a090c8348cb4a1270cdc83080c90b223b8438c85bb02e610e44c85061812a025c1db4991994e17a20b9c3371ef216ec8e5803920a20acc0b9866c92b743344c8906091e7437488082c51df115862c8915b0ac2092c6678c91112a2004479895b0d960d242f4815d2125256e064859112b6456c6678db1023200a464888951002222c3f881d303aa05f40fd89b507a645d48b58d6914fa19145ad910d163d45ae648889510022b844218ad08ac315842f54295994e498c14a515f823207528aed2d1171d456e2c880c922b6329c96886c71b622e3a8adc5911e4a1b1c6535069813241a24adc5bb0b22032486985eb0bd2256c8acc49f222d256e648888b10561c643978ee112b61a7465a495b8b7617a421185eb0132104424c895b2395434e2c88719194d41ae08c901aa0cb169c62d8eeb83ee0eca6d8c1191b624e52770c1970222074a765cecb21a63bac164906a9d973b2c16082cd1dc13b2e76582c520c92a861468d08852b2d0404382951541258634c8cb492b7256c00480bb12c1455e08c81d2a293031419351478d4e4486890913b8b7a10e42f4512181324a3c0cc91cb193d0666088819903a54456314891318a5410e26a90429e8b244c7a2511185f20bfc33651098e32472287bc2f9056943d612b8bc6a1af0cdc9ca50d180c617a254aca950a862fdc31d8a84a177032c19348e3a522238c1628adc999f1cec064903d199e1cbc39d820d2175430e11182baa17707440ea93772859333e1068ccea0f30cdc1a74ccf8f42162c39d80c9123e04641cb833b039a0ff40f791b8805700ac0e881d5012a333c075937700c2021c834c411007140f61cb90169f772dbc2a18b789f2b03c47ca4faf9522095c6084f3181ba04ba738c32505d10326064873b0b221cbc363891e9b130c0c15e42958e324a1c14a4ccf806e00cc94e8b7f94e6021a064c093095603244b2c58f024e140c36484d109a617bc476d1cb038b00244b241738d2e40f4539872e819303240e28337218605ca0e2c337037e333c3c941738956032438e80290b7617bc1218e7116fe3b4c29d83371ef21edc04988ed12e22d5c08c8173027a04e46858039038a1cbc34b818a91db12ac06480290b7617bc73886310e02222c3ea88ec96af362488848ed848608d401485bb066e3de4049809b1cce1a5c336818b051a23b48e5819716ad39c62f480ab0b7600a25bfc0c9066e430c31880c90e3a12ac04980290b76)) (q (ReplayFast.packedGroup 6 0xb141648dfe8147045c97280990126025c04a938109ca270479588c11292392c6ee8e231b3239347178dcb052e0a4c14c80d30145139608b92e5018a18c427286950e6e1aaa272c0c50b721bb431588cd24e90dc674085d51d19045e9c08116847b20dc1eb4117822e0dc411e89bf07731bc46fe423d906e045c1b889070c6217e411e8637121a09ce37891c4847b0314061802f13720e4c1eb826d1c1d045e1b889071c1217e408b823d137620dc06280c307b624e211ec099012e19ba08bc9350dca0314017827300da030c04c80930112025c04a867b0d2a194c4b680510d9612cc2728d930772255c4a38dc90776045c6cc8ddd1c4622cc0d881d901a20bcc10b880127ce08f47ac88a29c13031401782730186025c04a8e090d2a25b436584e51c1d3826062802f04e6026470a8097136e38742fa866f137525b604c80970ce124e606280970ca61a544b68938936f382432d8e1c92db388c32d8e54927302647264371818a030c04b809512720dc436086f509c90dc649c80c50186025c04a863106e21b2c27291c513650dc649c80c5005e18c431583710c6218ac49c896d1a3e26ca101c1b1040524e648389391c2643842f98099012a39346ee89b71b96226472850e1812e02541da88c0936f02640188b7f018602544db489983be038428990e11131384e3768dfd8c62471249cce3b071a03140618025012a18c449c890d1efe18a433d8d9312b237243c98e0f1166252413e88012799364e7958fe0906f025c04a88369267364c6fe82cd1c3d241e4838933136525b606280c3012e02541b484e4926718c4376821a920f241c97a89330c6e18d4477493392da0314017890104da384c12b838f12654bd64dc8637121926de24985890b4d25b63188d1f018a00bc4c486f10d2a09cc73485f71c25241e48389b70c8625b2979c6c10699357e2c6843d1abe330a978ca010b0a2de2977c03509b6488e3b992230ae93af675e9032a53f18fc94f42db85b60bf41db81ef01994bae5c4858314014ba6508858317854b9e79a82a91e8d3cd601c81a11e694b9604b8099043d045e08b8842a58347d483c805f25814b8e16d9322a5c30c2c33652db81ba078c09751e78ae2479a96cd361063d20e606e813089974ac441c40b98172451a00cc4cb00314b5e177825ca5a74d0c5cd52cf8ebe01f246ec5af11b93f0e3398fc2a59b1b7c63852c98a86303a963c6910d5519fe026867e9bab2fe46ea8c4aa58b1b941df88a8a587170433652c1855a0acc12652bfa3ee22f435552bd871e3482929d25305c5380e1dd91a907c20a3470152b5860e49b4135822b06994ace11c927aa55f146c62952ad860e418a385c7730e1615d2169c3bd05a54a9e367862f24ba4a9a954c2a9076d4a9e183837186e209aa951c235237d447619c834ca12f091c93a506d8b1a10f427e4ee19dc200e282fc49912ed3e4636f863b20be3e443804eeb83e23baa82fc2572125381e82f911d1c0d417e82f827b04ee41b282fd05f0502425a208cb7f0822021a94fce190a863af2945c06109f93f5619583a28ac317042b04ea9a5163f54754423b8f721ecc11d529d81d603bc2bb52918d1a15ba485c09712154a2e0db8ea8a51344942fc909aa02b1afc80a498589762612943c3050579466e9c591a8a31f163428250c98daa161443650c783ea16aa85ed0bd218e46342fd919aa17b463c85e85f52191463e2fc85f7231d3e262fc85fb1f113ce68f68f2f8046475275cce931e5e06c479c4ea99d7206bc754528588e213a450d4fd5836a3f527bfcf7f01994a0e13d8ed8a4ff0d2c1ff527d850e0212932c27b203949860368451109d497e070812ea4b33abc15a525583de0ebc1c341098f0a0422114c2290c1e09b2924c5530349490630486ce93330c6c4cc523f807a01fa91bc4890ae9488e0f881a29d4f023c0468ea6a43b27cc4e882571475486e9da82db04650c06114830104d5486620b8746a42b0624903c3350716017c1a740178022005c451436380d201ac1b152058c6618028ffc4990ee547de1848270a3e7302443b8d1107f5479609f8178a3bf04841aa516181ae458404051d9a08e00e4086834ea38b0e3c68f51c38b86119c3154f4d898214fc7a64173871a0cd40b982d68e631b6c33e8730a37b1c6c2c58cfea3770f0c1f151b78d9a1b04299505b8bd2127c82d51b18b82189a458c861116146462888360a3170e2c9285181877e21b28bfc38b08dd45f6031906885af0e3416b48c78da6231a835c53f20d632428bdc55f1fc945de15882a5005120360f2880ca2eb07940d140a3881212cc036809103be1dfc9f38263265e4d0c24693cf030a028a8b9c1e9255945b60e081a4a2d700fc06f81af01aa0634550807ea2bf078c2868f30a2bb12e4842499580de26528adc097060203328a3c4b308121172890c0df03b20632118c2b9056a08c4335511783be04ba1f8c3f10e5d19fe201847109d210c22f0cb9b0cfe1782886c5bb0cd91d062c387408c07095c30150ed81ae0202873c5c118d5438640991f9025d437e36683b2a1bb44bc2fd9124a16f130428a50ad86521d42849c32b06bd41ce39d83250d5541ae445882b22dd414634f82e8863b011418e41998b1606626b5c0ab1ead1976339865c945f28bc6b550338ce640ca3b3c1f70ecd1876068861c8e97) (ReplayFast.packedGroup 6 0x39f4142c1ef1d150a067398d951c6605d2008c281019609ac01091d500210a061c68e888023032c0088e4b04e100460088e7b03e63a2a008c2851d2e183c74c86151d1e12ec6c3828100223b32140cd87019609ac18082211d020a047438c971b0e3a241408dfb1d0d004674785131d3217cc0eb835702661e5c40b846308ca01ec00880150e960bd46d78e8a850b361c06582851d023a2471988cc9d9b3a5475cc1f71d15118e28984629d530d5c739c0cb1bee09aa687c00d1a1e023c0088e8508ca17cc78a4e51819640ac466484f80ce0bdc2fb85b591460f964278005259d0a7e03a8025019a353c175830705fa3a147418e87042e0f9412e80d70f8221cc14f865b0b6a3a42726c1f3028d36be6d78e849c973a24719c3691d15137e03983750d9e31fc07a91ab09bd117e746840308bd388e185844b006203321f2c0250bee0f9474c4e1f811e085c664c01b199242d270ece99097612f47478e950a363a4c961851b1e86315434188159b76312a3dec3e711bd1ece28388151d1e000c70985f30c173cbc8e8400380de1ee43de87b323f204bc0018d491d16025496881ef1a9e3a040668e8505fa182c7434e13a0fa382e9688e80902b141c17b85fb102a35fe6bf879f18ba3a4240ac813102a47e4946812f00260972704ca531d15381e9688e8104ea09e47438e018d4e3a5a4cac61523dd0dae03780cc82a72654700836b02a63a22700c15b1d11265609f8c7d1d160dcc1bd8dff1d1e12ec4ca830b1d3137fe05791ec86d705ec1b58e8a9bfb4a5c0424d4198fe3502114c2eb05da0bbc1788e851d0608a474c4dfb87ce3a2a6fbc22104560d4a6eece851d023a1c17082c10506295a4cac4b9132a3a526e5c3071d15218e1b78e8888bf17d4746837108e6117c43186469b7f0bd48294daf860236961b48e889b33023c7c348a183ae07740ed8e951cf6147c2d4400184c2228495d8001259d36560b48e889b2309d4664c27b19923a026c7ce931af305bc7444d3188ea3172007c0d903ba003a68fc06f103a0094659c6991d2d26562598e910132265262ec49f1d190ae62b89208801f17dc13e82ef18ba023c046800f1d0a39f4659825d075e0c0c15f87c1057221cc329868a98bb0bbc03588a3273e49e41088217109a0afc742868b1a62317432983ab1da116d603a85f704fa353c74282171eee32cc95d82c10ebe3a0424f8e8d0b6a33269688d86997b0c2c7454ca982ae056c6c384791d2532560ab8e888f3f17ec20184bb08c9182e10a879e8c0b182c30249dd9bde38cc4ee49f99d523c9a294c5210a321b3a292c5250a5249724eec5af240926fe09e81769377051437b853293733c5478382e69303067c3c949698dda1a348d8496799ee00344b1c01508b9255e4ab9071214e09dc723495792ae09fc13c8e0092af41641428e0c928f22f4180856092770edc0f783b0920f241c49d8d9504fa364249dc27f050e3b32483ceef25063692473cc9520411c3e38c87370e5e239c483870e927307c42b692a4924732f488c8df6920f16241c849018b4e3cf406647f5a20e1fd46df827b1e9523be07b81a28feb1fd413e8dae89eb381c48084f511de381c48084f51bfd24067038283050a09e470548ef84fa37ea475d1110d1e1aaa473c6ef0d7e47ac2d481f123fd23261e183bb13f106e60dc900c917f1b8c7b8469f8de249a22acc3c1078627721c8c54d0b4500961c88025106e23244754391872222fc01288ef0d3e1564464c64512cd15661de839f0b9603140618099012e0254483867505260f5c8728ff10ab2157c99c48bf91de248c012864511de230c48a4391804a3eac1c888e70c8a24521c8cfab11de20dc14889b50722172c34f8097012a232448388bf1f2e23aa464c837004a191448088c91275240647792e512dd2326012864505263eac41b8291136a0e4434f8097012a3fbc0c288c891df009448086410c7e23ba480c025120219144b449358232057247cc38d19911a7e012869f12c6191447c4933898214fc27649239186239a484d1ad243e46a21b2c3651d71235646a858512f1241e48492e5120123d62c6843d1ce523067d5906100521b2c4b648998a9604847a1482d8b8247ba012c02513651a7e2c48f3c804b009401891ef004a00c431886ed23da153434f47f584fe0a1c79f469f87361c522d5c7f50acd0ee636086cb0c49028e049809705c9009605189b307720e6c01280c3018a3dfc34f8099005a025431887d70e6e1c4437789891246051c2d58695105a09fc8528f9f21423f9484f90a90bea2262416c0c30b5603141ec88f91af223d23ebc6ed1a3d1a7e318839309c913d613f8287050a415a11ec0c5018608f208bc0cf1ec5028e0628097005e045c97280a309ea09b42ea83b9138226fc4a488c312520a4c34a869f0bee17d4841469fa1e217e484445d5812e025465444f5822e028c3188783120e0c3c2ea92e5018a025c04a8eb71be61a7c211823511820c9c1c98e0507160cd44e0892912920d3c33a829305a603f456e87d70e5e34f4416857f09ea12fc2778980920f175446192e5012e4af441b89c1121a252449482931c3e0c544ac838b1c4117569318eb68147028c2ea88c19186045a2eac0c5064e139641b8fe087a3436477a40a3814620dc06280c31fc20f4214bc933052e363c1608d94852f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a3c0c185fb0976118c0a18e870036361c3d98e8a84a700cc09ace8b060e369413540858c8e361c14f85f3026a0d5c0328e7b030600d4013802d18fa1d4c7418e8b1d12094c05881e303b6077c74a8e7f1cfa0fa407b80f91a66225c7428e87042e09ec12e92bb0ebe02148f6889f0a361f2c74b4253826a1d4c7418e891d16191c6c38613053e17cc1ab818300061ecc1f282531d0d0f960328e7b0c8e361c14f85f30306036c01a850904f640748fc83e48f670bf41818e871d0a142413d8d988ea704d41ab80331b9609aa323c01f23a9184e745829f006a009c0168003019a353c1858e1d23d90f96097850723d90dbe013802d1c110a7e01a91ee826b007c09a91d51b0d04d60a18e87006a47b426c850723de019473d80db053e146c74a81e3026a47e428485f300ca39ec0c18c7d24ca3a0c170862101ee3a6473e84bd1af90a7e0a18e870a1200d48f785f323da060c749829f23f21d949328e830c2a3a5c241927c853f019473d80db0a0e04c20a1c28508c503d61ab826e80cb118c03280f1997a3a62032c46300ca0a14743406581ea03cc01a803318fa019474180f11d1e0b843a3814304dd03c60328e830a1232546c384bb006603cc07a829f1d1203c473e8647011a060c019836f04de17cc6548752853f31f41438e971d120dbc1378613248101966c885090c8e118c0788e7d011a060c01a829f1d2a12f40328d8700363a3c1f285f323dd0f962848d991d0a0c0c745401b8a1217ec00d8e0a80cb191c03580f11cfa02340c1939f251a1ecc74783e500c91f2e2418e928f6700d409c91ec853f00d414f84bb104a3a3a14fc06b0a12191c23180f11cfa023407a80f3030600d49cf928d1d160c0c7428217192a01946c3829f1d1d191e23180f11cfa03d40798183006a009c01680b1017a07840ec8e951cfe3a2c40e8d95112e0c1c74c8d871d0e3a0c13d829f1d1e261423c84751d263a3428f849f0ee6431a14fc00318fa0a7c2958e970c0e1d1a30bc27f1c0111de94785890aed118e013802d08bf000c06642e18c36188c3674183800600b41758182858309ec876428585fa3a2a140c2ff019900466c780811d1e0a1474b8477050200447438e971d1e3a6493192d11d020a0c22f428180de000c74b8025019a3a3c39f82ff1d063e24314828115110a1603782851d0e4e047044285a4c64b440408e8f00de000c746840308e20b047488099019a3a241148d951cfe03641878e8102ae39ec0ed850f08c612ec74c8309060a3a0c74282e104ea0a12231c00d08b90b060408e8f1d1a11c41148d951cfe036404884b31d12055c73d81db0a1e259a142c2c11499020679791ef01023a0c30a8e97004a01bc001926325a2456c39f85ed06e23772040d1ed0a56001474c80119a3e3a2a002cd951cfe39ec0ed8e070f65000e0088e83000a361c0408e9700060a0613c8e0a8007000c74380051b0e004474182850502384c3508e988503020474b80051b0e00447418f2f05010a160028d871b1e1f040408e97000a361c0088e8324c64754142802305010a160028d8725a221940408e971d1a0dc423e8646850317cc2fc91d11d1d000e0088e8305de020474b827d000a361c0eb926323aa4b44746837100463a0410985f1150e11cc23e8e8f1d2647b40ac91d10a0e39ec2f9800304b902060028d871b2a39fc0088e830d4e3a1c17780d91d723a5404084630501020625c80811d1d0a060028d8700223a0c03581d7034e47e464a8e7b1d9a0a041428d48850300146c381d7025e14346c7400580223a0c03581d7000a3a5c74581e903e607bc0fb8e7f1cf639f46a48e9501aa02341408e8f0102185c8fc887f0a0e1a9c3b68e871d1a0bbc13d874b808649da30bc0051d2e3a2c0fb8e9503de07a473f80d505023a3c0408e7d011a0044741806b03ae185c0d34081897a12d474c80811d21185e0088e8305de004a140ce8b03de39f404681f71d2a07cc73d80051d2e004474181d70972144c7db80128103105c22540138d4e3a1a002c00501aa1d2a002c0111d0609fc0028e8f08f63a2c1409299010900160408e9101220044741827f1d723a5400981d7018e030c63e884f1d32317474987cb26b24dbc03e8e8d1d0200ec002876d081e475c37985190be6185c36788a3216a3c841798e871ae23a123e5c0111d0601ac0eb875f0f9635ea63dc3bb233531760088e8304fe3ae474a8483010a1d7c96a8e8b03e607bc73d8e7d0a1a352488b47cb85de1a847434463811a118a040c41700223a0c13f8eb90c62032c63e8d0518a647f42f9849f1d1a010c24080810ebe4aec7bb8e850f96482468c84d5033e218e75782bc8f971704333862680270044741827f1d723a5425a8e910026120462e40138f963a6405a8eb91d2a12e474780130ebe02123e5c4bd1d99004e95d83df25aa02fc0088e8310c617cc7bb825d1d0a084400987cb1cf63a2c0f481f71cfe3a5443f84b50a0e314c74847cb83ae032c0f681f51cfa3a5425a8e91082e199c15e928f073e1f2a431d2d51d1607a40f981ef03ee39fc73d8d491d2a21fc25a850724323a42284c0d901ae39fc6ca8d868503075c0f981ef03ee39ec6a485091d29004600888631ce500461408e7b00221d2a140cd7905011d2e73f81e91d1500466c38011008239447404011802203547548c7b08c7) (q (ReplayFast.packedGroup 6 0xcc00f824c8ccf0efc6f04647855a0b9a30bc24b19d1184e33988c686d7048c1b545b5824633a2292c13b067a3672286c68d21cd142634780cc89f7411c1a94491887e0952231d20722fd0d4619a838d023a0d42230c12306a5117e19a838d198110061c6846e87d7170c233862487d300e4086902a87cb0cd41c6901886e30d9c13393dd082241746a0436f866a16e45ab8df286d7091467442f987860eec4ff42c18b0a287a151c0990d710a7e0f885a4850b0cf45ef42818d7e1b341c14261864a0fea001c073000509761798d9884a7133483642298a96332a0c3c43b088613ec5cf41838cf644320a9c3610a1a491209ac29306560ef41d140f58fb22a42078c3c110b1036e1568670814312643384085848a04a41a94071947e161460a4065807246ac21b8a5880af3d7460a40278e5a02b4258401b86161e6200bd3b50b2232349dc401181d645b2007c0d90021003639681d4800f07bc4c84005880a356a001c2211a81000600280011d1e01d40018cb3004a036a002c0011d1e00146c38057001e3a0c13d8509002e17cc8eb8e8d0086001c633881e800f000474780170be647bc200800d1d223a6400180751d16353c742865b000e123a00bc00d1d223a640008e8f000601d400b8e8b1a9e3a1432d800f1d06085c003805705de00146c3827b00363ddc3dc932f1a260a8c1cf84910aa6061c0324017801a3a44048801700ae003c74182ef0a1200347488091000a361c033800700023a3c13d85f323ae1d2c7464017800e015c0078e8305de00146c3827b0a12019c2da400d9d1600047478417000e01d40028d8700ae003c741827b0a12000c6a78e8523da34142f9849f1eee387c74692bb00861d7c160847f1d26148c9578e7b03c63a52003c0011d1e001c0068e99096e3414748400d800600047478075000e3a6425b8e911d16353c70e8c52800f001c74a8e8b00023a3c03a80851039001e74580011d1e01d400184bd096a3a646408e908003006c0018001017a003400b850702a6051a000c00f1d06009c02b82ef000a361c13d85090036000c39484791d260004003835700e239ec0a3851f02aa094c74a4071800200146c38057001e3a0c13d82ef004e142439484791d26076c0508e7e800f003c7418027000a361c02b827b05de098495d875f0f82205c00085090e5211e4749807d000e22842328e7f0a0e055473d81e318be3a52000c00f1d06009c02b82ef000a361c13d85090036000c00680170a0e051c1ab8000804f17ec07a4017801a01c400b84b3004e3a4200bc057001e3a0c17780051b0e09ec284801701e203d62fc8cb31d31009e0028d8700062c0c6988057001e3a0c17780051b0e09ec28489851d3232cc18285f91d0a3ddc3e092bb102e1d7c2308007058100362238057001e3a0c17780051b0e09ec28480031cf63a2407a85f3026a3a646598631004a003425c8e95004e3a2c40e85a902da49c44c1413580ae003c7418e7b05de142400184bb01e2141c28985a91d2903d602b800f1d060bbc0028d8704f6142403380f51d3217ec25d89a70b6903d602b800f1d0600146c3827b0a12000c65985f908f603d47428dfd1eed03d64b5890a810315b40d240579d0e015c700406f85f2443a02bc06f0be6015c0378025000617dc2fc8e991d1e0bfc442406f800a361c03780731d0609fc481806f00ea01cc318897e80df009400182850199015e0c18e8280274974136400d88f61ca2002c00d1d32001474b802500de000c06d400d800a3a5c00685f30bea182c747401185e24c62006c0051d2e003474792631d1a11cc6bc8e9325a20dc40088e950a163a240ab853717d217b45f3400d801a3a0c007cdf7026900360408e951d1612f40028e97004a365473f8003001e3a1c17e836a800b004c006863119663a6464a91d5004647b44ca8004801b08a4284863119663a6464a8e7b1b2a39fc0088e95097a076c74791d50a26008402b800d1d1a1e7c2018e8308ca17cc07a8d0e84a7077473f41839c9622f2002c0051d05050e2dd85ee81b732f406640bf881e112a050c16d1d1101968dc8e7c804f39fc6c380b5017a02fc013807300ca3a0c7438e891d16185c3de83572535009e04280030502009a042c031013200947488e970966112c7474065997a000c03980751d063a3c43c84b306ae3a2c7488c5b07b6352473e839f00c9009e7438e8b1cfe361c0138e83000632f463e85a9010a316c74884b31d1e1884292826c810b000c65e8d491cfa01941cf8da507b5009e65e800310f23a241ab8e8b11be0f6c1f5839f004e352473e8065817a16a441185070aa6028443f4027904615b4826401b810a3a3c00d8e7d004e12e42598e9518b63a42013c463004e094c74180851d1e32f474c85fb1d160bf41818e871d0a36447bb87c1102e35fa013c0271d2a0194284836f1d0d01960328e7b0a0e009c74a80db03b6317c73f40db84a63a0c0428e8f1d16118c17e830306163a1c7428e99011e085c2fd8cc8804f009c1298e82804f009c0a18e86804f019473d81e3010a3a3c289818301b6142412e8e9919ee00cc04780911d0a3a440138667250d097628480651cf6078c0428e8f0a26060c078c5fb1b22005a013c01b1cfa0ebc74540178f1a005c232401b805a006c013845e803703c41298e8300ca39ec0ef808d010a) (ReplayFast.packedGroup 6 0xebc40e866e9d870ab476180da9dc3016402d8ce89d9b048467441c7838a071a4aec36b12b9060e14681829d73048467a4cab808603548ed495d838a257465582a90ff53abe0e2812320953aa60e280ab1d2a0c842c88d2d101a074a316c2670c5931be1f691288aaf155c1a94a59824e31bc3668a589d4f049c63786cd09fd0fc61f8909a90cf19f44334ced8b0e33b274cc8010fb1241e49181b7120d155e36685028033155c00c4e978dbe39ca74ac0ab05d102c6058807e8b9f173c67c4e93866e3c72165c12705962962748c58520d5313e3398fc497ff48343648cb095670acc1db49f7899e3162477c9f71d2248b419d86cd11de048467283970b1a140c031803910ea0fda31ac6351566313c3218c02956718f431b8bfe8c6b2a345588635156527de748922d06761b34477812119ca09144fb4d31a5a234c40b843b98d961b0436386cd0c563e4c1dc4e9182420e5c928922f1fc136a603183f694e719ac338830524b1132618184c893ef211401c48ef867248b23edc43d0b1a36a239fc6372341188e2c785048c1716fc11085ea8ad72bf429f8af4810f021c298c05323a9021e0438501a5a20d521a8c65b21fd0b4e1a891d482d33b4c8a841639df606dc81f4087a5a2058c04386cd06a5055e3ed82d2810f021c9f1830106ce0b82043c16324c605bc28091d5003a1edc0ab81690c36188c310860b25a219b4173808718a6482453985310ad60b842c985a1057207541b3873f18aa23bc765836513da1d744eb48ef805627dc457c8af2489021e3db92d105ce188430d866d23aa0084955801f02de055c0b481630c46021c170836704d6032c8f6853311de07542c58e9091df0cdc1b3826b019623bc3b985a69d23073401491b898331b4c36a8c189d1f46ac2814e8d88063a3246bc8d71dc125f64be880e9d1b01b425d93149d1712843974e898dea320a743c10f0a01320e19a8c829d0b052c8154e838786379a740c71b0d9e1fee26e84db0071107620e87fa9cff14fc54c4e098786322a14ec21705e60a72550ccad1542382273ec5c9055619b273dc2ad05c939ce36893a89caf068426e80fa8c1718543054e51a3d2244a1d6c1ef075a23ba0fcc1f900360ffa725d1ad236a372271bd18921d6196c8c14e338a862bba70fc1dd03c63e6270ec06900d63e9a709c4d50a65382e02a83f68f930f4c7908d0a81a7011406982c50f91096e0f981e704b642ea3e4c0df036a1f220d4d07924a20f4a063c8ef0352031c2c48d5d208d382601f80d500f934566ad8d15228d381e156910c98a31b043658626961f4024587867518a1380615582329bfb37fc3174dfba0da1b246614df7851a0e9a634cc691e5137764728fa51e5137363698fc29b3b36744454a258db618ec37f49c9944a18ec4e44dcb854e19ba6dbc67318b936be14685608ac706142c185629b4b0a04183887c8ef3033c3bc4d9d905613da4eec6db13b935ce8d98d729b332ecc2c28a109b2b195c14e4d91981e19cc6094d8f81a611aa6c3cc491cae312a6bfc4d519be083c2d085769087210c6484d779aee2f4228ac6690d9d132636086c70d9a218a079c0f31c9906a607b81a8823f13242cb8514821f043c08f8038840707641014a1f8dc2287a6bdc1d922d535e60ed81329abb125497742d38cea0b4a6adc4b324010fae37983ea9a930b7492349698c9a25a2422c58d1089238e95b88e29a6b033c91f4d33864a0b8a698c2fd22e5347e37991c29a33142c8ae4cad835e4482039c07322b531e60188cac8f33161c63c41bd837a1e62687c08b1d4d33ee0f69280934719cc4d1486f8daa21ba3a1d2570e85219e339886699df046c7c74cad803a32b21d2c3bb0749332e38d9042955f18fc5574cc9881e10642814cbda0de26f4657429f8ae20a7a659c05f2495080e06882028387077c92f408183e203ac0e1808090fb1afc43e4ca98d7a1b2c3618fa092ff1ce44bf45dfa75e177a114c1210451180e31e8602993b190c37584530b5e095c30049f78d9e244c19489f6992f1bb46cd90db24ea0c244664c958e6e1f42640c2670465180e37584530c0531f61948d0698cf1b5464e4c5d8da234d2421d3b11085310621e8eb697bf18f412b90c0859b1c6c2678ead0585098639d82608477438c77e82c52209011e13a8213059a011c11d4b7f8de614d2573c6730cee2b9a5abc38d23b204749284a1f8b663ff24ffc08f26d927de127921093b30acc11949958c9e17aa009c383070a0c1c00949918afe33fa4c2c30110ee0edc18381ef07b1260e1c7846e92ff0e641a686c10e2525ae19a8b5692cf04640bd49538656341a485c4d51961240e35a835e91bf16b43568cef0cd9231e05086c923fd228e0e38670914319cc4a948798b7602840a18c7700b636da432c60f23ed158e92b88ad0fe21fbc2b183a4909f213c4ed83bb13b1213e1e083bd13ed20961e283c315c101d603a907a800b12dc002482381360b144ad4545806600dc64f844489970184296445d8972142c22e84cb0a8902d6407876108ba02d403f459f896a167a3e5c4b51ab91f060e88059039d1ef6061820e81df03bc6e647b9866a1fec71b47b3990a31023cfc0eb03491e6607581e50349061e123818719f60d4a3c6c4dd09b6472a3a9d04716fe1b3a3a5c671094e0b9a15ac037056a0aec182818a8e53))) (q (ReplayFast.packedGroup 6 0x99c5ab43f58b022e221bad2cb0ea9051675781d48253009429d8ba902521a44266833506ea05141fa858719ea332c5f2811506d90dd626689bb019904a65d4853b0c620fac01281291e8604541b6862d007104a60948f42828b188430c8b7f028a0dd466585a697cb4a2c27f4ba995262dd66498bf49527191431f854315252a2639686aa94b307dc0664a23867a0f1c6d58e0493ff0c549e648a58cf63c2a3dcc7fb0f7121c62c28a388ebb0cd4815838d113a0d32333c3c32191135e26b851c8ba7126c06d45cfa4f61736211823514b1158e1e08c5c86d70cdc1b58cbf032e31aa288c2351fbd0e960cd83371d2625740fb8d0a85e7054c5fd4217848a00e20a9c15311de2ccc0a9873b0006085c5108b7517ea2f6c179914d17dd0bce1df86d1098606147ce88e50fe64e8443885cd0e01085e59986df0006324444588890fe21f9c5108b6f06561d741df8f0b1e660d7c4728fd503022fd410b82c78ba62f6a10bc217097a078c36f86d10cce0e94339829d1b7e1f342d792f712a614440974153800621bc1638b3305e62dbc29d8bf51442054c2c985631d71054e195853b0dbe173c47287f30fee1fc43f588b31bde054c5f245cf82fa06143a08bee85e721bc6488b6f111622243f8900911ca28840c28bee858f000c43782c70a762ccc7dd8ed317ea28845ed858505e619cc5fc85cf0fee1fc44598cc68b9f3f54472828d02fa06144638bee85e71b448c093390b2637ba163c00310de2ccc36f922b1116222444a87f110561f9c4008c9b1e1612f45b7832b11ca3f54799836306be02340ef80e1042e0bcc16385cf1a8622941f081af036611a44998bda8b9f1b7c915888b0da228246cc8ba10cce21642e78d95274e070a163cc91112a200464d8f0b097a222c5ee8a23175243246a183e10cae0b1c0ff89fe8007000c544853b041a04641cb8ce5171a382c0bd4a8980062ccc5b7832b1e6604ac1068119072e33945c68e0b02e10e961de885880072ccc5448b6f174e1b7c5fa80030749210e5f788358b2e2f92001c53b0236188c211923309a2134c36686c90d8a1afc67a92350b1e3ee4753901b0006018c41a8d49094e32844518dd4874b0cac2c791ad1086222c0fd87f11ef20e92544cb3316de2fd480e8ba717b606b44528a891da5331e6638dee951306b4452811920422fe45448c931ad92a260d688a50a760cac36f86d10b2637bc3f88fd5051a15845448bf70b1616bc1d48bee95131fc41d2817d204a19dc5448aee9bdf0cac36f87e9111622b484983610e0237bc399824f025618c47f78bf6a04b1fc443683a50b0205f45f784991ecd408664989a2a03b0eec5d348a5865646b43ae88a51c953d460558f50a01346cc9a992450b2623940be87409f3b06142c18f9c9ffb0c0488a4e9b81563a6a12ec32b0db2392c8d68d431116222444a875d03ba1fc43f38801097a3f541af93cd01b20972452cd431116225425e8f330fe220044728fd507c20bd406c88a49fe319ec2c98bfe9e5f08347ae4ef18cf63cba5ecc5911de10b061608bd914353fbe33d8e508f8f1f1c50d4bd98b0a160c5ec46938d26033244fc0af113d3ea61c68fa897fb18ec5fe4fc59eee13fa75cceb917dd23e609088f89f53048492848c981f6124401c45038a06155c26984d1048a08fc01c486f919221bc5ad4f9ba3be0d3c122823f0d9a21147cc4e9b8b1e33d427f84d320353a3e74d8f9b05923ea2032c58f0156074c0cb815d06d633a411f8064868f0d1c6d44dfd8d921b346fe485b834a1e7c3948ce88f8f289c29f8a1c8e7f08e4465831510b61f1c39f41c5838a3a3a740c1c51d011fee0e287fa91af071446b4e87838a3a1a0fcc1c503f123be0e288ee99670714659410f838a043a3e4c1c50f912d5e0e28b56914707144514187838a061a1b7c1c506dd13ee0e284fa8f1b07143c647b3838a1eca1f4c1c507d10a8e0e282a28a8b07142a24371838a0dc2077c1c501dd0db60e2836c8a3b071428e4753838a1d4a3dcc1c50f7114260e285089c4707147114b03838a2c0a6a0c1c51a813f0e0e2917c8037071400d4065838a019216dc1c505b53e960e292e69f47071485c4f35838a3cd2642c1c5190924060e289009b1b07146c64f47838a3d1a406c1c510193e860e291f29f3307148ec4971838a25c24b0c1c512c1371e0e28dc6819307140644f97838a41a23d6c1c50f5925ae0e2896a981307146044f93838a411a5cfc1c5173d3e3e0e290409e4307147904c9f838a327a7c4c1c5204934460e28d108d73071435c4d4f838a353a44bc1c5112d31ce0e28c72903b071440e4a53838a294a3bdc1c50ef53e1e0e29216913b071444e4f7f838a473a066c1c5019900e60e280389eef07148d54f71838a46ba635c1c718d53d8e2ac8a09078a2b62437c3bb077e28222e9c5851441173e36e84c106563d8c2e785cd0ba621ba7b1c6dd0982241437e888b1056254c2e8916e99f333e43578de09ebb04646964b759f762dd279fc48925213bc60558d6b03a6122477842c18b020b02797c28d0cd9055e0ab927a9e4f02ac1734a898156074a0abc15710b521c619586df10e118ce320863315113c760198fa28d2f07142dd84990ce248341598efd0ff648a4220869719893bf60e291ff033e32c424c858912021424158866e9ddf07148ff8cb10932) (q (ReplayFast.packedGroup 6 0x3a40bc419d866e067257cc12106a52bde43b893b07b12bae3c9887715cf064c572d17701992b8e0cf8ad30af21b347754ad3833e15ea0cecc7305b224ea0a0c245023a33a207dc34509b205040ce80fa84130fec1fe82091f0d2b265698ac895bb360c619426b97ca09ac50949e995ba27a41e08a1495bb0f0c1e28ae4958b06847684ab783423f22551c3451cad0eb61d681ef1a2e0d3a54dc25b07fa07dc29c4123869a0d540918f9294bf297c1e083bb156d297e58983bd157129466b48b36949b0f0c525c3c113c927264e48ada948f291c56186731589291e33a867716a927265ae81351771224e5738e3517a921c67b78f708f8f07e4544463f95f22bdc33a8c1689bf21c460742c7933e2a42094c1290df61f1c16340038df600a40048002858f04a452384df0c7e2fbc5fb86db0c760b1c52689c911262a541e28cf4948f00943188633114b091c6d885eb0be21b2c2de8ceb00c2043401c44df8252137a449c129151618ec60047c7801218ca31fc1290c6512765eb867515c9019609380648823134c4764129825218c46958b750c7e04a43188d2a85af2b8c5ea813516c909765e6825d172509ae1e28ae282533844318909704d6384437d80130252104476941299c2209ac16b86fb001204a436c922b112a20043e38f630c8a12723e3ca910c8a2e847ac8aea85af09ac70880130df6104476980131c2209ac2088eb708461bec00487c70e4a3d8c322849d05ad1f1e0098e1104d6104436c8eb708461bec00487c72456191444582c71bde20ac8b78aed0cea2faa208cdf304863adc03180250b721bcc6df88a507a6104436784d91a811f1e0128e110df637cc1218eb7084600244cf87c7066e224c452c71d1be63adc03185b90de635923e3c6fb1c2200244cf8eb708461f1c449c6d9112622924cfc58513a1229667c916f14a219d454d47c78026297c531449d878a0f0c525426b9c2237cc75b802500261b4439d8a47093a09ac59792630f8e0e5c6048daa8f8f2bac5f08b6921862b7224ecc931c2109ae39d8e111be63adc01280130c6212746f0824304d62a8c3488827181221da24eca470e7638446f98eb70df6002400986d10c62090c135849d0a7e22943e3899f15462cc45768b6b0b0a19ec33a92c4914b18c40098e111be61cec121826b1d6e018c0128d1f072e3e6224ec631002638446f9873b048609ac75b849d114a2a8e3b68628893b18c40098e111be61cec121826b1d6e498c03185b9004a1bcc24e8d1f1b7e3a04476928f09b21b3c551800b04fa2d02523ca470c8a2a4256ec29306562b746328ec89ad316144f94a478c8a150c24e8e111d6e1bec931873b0aa22e3c88d426b96b24b1c135449d9c2237cc75b8063004a16e400986310de6291c6d8832520e61a4425588cd05ca347c6b4849d1b19291e7088df31d6e004c5238de18e3a1bcc03185b9004a090c6df8d6598fe3632523ce110e763adc2118013148e297e0128e110de637cc75b806308461bec00485b90026090c6df8e81145e2aac36f8a5f13863784533c67514a9270e1df83bd1385297e52489c714da19d41e28d64948f299c5238a5f0cea0ef46b2914d14c13846751863f17e92b4e1dd83c115a5382e14989089bdf0b1c6f04dd58d06212a6d5c73b1b560fea6dfc0250c620ee42338f929b570ff41058f869b2b2bd42c08afe83ab371c0ea4d81887a17a222bcf3b08ad350e3fd857499eb19d46f04cc79c22164c91b48e38b7a238a660ce7f1521324e3189096939b04ec1e7837e93972eec29f8bb2909f23bc2a84371804a18c46428d410bd10b5e83589cc826f1cec88d4129943619144e54013871a0094094884f087211047c7837105ae1bec5f785510026324c09b88ec992700947c78013192604344764013804a18c42f58c9f0d921b0c35e81370025324e968817698d7090c5ab4bfda0e6006c130484f86e204a431885e90d7a1b2c36186c9004a2ff46428137109d2ff60948631049617c25f7c0250c621f6e71c843d0fb617a4471c5bf021d0b5e09482d704a7152c12942d786e205cc1b880250252238c21c84411f1e18c42a282d691c704a431885f106e205ca26fc645071318e4554437182523adc6f980630872009437a86310b720dc4784826700723e3c37d843d1da615449688b8f1f5a3a0426f8375871a05da1b8c129004a3adc6f985b900c610e47c78371093e498c255896b11c60dd40054371827e1bd4660837107112f961e083c313cd2b2657183bd16c92abe33b887a825304a4319484f871a004a1f5c84f07d60efc1e28ac8950f00dc011824c8c672abc3198aaf17fa2a1a5eec1750a6205e25d4c4cf0b0e1c2a5bfc73b004a18c47c392c7019927f61e189fc9527125401c49bb9fba484a30cc3cd0c31189619e819f079e0eca30cc3cf01991416031806119d104a619a8129024248c2094c1290a0a19ec30c8f0a8a0b04a4312871b0b461412312c3350dea18c44dd82671526170c0578624952700945ab49bb866a1bd401286310c52189c05785c516ad141637d85510c321c6c4dd8d8089fb163428284ff09fa10dc08745058b1a13447bb810f087e1412540c5a903e215ea4ddc8430c7f191431f8aa68c4318a47aa86268c332a4c30c864117ce14fc5ee4619950614fc54043eb8786213a094c129114a18c41f5802507ca) (ReplayFast.packedGroup 6 0x1b4433980f11d2e0f0c6618cf513c1101e09484070aae1b7c37f88951002222c3f884df25e2375c32cc2351c05155e36f81290dfe222c2ab8a131ce6364461284c11726134e36f86d109a5155e36f86ff1112222c36886731d2e1f9467a87e2880f1b7c09486ff112a200441b8141080e1c942bf84df145e375c11a8ce924a6043415282a90072125457180cc880f050441b86df0252101c11a823f1bae309436f86ff111246cc92289af0b2630c42c487fb1be22a4c2ba44078dbe04a437f888b105633a407e84071ce619cc6c889331849101e36f86ff1112222c41586d1078628b4514929f19ea287212ec6cb06760ce42f78439088200e200cc6630cb21c940948187038a155c014825d0252061c0e2855700521b7c37f88890fce46cc36885b11d7a375c11a8f2506521d4427184070032464492246598252061c0e2855700521b7c32c8e730ce6097232cc0290dbe04a437f888911161b443918ab9159233d4566455782321b7c37f888b10d21fbc4158d2d1a8207ec81485571726091c7544557866e338c67585570b9b303c2c08c308aaf303c6128c3109822d948b744f390ea45ba269c9090cb2254a1b2c8110cba1eec17a8f68838b04841b288e311ea163421e824304960712221c675160d0d960948187024217344ed855706ca04a436f86ff112a20045838f59154d0d96090858d13b621142ab8443231e13fc21f86cd09a62be411f8039012a024c46c87bd06c9110e09089db0aae1b7c37f8121108a163444a880111161fc450483e1061e028c28184911f3610fc279815b08862324505c17d22262e4a504c121108a163441b922f066e0504281815b088613cc4648039034230944d78c308aaf1b7c3398ebd1bae3a5c21182350afe155a4edc6df14162f5a2e6c6df030e04a42e685cf159200a412ec6df02521bfc44a880116ea0974488c7d9160d173e7dc8121108a12449ca80651a5a05b474d449d9c82392432d8e2084bf097c6124443847e13ea0c3d1a50b9e1b7c09486fd1122222443088331762061c6cc844317762844739867513b62b6c56c8e9106b2108c75b849c88871b7c09491a50dfa2ec444888610886091c6f98bbf1ad229e2482c4230f65110e5d882470b9e1b7c09491a50dfa222c0c38d99111220cc4488861105637cc50484431d2221d6499842301fa17bc3658cea88872e845db8d6114ed061e0908875030e04a4221890490eb4ba421e8cec830f061c33a8911082310f4471884508220952221ca11030f061c4618247193e33ac43a84431f252ec609486df234a35dc37e888b10a636a45d18bbd1c322ec26d4c5cf1aee04a436f91a5179a366437e888911161b4467a8bb29aef1b7c2e78a15825204846d491a5142a35da6d4d2e919da108c6508bcc9aef04a46bb8904942b04845058bcc941b211401c4a0b8e4616c46508df5084608d42c6855693bb095c4ee4a09941228345058359142936861a182a91b1b0edc49d879e939710e47c94965a27623b460c45cf8b9e198e37d80088b9f173c09486df13961bf4445886910a61b445d98bbb179a35dc26085b1206649ec4a98423046a2d8c33180288b9f46944b281290dbe1bf44458853179a173c8194965887a25922e6cdd70b9a328216bc02916f1045647a8dfb20da10f408a918e8247048c16b4d6b8cea3f4a165c24711c5048e1658fb90876048a6b4c257143d35963ec89e49ac316cc12b84530c01357e13d90f885af408c0938da905950b1601482d6803346b44458869102204a436f8ebd1bae013c2d8867315720b1400c8b789abb3c445e349c996ea28ea14ccf1113d1039e3f889c8803346b444487e711161fc436f86d10656444c484829912a60d8c07380189a8319cc6a0435989821b7c1ac4d419bae16c475e8d1f846a108c3314acd9ac20b541dd8acc99870f0c1e089de86b316cc6d084530c020d6428b49d787860f044eb48e3998623d44718d5e993f40443d985ef0d960212248c6cd09210dae41b836a82a71bec0a9495d8776377231acf5b12b918ce3198634823f1b8c08f4545805e151260cd13b193d25967dc89648c5b171431644c98b1235721d5c6d118310dce1d584c881e70dcc079484589a2211243dc6d310f5345e38e8d8c85b7024c16d4c978c96325a411c30f1045151601085448b3f07742cf4b5f9e563cd2385c5890e1527f64fe8b0c830f230c0c347b391861eca56acf2b1f491eb67958f4682471eb409146639e4e198c6b549fd9c662bd24f5c9eb078a0ef450249eb95aa0efc4f547e38fc627f45af4ab995722b6c1de8b5c95730f041dd8aca93df27bc1e28ab8942320945084cf58b6233d267cca11077e2d8a5afc7e316bd33d626090ad189d324e56d83c51415319635f8dfc982f0f0c1dd8a04945b1c945164c01a30e465423a8e76920b241474b91a297df108c81944e38da216c465084e30ea12f6638d8f7d09aa1472524c6cd108a12424e3ce6b1825124619c810f09223e4a3e7c7cf166d0b160948e96822f0b1408b49c39386271c1e28a48945b28b41e18bee96cb108c5ec4a139426280c1e18b6497df2ef44998bb4959300a45644bd794720f0c5e64a1387760efc5094bd5851a426208ac11509a223b25bac67d1c9516762ce800e962705e45898e4c96ab30442c28a3a965f0efc7ce4a2d945624cc5164b1382f6)))) (q (q (ReplayFast.packedGroup 6 0x222c36884c11d2210a42e88d07065a1d146e4924523760f8425e859c84d7304c62189a913560f0c36f81290dfe225440088892366222c41589331b9249148dd83e105e212f40ff81fd0efe212c40b8873098613dc34584ef1a322772129c12918b9061e0a088370dbe000c09486ff0b1a048444c922f1d9a211411f8f77007213fc0ad8aa3185226bc61a411580061b7c09480f50dfe222c3f881190b2202ac69681d303f605f488981150e464b3208ac5cf182604546718b96822b092444587ef10a64e8409489c7186a130c5b28c4310f6177c1dd8337172d03d60018bd08033046412440038dbe000c09486ff111246cc44587f10032045412980f5030e0a641f582c515ea2794568826b0ccd0b1636f86ff11161fc433a88fb25e23a5a14cc6630229061e07a8019022a094c36f800302521bfc44a8801111620ac3f886fb0012061c12482471c063eec9788362830f094c36f86ff112a2004448886111161fc41238e031be62dec6b48a6a81eb045436f800302521bfc44a8801111246cc44587ef0032141c37d8009053203d419b8751030e39cc33a8921123a29544f283e10fc237249228313063207f432a86830cfa212c5848f610f6903d612986df025203d214cc6fb022a00242ab41c58f6e383208ac00300321b7c0948299038a04541f5889906b20b1473943598dbe1bfc44587f11112137c978832b222623ec271865d2599045600c80030532071436f81290dfe222c3f8811506b21b7c37d929f05e50d665c988fb160d045600c923500060a6436f81290dfe222c3f88114838b04a401481c5058b19cc22141c591320b140e28be509be3a5a0e2c6df0dfe222c333929f0ab23a5c0e2899f1e0a2792162c3370dbe1bfc445885319863a5c2bf84df145e49ec11a8ce9023a04345ec8e9f16a90a6616281290032000c14c86df0dfe225440088892366222c3f8885311320d9420383590ce62e4c135c26b23510d6636f86ff1116214c3f88895100222641b28358880f04a43f28d911ce50d9626f92f10cb249ea1acc6df0dfe222c3338e9705af0eec50042c58252006400182990dbe1bfc44a8801111246cc44587ef1056141c16282d70e461c843398a391342267455383e10fc2372492283130632077432a86831096130c3da81af09da150c5fa42d7858a050419b883711321c7436f81290dfe222c429866705ae3a5c26f8a2f24f6071426a8235139214740868ce885af2f5c36f86ff1116199c94f8a20858b22640948d9111321b7c37f8895100222248d9888b10d2141c16283c31d2e137c2c1881112ea2a441f087e11b924914189831903ba3752162c89914510a6636f86ff11161fc42c880ab01ce097c08c8a0b03a509ae32b8dc884bf02ac2c8871d0e5e046441b800d18da2bac7c4900e81cf19cc14c40038006039c12f801902521b7c44c8d9904d639cc33a8ae084d71b7c37f88892366061a073c6fb0012000e001825f0032226436f8d99112604a40738e7304d64a7c7b140e79b32324c739400381ce097c36f81290dfe222c3f882c5253e000a073c01904be00a444c812901ce349a12fc019113204a412f82d70aae092412386df0df6366480286fd111620ac1b18df306b10926123835304921b2c939436381fa0474086890509e1092612388c306a613ec365824886b32d7453b8f91176d0b5e094801904be22646cc86df02521b4437f888b111246cc16b8bcd0dbe1bfc44487e72366222c44c86fb0da2328494f842f0852401444c8d990ce621b41ac8407098625441b18364880f16c463e8c4e86cb283c8c08b6086c7214c93d82350e3a0cdc0a08ce91b42313c08680ef098614746ae435989aa16247be886f0b12214c93d823510d20afc1cf8337189e1adc263836306ca12242ba8ad3120231cc15282e285af214c44c894f176a19cc93d886d046a1f9438e8337028233a40868f11176e135c28e803909aa368212fd2350232097a14cc6ff111621a4429829884bf1b7c75482470dfe222c12f8bcc853316c46508d1f24f5097e43486fb200a35020c3c3eb05321c7441b83370de63adc6f985b918fe018c1218d16822b2bd447d82d68033061c08a8018838b19cc27341158a761b7c09486ff112a200412f81c5022a15ac3ec8cc084bf06cc29d86df0242463c75f825e838b0b2c0d9c6fb1da500660e286df030e04a437f888b0fe2006420384f306b20fac22c92f11c16444c81481b313c9116636f86ff111639cc33a8af50cea2bf456884c109a50d660948187038a006420384f306b211643a8c5850dbe1bfc44a88011aca267a22cc407025213cc36f80f58dfe225440080f515e90d660948187038a006420384f30dbe1bfc445882b0ea239cc33a8af50f7a08d457e86df1ce619d42e586ff111220cc44888610f8a222c415916f08463adc52a8b090b66095c1ac91a10c020a2c18c845923811ef641b8ce901fa047408684f1190a368a3a8ca4d030d13ce36f86ff112a20044488861111620ac3f882471c06155c978875109e6091c6f98b75170513ce12384f28ea3091c5bb8df316d229ac6b08b7a8aaf091c461814119d204344b287b3087200e41548da105c61a948a64407880e155a32ec1b313bd155e2ab84df0cba267c2c2889b13c91976548889b15e9155e36f81290aae2f942218e728aaf1b7c37f88891116) (q (ReplayFast.packedGroup 6 0x2594319426183de0fb47698b8f0e7609840c488e722a204a45564261a2363ada0f7cfab17f901461a4810d00be01f41cb873b171a49fc1fe80510e2e05e41fc81ef1da60dec38b8b8f22a218cc121837083df0dec1bb8ed3171e1a846ff862880a31cec1cb83fd24fe2e34905807d0aa23f8c7f586bb1e0e01445428bf918da1a8425087951fea09fc24e40518e7649fc1cb832307fa01440f780950199014639d927f072e01f47f58f071fc61aec1c993b507fa2e349058349021a221c236873b07fa1fb47f0924f07ba31b44b28589094212a4803826108b2014455582f70c8618f462642f7980215ac6f1426184c22aac20384810821098613f900118021e542b5914a80fb0e5c03e8117a5a213ca03ec3970e7601f417b917f069a0d5436686c70d82047408b83fb1da6154495683730aba34cc0568ecb14a9045e1cb82f722fe0d541a6833b0d8e01f46468117068e09840bc434780fa154217bc07d072e1cec35383ff0aa2082c17b832da4a2177a17bc05f00fa1a9c1cb85511da62e3c39d83fb07fe0cb41a392dd072e0f742ae869905ed0d8623684ef23d90d1e39d839707fe16741fd432d844249b41838191078e0af4324847704990c7e02f91f10d9e32cc2de824c84c30fb40b08ed32251045e7268f8281a7179c2e8407d872e1cec03e835512fe058435383fe80fb01f45fc864d0c9e045c1cb807d06c21a9c39d83ff07f609841fb80230e8e016c7c0855924720d1c36386cd2476482c39d839707f60eb493780d31556198c13d831e81a70cb4028924f0afa15ac069432d9fd23f9c23a8dd884c3017c0b081890aba2aaa08bc07d06c21964130407d8c9e19341cb873b00fa14ec92692250ab21aec360923900be1a9c1ff832d049a17443b192dd006e1d1c2488a850d32045c937835186a209ec24e4351a19a0d448824117a4de131c2698ecf022e4202248c3970d32329c250865d092211c471f465d88fe11e4898432d8e760e5c1fd853b244a0ffc35d859c80fb193c1cb873b00fa493491285590d8248e402f826107f21744637832d0aba2a12196c3970c9a0cb2130c397171e2e34130859d864a3e2423bcdb905c901f6327864d072e1cec1ee87070cb21ca42ce85590cba48ec91c83f721861b341a380230076016c3a386a707fe0fec1059175249e0f6c23b82eb061615f403e88431035034e7a490951fda3b5c069908680fb401c331807d063f36cc6ed8e2101a6365a03ec0d704f60c7c9b0807c8cc743f487d84751c59197639d81610d4e49fa32cc397064a2e34130816124721b1c1b98cff0caf12b4172465588da10822efcf4f02ed17765f08f4d180917462ee84448b3b0e5c8c58335242a053c1c2456b8abe30d22accb5924da0fea273c16102d10fe658984e707f1110e2218e37082311d4208451185b23c6a279c53106a913be30880ae89cf05e412d8d7481e70d3c0798170800300fc01e800089a741fc7ed9090898f26dc70a44598886124423984588923389472f865b1cb111667308e690cb6389a224c06100c60d52221ce6f1c56196c73c442f994a2342214c6c90d7e21c2208d197231a196c87744079de640e42248ff8858b0b1489a43f38ff220a217bd1531c8644048518ef905ee035c96c877886cb18bc9538b590d9a0d321b1c6d311410d86477922717f2304c29e8c2886b304344b2432da26a4b4423682c59c8611d489f429da1aa449c896865b0c1e44ba14cca3b0b0630ca135c9d10b062a7a0c3c33d09923e3a073cd3f06da3e8a001c00301ce2d4207fce991129039e07380ff00061bec080800914a1055e4f985831689039e07f8725000604a40738187169a268c07f800304d629440148b2702522af458b8a6304720c540ab41878252000c07f80e7169a2b046b58a6281cf061c1358a51169a1b64073426b9132468a0c3c57f0e06061c445812110a62d3449790330846140a0c3c703111621a4429872114a22d342d88df51a3e40ca0c0c2491186091c879834d023a272a07fc0030df60604080802b000604a40c0818701fe0b5433a8ac0830f040437d824901fa043408e87b3084600ac381888b105613c459b41818302000c0948db71699060600181290df603fc0c0802b0e06222c4298b27169a0f0c1dd927b13e6144458d40ff81fe061a0c0c8990b9e06020c3c9d713dd06060018181078627ca0c0cf1f142903fe0148a5e81eb304c2c28a3c800703fc00180f50dbe04a437f889510022c2c3ec8aaa820323d408041158aa2428a080c121082103fe00186df0252045407f8247059609242ab80fd021a04743d9842302021bfc44588950fe220ac4008e03140a2df45b985850a8613c2080c2cb0252285c5dc8bad0b0a150c3ac836281ff045415f800301ea03fc60b8187147a040436f81290dfe225440088890fce222c41587f118262e5c19591132352424c1b083e32092060414e81af0f9a24cc1f941878dbe04a437f8895100222243f3888b0fe20484422858d135a2e5c28184910656444c701843f06c205f411f812b1eee232207fc0f5000604540c38a3d01fe04062c28c1281ff0f0c36f81290dfe225440088890fce46cc4d589a91886304c555825304d6040407f82991b9249148dd83e105e212f40ff81fd08d21dfc1ae887304ae1a2a14cc9a913560f0c36f81290dfe225440088892366) (ReplayFast.packedGroup 6 0x2d3a118c28d02fa231a0fcc1f904622ba21edcc050cfa300a1c9c6d311b90d9676882b70f3d08c60fc8230856f032c15b893a843f16ec119821e86ab0eec43687270ffa1fdc70140819dd602046854351904e2bda1a4c58d19e50c8e1918325877a0f045b3432395ae0eec574431fa2f245a423d8e5485f7307c33e8c1c85e717dc2fa90aa85ab1afc35e8420856b171c15a800c85232fd49648c4484b716bc2ed4231878627b2105c92905262522104c54f09fe1cb438941f9878a0f0450c41ef8a120e4a03ec3371f260ad403e41bd8da6379209bc4a50e5d01f6365800d1f25014626485891e7a00e200dc1e31ffd003624b8670800f014400389b500f9001e0038f2f00f9001e03e83970036001c004864f0379001e03e891f000e0d1c03e839700360cdc1068119202e0fe40b883ff001a147c396805b039e3e4c82284952059001e03e891f026e2a1c1a3807d072e0d247c9805b0e763e1c0038208837b1bbc7f14137a07a01f61cb87550036489c1cb801b00fa45fc2318137047e091c7d581ef0ca20cd480583e8826f006c03e917f02e601f400d846322fe323409b84a91d6d04de0c483e480fb0e5c39d8c8d04160ffc1fd81f9026e167439d820b03f208c41cb83ff00fa34141fd81e9191a04dc7118c0923de062c06683071a9e18c42bf88ef037a096c18f8a6713860b54556425b9556312c6238b971f222d420dec815063e096c54241378e761f1a03ec01b0e760e5c10583fb229a0ffc0fc81e9046204dc646857f088e23bc2338eb7256a06f41aa9079069e0bcc1ed86cb1f261a44181824516fe102c6a6807d13fa00ac17d825b89e22ab203ec07d063e312c4f586d905aa1bf431f8891103212142158c4283f320dc0518290837b006c1cb820b0e760ffc47781610292096c1a4805f229a06f41fd81e9256a08c409b8eb7191a15fc8e991e9080e08fc111822503f215841798b7f1a9a01f42ae89fd00560bee17d8c4b063f0d447fa42fb8dca150c6dd83cb181d01f61d589c3155601f433a8aad09e20b5212dc73b07fe45341a691d3236d082e10583250462096c35391ef22762a1a12dc325041608c4682834706460e5c8fa834d0d9a1b04365807524b229cc2f786330ca21a8427783fc84170c941a383971f0e096c2248397064a0d1c118801b1f0e096c37982fb00be0d2418f824d041612440bc42fb8036119c379834d0d9a1b2c17d86a70d423d12118c39700361cec8a6823107fe474c269423189ca0e5c00d8231069e1b34360836486f7179c328436586460c9439d849d1f0d08c61cb88ef0e7645342728365064a135c45e8323191a15fc07e805f021a1a9c06686a1094212a46d58c0912ca096c1bd823114a60bcc3198a750886312c4f58aab0e06131c279888b148e18fc4158cbb085613dc61c431f86923dfc086831e89af006c1aa834d0d9a1b0427384d71536169a278c5431521131e381888b105613c45be8b3b1f22306a1fec79515550d9600d86f3072e1cec646914d06ca0d3c1a6805f0ab214040198227098e18ac34d81f886cb006c37983650416169c269436587721b2c39d83ff07fa1a6c1b24501869203bc086851c89af135c29c44f385aa312a277c34d12ae0ce463044e782c2052429a44d7829e14ba269c4d3069e1b34360939289a705240b08536898f1bcc1b6862e88930d546d590791a6101d62248074893b096c54d86b90a710bee17d90628923089c294447780c61742217ce5b194a461421744598e3217042034411920e1fd2203cd8b09ae00e2096c0dd025903ce01a84448037006c08c83970a02006c203873901e5101e427801b07f30e5c106896681e7083408c80f2803723bc00d43ad8d1a4a447fe856086ef16fc2f741ef83de2e321b8c30110ca44321a3c83705210cb62d183ac858b25cc162426184c217dc2fc914484c3427c2fa90a8843f050c7cb821e8037006c028c397022d00be2b0910d0ca1006e0288719072e0cb4017917f00360dc41bb8346805f0cb4130810d023a0e5c02883f9041607bc1bd8509005e4b9412643f9865a0984086811d072e1cec0288b8d07fe1a841bdc393012e25943b1432d872e0144196917f111a33948fa833b067204747f08f9906f6082c284818a86f71cec5c683ff0d3643dc1c9432d86f60e5c39d8cf307f2082c2a8832d00be043420383fb0816194497285e30a12353c336440b89424a42203c69b1a220e4a1fcc3970e7603cc1ff83fd00be043434d8393012e30246b8437b872e0fe44468ce523ea25fc365833902c20dec5c6869b21ee19b21fcc3970e7633cc1fc820b0816058438986bd1312101a205c73b19e6462c91c923b1fc21b2c203c509094219aa1fcc64f072e1cec1bd80f3171a1a6c02f810d07db1d8c1c943ad9086453a1c9c66d0cde02640e3437b87321ce41ff43778e7639c4256872e86e30e649798fe280fb270c5558a571142293a028c397022e01f41cb805122fe0d34360821b06e2006e1cb834d04c245fc8fa8fe10d9617ac360821b0d8e1b3427386331b564ab400d8c5086e32e341a3c55107f1014603e805104c30e5c39d834f0d82086c079820b0aa20cb2079c39701e60ff2028c07d072e1cec028820b029207bc13083fb1e261cec1cb83fb06fe364c7c34261872e01f402881610416102c769810d00be09848a882f7804a))) (q (ReplayFast.packedGroup 6 0x1ca41f680a700c631dc80d446b823e073c8698002840f067436486cb0d7a172483289611b5a14e40aa8fd0838f1644335866f22ee371c0858fd1038d07860f0820705ad0fde2e085610d1a07848bb8dc683c316440f0420d8b9219b20f0cfd1021611aa0e7c11f0b9604641cb820d202e3f4469683f68217065c08581ce824b04947e6401b83c2006c7c541e183be07847de446b831619b4159803885af2b94336419d8e32164424c905f03362b8c24941578f6625c20a9c67709e1047e08f80070006054c2e085f482a71bec2e58632823f001c001815302ae047c2f985c10a1a15841468007033a0b5c67c419d8e02225440088892366222c3f886d9000e000c329819d0e6611ac92283e123520f8c0ee84bd01b20bc43458873128224fc3bf446b8e02222c3f88b4513e617dc58d419d800e000c593875116c5047e23586d90dfe055c0a980070006067408f82d787860b5a235c6fb0db21bfc44a8801111246cc003800302ae054c32985cb0ca206741e9811f0e6619ec0c5822d08d649141f083e3216212f417880d903ba01ac8f787cd134e3ec2235c6d90dfe22248d98733169e0f4c8f787cc823f2224419888b1056001c08f846b179d067619b82ad05b61ef40ce868f1cf614d6251866e88d722243f380070fb9047e0038b25163e18ac08f88991641055e0a9800708d614d43a585f3000e000c32987011116222444a91b31002055c1f092451b920bc41f184bd03ba1a2c06c88730da22474490877e8da303c418a826a82af055c42c8ac08a6b001c3a5800725d2317433b8ae088d7001c3a581530da21bec36c86ff1116214c3d68895100222248d985cb0ca2001c0018653248a37241f087e1097a077433d82f1061e03640c58a8923de08b423589a715ba1a2c1148873145e1dfc42c892488d7001c001867b0316172c2d787cd07a608f429a82b105660a842ac8e1d19d208d43b18d49237e00ec33b846b1db217ec78747cda2ce17ec858422d84de3c54116866c8f5b001c3e68ae082a7001c0018499252216241fe87ad01b645343e386d90dfe22248d98007000615040a947dd96c63ca453e415389921d1c2e581530df6194459f8b4f000e0f4c22991668f5b1eb400380030db21bfc44491b30a811f3653e88cb179d1eb6003800309324a44368cac10db21bfc445885314c6232c5a7464787f61b4490642db855a057c323800d012602a479082db0f591f1e24c85891e7a13547b38cb103e21a746e580cc8a8337247f89244823f2cac59184530a82047a3dec2ad15ed1ece15987ac8f2b02a417447598b123cf406dc49901b63b0c3648eee8ea31c0444587f107aa3bc47ea474b942220945254739855a237a315c42b0c551c5e83c92c1066e3632379cd251ae62142341c3430d051b4633d87f71166372235fcd9d0e051ae62e08fa28d2f032c18184208d232fbc6764663a5ca198a341c5c913b1031e19b80c6867f171419f400d8b8e0032333c69920b507560338caa82bb05740ea43a5906e0e92331c7190d2d067641b819c89f704847cd40c7812a031a088c035022213ea205c40b1ce5197604a80990af1196638d88e1099e3e8a32bcf971a85152e266854b1d0d18fe6978e051e2a369c1bf433f867e3202314c2b3019118165c480bb16f117de0c283a6898f0ab43a543eb8de6345a1b8c489098d09761f588c304ba0dc2263c67b19690dc6003834d098e0fac1a683710285131e1c6800286e310e41c689190b760d4c46183711c0215621f5c3eb136a046480b8397068e33a41a980030d8e01f21f5c40107d5104e1338c811c62405409d8c8e84cb0e341f2845f23ca09947bd43eb868e0fac19b888d19d247d419b871d0df6000c2dd814312320dc4086814d023a059c4ec8f970ab232d463f8413081e181437c8537010236d21f5c0070006050c21185bb07d6238c2fb87011116222444a87f1105646cc4008629098e18fc32b8543163e2c544ff8aba8caf1c0444a88010c7e222c41580030b7602ec1ea867b241a2c9455f89ff163118fe5908abd13fe2c5a263c34711c60fac00185bb0286108c2fb870111161fc44158889236618a415a84c70c7e195c2a183d50cf619b4906828d1faa367c5b6465787d6000c2dd863f0e022254400888b10561fc405d83d50cf619b4906828d1faa2b3c3ec8b608c7f1c0444a880111161fc400183d50cf619b41468fd516ba3d6456546298db2000c399867b0cda4834146863f1faa0e9c31489c48c7f29ac5348a6d0c57150c05d4629830a29821a3d2e5068e000a2fbc631123204a22fac6310759177e18a90ce8bb70aac3a545d1870a053c8154265818a09942ac459d845a3214062826c8ad74b9447681428ab3043408e80388a7f3b4415b8c588a6b0cdc1db893b10b5147615880cc8a030eec92d43e987d239ca27fc3210606195a279c6c90f1a17ba278c239037913be13788b92239139e13783710c1513962298bde89af05b40b7841089a706144ae43ed8e520fb2242c48514320efc5b3433b855a363203ec3530b221b3436086cb067601f453980a70932406a263c6cb1f2611042f7449da66e49ea248c6d30fb912161e183bb140d112619b8ce9197e070432344218a1219b21fec3fd12d9102e35681bc87ff16bc2ff43fd8d92398a1fdd113046246a21fccb790a7e2e021f4c6db0dbe) (q (ReplayFast.packedGroup 6 0x93e36184df145e1c6c2bf8cff00e2004c380888923662244430888b10d216c4390826716aa287c33e872b049e2f5432f4267806616c438d857f0e42099c19f828d05521eec32f84890cf6488c26a8c64830f28bc46a81870e3615fc67f807100261c0444491b3111621a436c87fb0e562d54373836d0e6223662c987348e6328bc2bf929d06a51cae2bf8721198e1cc2373ca2f11aa061c37a8e808d8728bc38d857f19fe01c400988d50e0222248d986e701ea1b0c5aa86491d6e16e489d8db108821fec7d146e790f216ec05082ab19ae11043fd46c3945e1c6c2bf8cff00e219f43fc453d84b227fa16ec53d0dcd002e361800b05b3091c2f5400b8e561c6c38c871d00320afc46c8ce10016090416c85e705ba362494384b1190e122490492d118ae4c3c5a489991682290c61184bb0092265c6c7400b8e3a1c6446c8ce10d8617bc93184ab05d2127c00548d98d86091c17384ab0bdd1dee2c8877b0ae923462c88cff00111ee626787b8919f07ec7ae48cd854a0b9245fc1a112c922be3de88cf06160daa0e9c1d30ac120ee06a92a0904f0cdc57b460f866e209a184c60f061239b22a3c50b08e23464409883b0a8d0f9e20287cb06d33fcc04f422b860e0da41f38c6104562bdc1e9463f8aa6168a1e3c3c7071618fa44dc00700051c562a68714841304841778208912719ec3fc488d83161d72263c5bb098e050a1afc6e5115e0d7a379c5b90c961bb478488cd061247b46cd45f5848e09720f7c5f517d2224c379867b03de19f44468bea83df001c46881ef07a6226c3f146f3950617d45f4800711a207bc1e9889317ce18dc44d83d50fc62fb20f7ca830bea2fa44498be70c6e226c4af833723ea41e411a805f117e0edc49d80eb0de607bc5f546f38cfa19cc37948bf91262f9c44d85f5117e2fa414692c110ce2faa468c8d1150617d45f4889317ce18dc44d912d0fc61942468c89b150617d45f48b3104ae13bc84d48939136001c54185f517d2224c3f2824709de2cc48fa825707a6426a449c00717462a0c2fa8be915da0f0418a8893166231a45b5833711a2261446c4893800e2e8c54185f517d21f643ff92bd2742224a46cca83000e2e8c5768315113617d45f48b3104ae355484548d18bea0cdc44d91f50486064483c8a83000e2e8c18a83c1117e2fa44af879301d623b44688d291661234643b879320f247d41bf8f0d21f207b44da867b0a22442c3cf489b871a001c5d185f5117e2a0c5f48b3107362fb40018f910c761bfc5b583d5112a19ec40087d915da381c1b5811f17cd224e5128bec8beb17d433d868d11422fb409483d48c4f04a467345f5800e2a0c5d1862711362bb41e083151142001c5d18bed000617041f087ff274217d438046279126386c5f6888d00261924313489397d6234470d8a8317da224c57686d9079619245f348d197d6386c5f681290e02222c429862717ce49ec464c2350801189e37a800717462a0c2dc909704ba189c5768235049e3bb244dc0071136000c5f688a18dda193410d489b8b824b0c2b7830118a644546ef8bed1127001c5d186310e02222c3f888931662000c96190e7051a46a45b548938df618c4380888b10a6100411a824717ce223493d8bea911b2a0c5f68be70c821c0444491b324ae164c5ff884285df1b3491c427ba246426c8928e3b21f2010c177847504f64582000c00100fd09fe71d909b04fe44b243dc6cf23e203dc7e142879ca609f613e828704fe423213ece2f04fa383a43ac08f05ea3a3213ac06d012212cc98c40478426011c13a92d68cd3073c00142d79c8239142af8dda83a7074c16b442fa3de10ba16bc0292185074e43a85910446025c0048763150e1ca46a4806300be33cc0a284b118ee074c34e86692036079416b48758e6e490c88490c290e331b417447158dde1c52437c60d08d9216e65a849f1989213e063834c90974b5495885130972258c3bb40f3803e03ca413c3b105fa2bda147c2b7034a3b42140c0cd051e07a4140482580ce01b471f4815a13e12e485247f980260f522efd149012e24344ac89290bbe082e10589c088cf001c22f83e504d2099c089855908ce336a3facc8f27a20b923f2c24708dd1f8e928869308dd1f76154833e83233c540c883b08b7f16fc12085ee8cd71bdc33547b98b12126491146678b76199a3d9c5bb24191eb621c84411f1d1d463a88ab5152e2a3433985b1085612422e9c5c70ba51d4653f83c313a9174e2e9833a8e97122445146d1878e18fe31f86f514451ae65488581153d1a4e37887371c361c4c0a783f7866a0fdc641468f95ea16144f2466b86823cda32acc89019118ae260853d105d13463e3914c80b7016c056422d89a208b22fdcf53176517de349866c8a731c6435c44938e361ee220ec719083a15ba235c719083a4a421fbd267070904ee4e6813b06fe3dec0bc43ed81961a52116c437092e1952103c58d001a10dc24b82dd096101f608f807d015616440e7800303c31c648e48c6d0d3a3a5480780a303160a9c11f8eaf02b901f60e780030df6172c03e81c78c620eb4319407d823e073c00186fb00fa31e42358e670d3a062c0ce83f703c2071c11691ef0d921b2c24f8207240641947698551233e464c8ce90cb0bf62b721d6c5c1075901f62e5811f039e000c2c88719239224d408c869d00fa) (ReplayFast.packedGroup 6 0x3743bb41998abe41ba0bfc50b0a260664851413382d63832076c1b107cd038e9318e0c81a742a4178908a818f34d40678c7481071a9c34c908b21520bc4992404385d6033201ece0d010634d44738957276a3b3a00bc01712ad005607180d301c605947068015007a42740218481200e429c326854d08d9010e071814f1f3e00542a681ef007a4274283804308060e92021c12101c6141c08e81651c1a00f484e804301aa01fc3b088070ebe200c076853b009e03f421884c109da20a44198133213e314c85081cb1fca031c0bf8843096a17f20bfd09f0a0e14ec68e90a5216e34dc22a86d702fe181c31041cb90064b5463187cb0dd642da099c0e302ca383401e909d0086035403f875f1006005442590a50722154c2c48d5b1e7a428414f84951fca156404680e104220752076c01501c634740b28e0d01aa03b40e58cfe81db00f484e80e302ca383402181ad002a3b3c04f876f26924d6469a90a7200e19346828f5681cb329c853401581c600f484e81210aa205842838165029e407c7068f9f01aa010c072807f002a1d7c96a8d7906ae04ca072c0e30242058480f814f1f3e059470680d50aa2141c01e909d1a3a120480390a70a361a64353824f214a42a484584bd05e235f47f280e5023a031a072c591194d005602180d50a0e01fc3af876125aa201c43f80150865038e851812101c600f484e85311c1a11fc072829101da04ce08c811f17f5045666f830c81db048407190a307ca3b4a072c0e5024200f40718531213a428c706847f1da6013c08e810d0232001c87983e51dca40144fe8ecf213608f46aa8c8521163adc2f48315059e18c41f48a8c81cb00f484e90a30a62383423f8119000e43cc7b140e381c63c5c07240e3a14a3c5c37d90a3007a42742a38c5508da427a01ec06101da427c01e80e3214604cc852850b022904ce071803d01cb16a462f81f517b9038e09084a9007a154468e8cfe807b082c0b2820b0a0e03b484f81210a9a053c7cf803d01a7058480f403d9c1a12ac767849f21420a9c23d90a70966102406788b71a3600f423285f301a61de40ed875f24c24b54401887f0266123c07180e50dd216cc340874c81a719443538266807b3834067803d00c2203c9a1848b013e0afc0d681b101a6213c7f2420b8a0e03b484f90a304163834255849f1d9e0cfc850420b80c247520c0c4ab1d9d04560f78479074503b603081211a3a328c0c080ed23ae16e46c58fad0dda3b4c08a4181830201841fa8ca2830301842078ca3012e009497291ef210247b4853864b000e060441b83e50006082a1fac40f07973e4c476834c874b427c2028c5321410e8e8ea8e0c867f11e4153c0b91a690a1e6bd8fe484cf179c7ec424f8a42146444f423183b606660ac8f9e817f11fc2418479213a429c05f909e832b147c7cf40718c163db202bc3a50c6a164c1e5404f809e06541ab800700ae000c03885fb237a2f4a027c199009e08c4149819518f60c54127819506ae001c02b80031559093e0278199032a08c41498c7b062a01c48de86b8846306541ab800700ae000c03889c7237a312a0ccc071009e0afc02b8029032a0d5c0038003049e46f45cc40578e3206541ab804f057e01c42bf8199058e08c42e6807d19fe015a118c0710e3223420ccc195033208c40ca8007009e1c942fd824f0b9a1b9435c8315030731ec0c18f0c846308c40ca835700fa015c38c8990846306540ccc199033b126439282310cf62ffc3378593051a49149e28fd483330654003804f16c629bc3ec911f0a81065619f80710f9e1c6c2bf8cff00122d4c03e8b4c830f27fc73288ca80e71264906866f0d920a9c3bd91fe809f013c0388f2f009e15fc1338d94809f061c027819d067e01f403880ab0afe1c9402b8bd313662d4c38d83f517320cac3978199155a0f4c1d18245047e00e43fd84950d52329c0ca900f00e6475414343f580ae0e9403843a39e4e3a54146830f27160e8a199c5d50c322baa198c7010fc2222c44a81fb0fe220047a883e1061e05f46fb900e833b01c400c8c45179a173419f800300e206745a68541172622b43f883fa809f061c58680711b2a0b1c5688ae10e4a1b641fa859309be2b043fc80130cf612f438087e117fe222c444889503ba2c2c429880114aa248448e8af50d0a0f8418c8009160e138c650927b06660cc4027917089bf0d5c0018cb10d92191a1fac187161a1b640388d95058e2b445708735115a1fc41e58ac107f6000a1e5c0131ad90cfe4da8070858f0674014424f87ea2de20c3c0710afe33fc07ac6c71a4501c607a824f09be047c0c3807084631b943928733115a1fc47ea823111c9093e19f824e84cf1c6c646424f81ea29445178d99030e01c400185bb0c8e198c9784187945e1c6c4c840f5945e1c6c2bf8cff00e2004c38086d9111246cc46c8a2f0e3615fc67f80710db2093c07a82670cfa2d5432f8df1030e1a3c517871b0afe33fc03888d5058e0f2c26f864912c9197e517871b0afe33fc03880130e02225440081870d1e4bc419f8d9913fe0b1a19fca2f0e3615fc6464267945e1c6c2bf8cff0ff201c2127ca2f0e3615fc67f807111262ffa0c3ca2f0e3615fc67f807100261c040c388892366495c7f887f8830f1b0c26f80f50b6228bc38d857f19fe01c43908627046a093c0c380a910e1))))) (q (q (q (ReplayFast.packedGroup 6 0x5484e800503f6026c84f91ed006203340698170813700547a0804d016601fc3af8001214212d422384c510963e7c0c0908b0d42098404d40d3800242840f6917b050d02e605980151e82005c84e804d000242840698f9f028e38340bd81b7213e401c05c41b785d6148c8f680310542426a0bdc1fb002a05ea0a3c0d31f3e00547a081b701be051c7f241b781a63e7c0c0908b036e420417a86a1215106de0698f9f0302422c1758017213a001400a8f41012e426c0f98885213e06dc0e58159214506de00a8f41035a06dc9718ece83030bb4178909b210242a404b879081a700547a0902f01a638341c881de81a747e43b280b3002e42749ac809ba14e010e353869901a5005e0fd8015002e498c0b84017813600048508005096a077404892631c1a019c00b8fe503da010c41d414783da010e04a804281cb120c23d90a3213e148c3b640179c1a035400a8f41007e019c04d80012142001425a81dd012234742af8aa1195a4b7c1ef8771034e1eac175820107ba0c4c84586a7064e005c15f809d1d9d038e283876c813700547a081b7030100160fd90a50136000485080050966427c25b90a901c6428c00a8f4101ca4274274813303ea14ac14d91ed10de478c01a9077214e2f8c0098146826700547e040e3a1460054072909d08fa429c437852b02e902fe33f909c800b001484d4093a5a64f9a002c09b03f600540bd80151e82026c85180bf213a13a4852800521521d9c40e8ecf012a23fc06f8fe4800b00547a080bf213a013485281f71a9e42040fd82f5000a294c04a80931fca07344fc8ecf116a4662002c0012142420432d909d21164b4482c8d3b0fa6098c00240bf81c642940fb8d4f2102026c85180012142024400a8f4101aa04cc23c80bf213e42a43b683ef05ea141c8478f9e826700547a084ab1d9e06dc22d40e587de05d204dc09b214a00048508133213e12cc0368091002a3d04072909d200e11cc11890a70d4e1a6484590a901b20bc49f393431736077e3db8ece81cb429404d8133213e00547a084a909563b3c07282310149039668e8e0d08f6039204dd0a5002a3d0404d81df1c1a00fc06a807f0ec24d0c255826683bf498c04dc09b032b034406a81c51d9d026e00090a10266427c2598409013642740ca8761002a3d04026806d012201fc706823127ce0bac0ef80930915077e04d80151e8242740268001214204cc84f84b3081206543b0807f1c1a07560ac83a51d9d06566898001214218fc246409b8266427c00090a1002a3d04283851f228e026c7cf4133802a031a07cca810b45031e28d91ed1a6e168c2c48cc90aa2011632687d68003011400080f9255e4292000c4a31d9e000480f80151e8206dc24f909d009a011410180c71c1903e6000901f008a314c1fa878f26860a7a05ec06900ce3e7c0ac8e0c813747ec817400181f201140b581330a0e026c045849f213a011400a8f411c1a033c0ea81b51fca000420b851b0a4620348528f9f05d60fd406e81e323f233dc3b284bd26b242a422590a680033834283849f213a011400a8f41213e401c000875f25624b5406080bd102a3cc40ca41d59c1a033c00a8f41093e427402681d5018f401c06341d5826600547a0849f213a01341fd80448267127c022816b0266314c8034133802a011424f8f4102663f940da816b1c1a427402680c68267022c02280151e8205547cf80dd23ce42940f1880d05d6314c84f88150a2604cc67b418d8eee144c3cb88170181011602280f989463b3a022c045203e130485280f9008a407c26090a5002a3d040db90a303aa07d40c68785054d0116244804507e103e662d8fe4808b428c00a8f41008a105c931909d09d247b48e881df02a2141c7cf80f91fca32bc65c81c281f348242e0809903ca203407c85f70562333a096c41718a647f407c82191c26069207cc41723fa341462980990066007c07c80f70a66116415c40458416427c85181511f3e11c484f8403002a3d0427480450a1e137c84280bd0259137e274804512f9130600a8f410523011406881dd0b29077e00a8f412146127c84e84e91a0a314c26a81df002a3d04851909d09d23d0c62a8eb7052238a403e8c1483bf154c00a8f410a5615c47cf8fe503be32f2099c0cf02650fc61f890a0850f00547a081e703da0a1c80f43f1a146383400a8f41007e347425184a1093e3b3c84e847f018e06b40db81b5203e3f941f88cde817302e403f445b88b6038a245ca592135116e00a8f41008a031a219c1511f3d0fee28d90a5126e0fd600a8f410a0e148c96d8f9e87d3022c00a8f4101ba078c67b8f3105d61e3c40693431736407a1f3c45b1b4d0e9600a8f411f3e076c05243a39e72427a1c8c0151e820b3e06e81b7008a22ac8174203802a3d04251829f1d9e1dbc3b893430116034497b87b104063f94167815918a63e7c283902e859f00547a082cf03e215c42d285070a3e0bf68178f9e859f427c03680151e82429440a81dd02fe4f9c79882eb1f3e07b458142a7802a3d040d780df21460d6c105429f802a3d04251826797363b3a0c6cb03031a422c17e909a831b00547a080df03b21e740c685531606099c854909b06060a7c84f8417241220b46a6429f83b2023403684bb001d099e185909a8417127c84e41d583f6005429d8174839734647c6835a8363) (q (ReplayFast.packedGroup 6 0xfc33d86ab21763444307406795220c540258b37057e18c4327864d181e30447d7823920063a7a025c06d182a004c380804b1826019c5bc807f0cee303c0418889236616ec60a871912f20974331896b1375020e03f804b182619dc607806716f225e433d910d03160acc5ab407f982a004c1e0804f18b9019e033806d95220f0402792bd1c3609cc6078c110c6216bc0a94067982a004c29e8a9080970f04329867500962a4439b86f1009e0e5470d8d210e22304460786310b6613c2025c04f04a63052021ca910be6010c60a8401166e000c08f8f9108922de2021cbb30e6e010c1e183bb1452399c5bc404393061cdc6088bb3166e1ba4369804f009647344548355061e19f40218b7880972cdc5d985cb1b2233cc2c4859105b6302c51484d316f1010e0af8c12807f0f0418a8f0c807b03149728694802b0e5c00a4017a51244b200ac035005a00cc7cc40058ab20d3a000c04b1c1a005c00090a1012200547a08067213a01b4283807f214a12d4002848108fe429c85185231f3e03740f180430d4e33dc06b908a800b01fc852806d002a3d040258e0d007e005c002901f1a3a020c1fa91f90eca00f2041c06d002a019c7a0909d214613a40258177027226fc00090a100fe429425a84051c1a00fc002901f0862201440588030ed212343e58d350aa63f940d58ece80ff01b40258017002a14ac28d817680db001480f807f00da317c852407f802e47b420c846d00ce42740258e0d002a120423f90a7214609540bd406d802a3d040258e0d007e001480f8d1d00da00f68598d3501ae3b3c84584ad0392329c01e406d8002428425a8067213a10143af8803106a1232033c01701c6024c0258e0d002e000485080151e82429c3b691d700da3e7c2558ecf019e019c24190a3018e429425a81e307ea0fa43c78fe525720662033c0151e8203748538025009638340008d350ebe4b5409781310386078c1ab8fe52136429440e8a5300ce239c2b78a8a80db005c8eb90a7081e012c70680e52136429c012804b000a407c00087911f12225c7a28ff511ce1704545404b800a407c0b59263000a407c21990a3213a012c968905903be00547a080dd00d213a400090a1080a0134048807f00da1d2203fc0012142101400a8f4109d2013403f843501ba08dc083878925da020a03fc0151e820374274804d101201b63ba81068097012c00a8f41214642742748001214210140268005203e429c012847d0f6e3b3c218880510124b543ba915f195e42947f281eb0efa1cec7d089390961012e00a8f41214642742748001214210140268005203e34740d681511f3e03742c881050f16329c40590a708fa10c200bc04b000a407c00b80012142427c20480151e8205447068155007e428c19f84791d9e02d42558807017d012e002901f002e079c84f85070096428c28585a92149012e002901f02aa005e84f8005203e3e7c00b804b0a1e05ac851404ba13e0004850840909663e7c03f846500961e3c689848f0ca617cc03687ed213501b684f8001214210242598f9f00fe1194025878f1a26123c33e90a880970004850909f1f3e10242598017002a3d0406e806d012220e43bb81c306ae42947f2909b25a241640258067091e207c3a282150f364202033c095103a0004033407f802a3d0406e800121421024259880f1026344c8fc848f10721ddc0e18357214a3f9484d8095103a019e3cd8ff4802f3e7c84f8001214200547a08e0d007e01fc0338017228d019e0338e0d213e11ec85380939a3a49aa03fcf9f213e141c289807f2149019e00a8f411c1a3e7c06e80012142427c2598005203e4274803818d00ce42942838c5e80ff001462f901e80cf013406080179026205c8fc876901623cc2002c00503ba00547a08017014a3b3a00bc0d30136005c00281dd0002428400a8f4100ce427c0ca827500fe4bdc049406780ce1384069809b0002428400284b503ba024468e81090a460fd47cf91f900d202f40d3407f813600547a08017213a013400281dd000242840ca827526264d2403f914701663832084c4ad01731cbc39b855080cf00547a08017213a013400280012142019c7f280df035e157c05c81048127401c0ac817f05f9019e00a8f4100ce07b47cf80dd11fe3b3c05e80151e820374034809b0002428400b909d080a001425a81dd012233dc9f38d130b2e1232033c0d3013600547a08017213a013400090a1000a12d40ee80910212051c0498ecf017a04cc706806726324d2497b807f26b2401c85383f508da05ee3268550817b03540e2409381a6026c00090a1000a12d40ee8091002a3d0406880bd0125051e00a89f704a9042609981ad013600547a08017213a013400090a1000a12d40ee80911c1a019c06a8109263104ce06987b703a9034e00090a1002e427400281fb002a3d0468e90a309d2034c7f281470aa604cc6d3862317b611f48538db907cd051e85180151e8200048508005002e42740698fe5096a101409981470b3e2124689848c828f07b42c980011a3a141c2858d39213e47b423684191a7e37b422b828481a7037c0d7855f06b602e64de8cac813702e4283809b1c1a0e8c059c17f0009026e03b80b90a0e005c84e80011a3a026c2409007214e11b43068611215215bc6ff82f521360dcc840409b802e01dc05c850705d6) (ReplayFast.packedGroup 6 0x1ec2db8820818f02d45cc80d31f762dbc06b8b950c721b6c37e88890fce031c05a8b9901ae033c0b9825c81af034c05a8b991f76013c02180cf12863adc2118c9120d6222c5c0882b0c0a001c38d8a6f06de041205ac0cf0c9e02d45ca92bd01ad02d65b780f10be6033c3278b6f192a2e0423684530169039611a80e517320e6c0728b99019e193c79680ce81e318f453740e584ba033a069c101019f03945c980cf173204245ca86f5136a28041c68a6f000e2d8c5b786430e02222c4a180d311f213ec56882cd25d603c2069c00716c629bc5b786430e02222c41586d90086013c7dd842b253e3a440788605172e034c5c04109936a0e345378b6f0c861c0444588531286232c568902b0eba13ec07e84c900863eec35f8b8881cb29bc0038105019f2e4c03f80ce81a7134456840cf96de29bc32180d3172e2c6c03e8b990e6e45345c480e525d6033c021862b09862e04417853b07363c5a067c737019e22845ca40e594de190c0698b970ce60422069c719163625040728a01023e2e640838b950dd2095c2d780d30fd21ff442f860107fe12ec5b7800708a62d8c1e18ee723761a241f0835d065e11a2069c71901ca047c5cc810701a503967e380e4821316c4084885310d24acc2eb85d91a3e2b42084c85f163604245ca86e904ae33541ff41098ca619a44508b98820f1cdc326868d12d2251c355410596c62c6c5cc86df00060f4c0728b930bea09745688243007e1f6433d87ff221a4e844d290f70dfe4b4413e40e580fa2e62071c39b0411035e75b8c97081e035c379927481af193c68186ef128616e44c68c97016610e428c800707a61d4a069cb6f16362e5403e8b99105616bc369863d0dd21cdc8a68b8901a6010c027842b09860e8468380fd065248e2069c737019f0d2405f8b96818f2e645ca863d0e0222444308b951636095c5cc8d690e022e5c44a8801018e17fc33d800716c60f4c3ec8ad10bea39f4328826f2161031e4818b1a818316c424840bf8cfa35a44588dc8816b0e6c8a140b3a1a217aa054c6bd031d02963708f0c813716f42f740599abe38ea013c0b5014a026c8a682c70b123cf40548059004e126424a80bf007202cc476837681671a8c39d8337015a045439b804f0e76000c0fc8027066e261434e86a923aa030411a8227018e445431980b31889030600180c0818f08d41a588e70ea22ac2060c4f5155901660548337016a026c8a682c70b123cf439d8737004201640608efd056e033435186a923ba0474770804f000607e419b898519d208d402a8c4501661d443218411144d02ce5568de708222912054c5891e7a02cc05440c1803e1a8c4b240b38042008c5ab405980420cdc05a80a501360b1c2c48f3d09e6016424c85731da1016601184b10166016467440a9813645342c48f3d058e02940138499017e125401c80a90c4a033205ac0a5024233b2052c0a5016a127c3cc40b5814a162479e843f086e3c8477582290b5102a61578eb2814b14142c48f3d014a12640548ae30a39029605a80a5006e1112052c09b017e02d42c48f3d00723e5c32b8415066e16248a68ae3013602fc163873b0e6e164c1d585a917b2332c00181f9161e029205fc033156d02d605a809b0b123cf4331843908823c8405f8545158a306205fc5891e7a110421c8f210136198c45f8886817b312454e8453151902d6351914c8167397402d84b0816330241d840a98b1212641fe88c70cde067c28440a5809e220c8d98d86813745343ac873b017a02cc2c48f3d01622b8c04d89011d66000c05580a9016a115407c850718e60b8c0d0871b19fe154c19b80a5048e21dc4c28bd91ace20746538c49095642f431987b7017e110c62540bf87b634548cb40bd8166162479e8ae3054a033205ac7730d9a4aa43fd40b3813602640598c7303ee2602059c0b3092a026c2b88099016a089410b40b585d20b8c05482a9007102ce04d84950ae200cc00f834516be3bac6a783b68137162432e809b0b1237c432e89770af215d436486cd09b63dac05880a915aa00e492a80b306420b7c90d8af7045611ba059c5890af215d426d865d016202a46f880a481631624571871b18da2334066409b8b1237c424a809b033e31cc05282450f29029656a8039075e08fc171409b8b120cdc24a8df1076e0aa40a0803881274b9411e85de81071bc47ba406f897e32c2036c06f0c1d010e036804300ff0e3c3f1406789de0002021c00700da22846088083181e019c57a807f0085020e0338af5048e01b44ca86bd0c9e086a03fc06d166e22e47d7839b000101b60368c0f182a015e02b807c80db305403385f515e9015e03f8b79067a019c57a871d00da304c0038bb3182a004c4bc804f0bea303c6c885b10e02317431383c3046a28a40218ce908c2015c0888c1101ce302c3ee80ef135e301a03fc06d000e2ecc60a801300ce2bd402783bb0bea364462e406d982a224c0338af512f22232033c04b000e2eca025c04f0096303c369806d0d622a42025cfcb00962cdc0338b7907821b947868c7b0cf60a34149910d182501b603382bf0cee19d46078c1300da30543278cfd22b23312036c675182619dc607806700962cdc1e086df1f962cdc0c18b7880cf012c59b83c100ce305436f8a91062a2f6c322875680cf019c548873700962cdc1ee82bf0dca))) (q (ReplayFast.packedGroup 6 0x35c045808f04ba08d4039890f1bf223a2039c7f100e5015e06b807d1341003606b81ed001a015c2fa897a80e707dc104405781ae1bec02b800d83da1fbc3f8808d01221ed4101807301b6264c0c6820901ae0224046808f047e342403e893d055a00345ab40db831a022411f8245229a1fec8ff8cb103e21f1c2d44073812202343f787b50fe2063410480d7011e01cc4c98d0900fa24f419e82ad089236346744073831a022406d849900e6081405082ab01ee1b343fd811d06a503de24c858923fe488c38580f706a5081636486cb0e160d4a039c589031a1c6439780ab20a201ca101c1ed0bea035a0f6c7ef031a023404881ed0b76080c11a82050f6a085c48d87b301420c140138d6e842f024404687ef0f6a08d43f887d50412022c04783c105a20c5410b42058faa0824045808f122e0f04168831511e107b63ea8209011607b41028917201a23c2102c1ed0fde1fc43ea8209011a024404587b5040a403410bc209011a023c47b80271a1223a2102c091011a1fbc3da87f10412023c48d8d09004e243a0f6c7ef0fe208240468091011e25ec3da8993004e07266848944831b063406b820907ba000c10289aa831b26ac06b820907ba000c0c6886b274204420c6c0d704120f740018217134e1bec044808d0122023c10e85ad0d5a1acc35a818d11161fc43f78227001231046f98649039207b402780b3227619ec2b38fa30cc219d43c680d70bea246a113c209011a024404791a7128a009c4c987b50ad225ec762898a843b085c4d38091011e199433d89a10393035c10483dd00061bec04485b9001237cc3248eb703da02cc316878303921db210bc091011e355a105c0d70db20444105421586ce3dca105c0d70dfe28943188129075a269a104c00712a9081608887df1021080e12e80d6838323142c1893c81af08144d8808d012207044c785830406010c06b87a70f461fac41e85690aca159c46d89870b261abc35b86ef0a923ea410540d7840a07041018043131e160c003895513620234048808f0a9e082403b8d0901ae20fc3f984bf0d5e1adc4c387eb20621bbc7d48593041714cc669892c841326c40e0800712aa023404583c3040a263c2c182088407263c2c1800712aa0f0c4d8808d0122022c27087b50406211c3d48209a47a06ea0e0c1c111a508164d881c103da162467f41f7811a023c68441c19362001c9218205041207040fb8f8107360f4c04790d4841307dc045808f1dba082c1e941f7840a07dc39b91e1239108161028fc683ef02440fb808b0156490c0478edf0b22370478041f783ee02ac687924304124f4c8074209815608220fbc215248646f405581f70dde1bc437683d32432089c67d821683ef490c8de821d191e089c6a3825103ee1c6428a4227815602340458eaa843b490c8de8dbd0e323f1a10bc08b1e063bfc74e8513130d085610a81f103d63d4210ad1bd0b4d082e045808f072a3b6a104c08b011e3b72101c08d0122023c4aa898f00ee010c6e28d0883ef36f46e991b883eb430c15d833906a507ce979871083db0c6c10241e787ee053c92841e383c601fc62441e3936a04440f381e303da2aa418a8b0883db2254400800703ce27a41f081e283cf26d42fa80130222079c44588530baa0cd43ae902b0802174c11a8173185a49ec61741e7936a044401381e7135e30e20f3c0270222078c19a81e7067640aa0f3c1e70ce607b44d78a3283db0f0c14c825283cf26bc61e41e3800e2f3a0efc3371309073e19b88ae831f01f47d481df039e0afc2e5917f2316118c11a87631a5e03f400981e3009e063c33b86d9022231748df888b077a1acc41583f909da26d44fd41e3857e172c03e81df066a45fc1c592152031077e03e8013009e19dc37d81df0ac640120efc07d00261c0c0ef83c1174e222c027867719e2010a0efc013009e19dc62e418f835a047c33b818f078a004c11a81df18b9063e0d6811f00260f1433b82bf0b96102c0f1804f11de063a0f1c11f00260f1433b840b03bf23e4027418f878a19dc08f80130816296c5438701009e19dc445889510a620042ec85ad03c6063c97481df179d063e0c7821c83c7013c1358aa903bf3ab432c41d58bf244fa0e6d1d50ea9072e26c83410cd61d5417041c98f5a179446b41c5804a44b20e1c5af0c6e054a0dccc09076506de18088bd05c506ce2f38d62805f1944346802e81db06cc09088ef2056000a024c04901d906ae6b892c10a21069e123834c83331f0c8d041959f9e45440a68f84831f0f0433b87d503723e52083ce1b020d063600986fe807f1b9401f40b1a0c202c2038c86500e1060e0628696830316e42ce417f92da10820bdc581111d05de47a87da82bf230c1a341558d9a104a0a3c0970c5105060b384d682731b3429f41338032155a098c83715d504be2a6912881eb03d47e34115866e074c792411180261c02084c3370e3a33fc45384ff0f7904161e18c7081e3385c5a940e5830a01da06bc1850b563422069c6490759031e3268df322761bca05ac29300ed01ee19088cc80ef29bc05a8b9901a63eec5b780d7172a18e436d86fd111220cc448886110321f14445882b01ca013c021893f1282031c5c085511266114c16e920f0a2e109421680dd03c601ec2438b1b025603f403b837480f7114c12b860305160a2430082f1097a) (q (ReplayFast.packedGroup 6 0x6c01287e3136a00bc5fd825d17ea063c577402f8036001c0128f6300be03f40f787e30026043409085511da6013c196802f0486009c028402f846a18c45fa87631bce00bc2ee40258fc6004c318801b150a0cd4003834f0fca11bc02f8bf50ca208d411f86f51c620e04074823d039a00e424980e706da02bc2358eb5013a18bc0a5814f136a1a6c160855d01da2ebc5138e831809004e19a838d069a004c0b9805d01060e347d48169071a0cd41a7810d00ba020c17b401380ba020c1c683350dea0d3c02f810d007600941b6801312ca062454383e51e11004e00d89b50026289c7d48be30b0a001c5d783c3071a0cd41a7810d00be00941b680fd047e091c3ae849317ea11ac5f98c05098619cc6338ed301de036c233403b9f520e3419a834f00ba020c0038d59007645440348ed31d6a0992034cfa9071a0cd41a7805f106e02e4769405d84e60e34003805d01c24b443aa822100d20cd41a78fa900be053c1c1823d000a235c2a840e1871a0cd42e8406980ba0e340f3405d871a0cd41a786f10dee04842a840578cfa2fe2029c01b150a001c0f18b71175627fc578401b871a006c0298057058a1d54237902b00d2017205cc33507ca05cc11080051d6a0faa034c14f021a048402f8335018a3694073869302e6154202ec14f0242017c003805d047a296434990130aa221f411080ee80bb0dfc7448e6c8037100402e838d003604ac029833500c63a143aa902b01fa04840a7852d0de21bd432886330171017600d838d066a103400d813f071a04ac0298335000e1d54034805d087631fc378837d00020d3c20080fd029e0dec05c801318923b4c0ea40b9a286391c23c819480bb001c02e4069866a1bd463f805d871a100463585e7047a0712020cd4504d9006e19a8007071a006c35d86f70de21bd4020805d047a0de402b834d069e3ea41bd810d0956259423b84a902a202e4065813a80bb0e341bf801b0dea1bc437b89b5066a001c1a68fa91cda4b448ee838d0aa205e2020c01b0dea0e3419a804100ba06441bf405d879e0f3441b80cc808300dc0ac401b871a0cd40038c83070a08f400d871d23ea31fc1108b568037320c1c68335070a0c1c003823d136a373c7bd811300ae006c0bc81710eaa048403084cb021a31fc0c088ed0fca00e436781551aaa269402e8211132a00341c687e504ba014c4128c490aa2141c586895b07a201a474782971e321134763804101c21efa0acc033004220dc1c6922f07961112029c053083610640118035006200dc19a838d039a235c073846c80a70e340294151800e1fd209ec4070b720932029c13d0f0e47bc8f680570eaa014c003823d0c320cd430d826905c229c4294828117b904f63c391ef23da015c3aa8053000e08f40e583351c62149c09e8cb3069904f600381a880a70cd466c8053070104b645c81b6800b1b2c2e1800480db01b41e9411d993a0fcc6a840f7a3ea06ac43b40e381c6048468640df8b2e2cfa06dc71d066e47d46c68223080d035e39b864f03e5027e4318f1d057902760428f768123095c043c39b00cd01a64ad88230592419a029c52705c1011e00681db01ba40bc67b878f25ee4d0c3d7809d0622080201dc00d0f6e3bec8ea92d124c6014c83891391eca01a48aa803b228612e4048876f0f5e011c8a8815902d63efc70f903f02c6037428980d1063a18741008cf722060afc1ee82eb064d011e20184e908e2117201dc06922aa4754029801f24c61edc0238087035a00ea043d1391eca45442748efb010e05447df915f0f1e344c9498caf200207940d2812d0aa6452c20284b50919021e7b28efb052240fa023d1d500a63d9401187b71df605640b58fbf207e47b428382ce807701a48ea80531eca4b4401d8023003a1edc77d91ef23da021c283804722a205640b58fbf059e40fa023d0711df617cc00080472206455429d809f207e05d40ee813d095e3444495409f9b8e054417f8e5080d34754029926325a2008c00f801d0f6e027c80b8068813f3d9489c8efb035a058c0da816b02a207ac80091511f7e068c0d282190aa615b48a5809f228611c42878d14813f07ac8f680cd1afe0f248964069801a47540298f6524c644e496890710076008c00e8021013e450c8f6852b0a3647bc2a58fbf22a217b4043806901ba13a41ad8a2b0002286c3c08213084e1cf204fd1d500a63d9493191390076007c00e80210f6e3bec20180d7207e034404f900103e2069410c8553229612cc1b4848c813f00343db8efb23aa008400e92632272014c7b280d7207e034420192d120e200ec06f80db22a205647df85e1013e0d5c3b58d85225a352c00040db89d223fa06bc16b22a213f49424091a6264bdc68c915102b206c47df408f9f4e056c865408d849e0d82045c3c1038502261e281c280e7074c6244057a5a20b4a006c8fd001a222c105400d801a01cc76680570faa0824045808f046a24841e082d1062a23f202bc00d01ae17d47d4805680e700343f887a501ae022404885f501b601cc4748641011a08fc1228f77024208d43f880db10a6063406b8089040e01f412a85390846096c4d3408d81ae40440468353066a01f2046c18d0412023404580fd024e23143dc83c3038206ea048c0910fe2036c3ea8209011601cc487900d11d1036e104808d011e0722048c7d50412) (ReplayFast.packedGroup 6 0x2b600a8019146d02a61e283c3000e2b7a050c9e3078201ae0038a0e802b194c19b871d0db209742fa81290496090c14781390dfe22248d98f1100d634f400a800280d72c041e28a32805f044444588530ca604a411a927b005e2e2c51883c3078e2f12017c335022222248d986530bea090c567871d1e2204e469e81e2804b172401982b30686014c0508de8801f003c1ab811f1799003e1ab8003001e18c437d863306ae0eb2007c00f06ae047c00186df0dfe0f546b6888b1112225433d87e7100200941f08be514260f0c8738a40804b1fc401289d3062a279c5208561051a14348d48a02804b0bc425e86532376077406c868b10e62134012802f00d60d72007c357023e02a408f86df0dfe225440088890fce224443083d50d0e35b44ce8a39078646ec1f081fd001e4bdc55382571dce0d7435a832f0eee1802054c63b154d004619b83b7127633a417380270021029618092c2813f0484281409d96261e4a02dc09d1142016a04ecbf7013a2a141ab85f30122016a04ec01b16650176003801b0005016e00d8bfb113601745fd801b00b5023e28e817e8107046c0ae407987662b9c1d8405d800e2e9c5fd8a850bea004c3188701112a200402e40138bea006c00383ad002501763ec8aee8017002c452405b80fa2fd2029c343156501462a18042808f160c436403d807a1b543248d2b008500f63248047007a34ac0274047a12e312c33a8b0c807b00f43249097161900f61e0872710021f64556403b862a06643ec4013807a1cb400c80090026000c36c825d198a139c8eb803b00a2014c9158895100201743ec80130db248ac44491b311221f1411a809d15de01a400093c721820a2c1a5816d061e0c6403c808f1e96409c02d874302823b6425c8513008d01760288013003200f4396803b00a6000c273805d013a432c034cac104ae2c2202ec6d901fe48aa029c25d0496090c009815f0a76014c4fe8a9504b21f62029ce39021e3f12028c05d0cf6004c42d8002807729f400c8013000633142dd842300762c7c5d58a251f22222c5ad882b004e36045d28043200a02ea01dc25d046a004c0018cc523ae139c322870111221f145e78b2717be095c228828b1176191412e80130006139c66291d7046a32ec12b84e506964f1c7a590cb011e0c3c0b6816f01ba248c0348689007500f60418051007a16ec47580530cf629f4034c069175619141ea408380a200f42dd88eb00a619ec02e8083007e0f5404ec63b0c8a2bc2041c013169e01a631d83d480bb2a141c483d480a300f42dd88eb00a619ec66291d700264afc00c8c4900a200640048aad003207e45868057862a0292028ccc5123216ec05992e50e3200640098baf14fe2cb489d84e511da3e4c5e084d90d9e12a4680403d8032004c0018bd3007a138402786d500320024009800303f231240288ab51dee2972028c01900a22b1c5888af30c7a02fa028c315239a006433a8c4a807b05dc02140198c9e1cdc003807f00ba006401e870f00ae4534028405d807a031c62a851b192d015e06583ed00a501462d3803d800e01fc02b803d0032193c39b87d1018e42ec6a98051257e017202bc03d0032193c39b87d1018e32642368051257e42ec6a98a8500ae0c7a02ec39b04fd00f632787370d561a7c3e880c7007a01741ac923a80bb006432787370d561a7c3e880c7007a01c410d839b0d821af406b8d230bd2498c121800700b6239c33383d307da127c1078965095204341c38ebb13a1006639b800b01520b64005c2470266017400582e7045e00641248167034d0066005805d06ee192404182e924c60b9c14689b9061e01a400c864f000e17d400d848507a6027483a8e4f215e09dc556409d98921b84802802b1e1a31ec5ce408381060ba43528cf281071294174869b1969002e02e800b05d223cc4a5869b0d4a04dc65a406980161634438405d801636e202bcaa905e61f32029c3270d55014696892630be1003600692a080830034758400f801a003a01dc00d08d100c60068fb6805f003482a402d801a33da012c00d0efd007600693e680370e3419a834d0036017c928401b804a004c184801b0fc618c400e86511e0e3c5400482470bc619b45fd80ad0e0222544008aef00a6015c11d401d8036004c31880250612088400e92d10eaa00bc19a86f50c121b3c7408f77073a006c0098631004a0c24110801d25a21d5419a86f50c121b3c7bb8e81046a00bc3f1846b005a41e407e803117ea091c4da8364806307bc01d9035180a1b8c24e402d800e00b4012826902261bd419a92d10eaa107c00d80130c620c24110801d0c121b3c7bb8e81046a00bc3f18d8900620d3c3f280fd17ea00ec81a881b180900ee0f786dd01da375c5f086bf17e100b637a8335004a4b443aa801b002618c41848221003a18243678f771d0200b2018c649031100b637a83350706004c01292d10eaa06cc13486150be60c24017801b069e10740a4802d0a4a0ecc4da879e805b1d5467d809f1c7640dc86a8ff7225e449489181d901aa21d200ec007012e00740168031013208f402092c3053a25ba017c0250fc6004c19a8007005e1f942378651047e091496886090eaa235c11e845e805f4944012801b066a00bc22f846f00be088493381cd027900be5428007047a253448a9149062a43e2012c3e524a2)))) (q (q (ReplayFast.packedGroup 6 0x24e41b809280f73cfc2b3406582260a4c1d3402780ca043c027843d10f203a42678cdd0e42009c6208ba90272122473a4065821e009c001804f00b6043c392813501b6190c00d80cf033a4024074885102421a42028c00f114d011e00380db021203f4077800b078603543ec87fd2192040402140419aaa1aaa008d03b0e1a413a007c04701d201041658003001e001c013805b01b600440328643046a043c09d8de68083013c007807b000e009c00a833701b600441db8247000601046c68da7008e03a402184c300b64b4432193c9105d011e007804705ca0cdc49d88370a1214d2023c0070022010416f80508083403c199860e801f001c02d82ad01d20ebc1818097051a01ec7a88027021e005400d83d90016075c001813d0b6219cc36980fd01de036c06783c3008e190c3728e09239a184c3f488ad037a166406c804105e2003a09ec6e110cd04ee07e83c301dd01ee03d9295027501ee09d8007027a07a419b838d07b20c340df807a827b07a4003820e8277001c0f4813b07a60f5c4da91dc827707a400390d7041d01ce44191cd19164d4c18781fb015601ca001c003188900f6001803c81e3000c07840938006024a05ec003017904e60018c48826f000c3a8413580062e62095c003090904a600181f8823f000c17d411d80062c3a08dc0030645044e00183248223000c771410f80063b52084c0031365041e0018b42820b000c5c340ff800630aa07ec00317a503d600189d481df000c51f40ed800627b2074c0031895039e0018b2c81c3000c59e40db80062ab206bc00315f503560018b0c819f000c5a940c780062b1a05cc003153902ce0018a7e8163000c54b409b8872026a057c3af1ba102b6267801481531c7419e86ce814b009c38b40a18b8225b406582b10bed0246217805a810f242c00a407d8e8e314c948406b8aea0052034c741002901760be8197075e1d2c3da405185ca183c19b83b71276009c3cf902a809744dc899855f1ff100b6016804b005a01444508c2680a329e412b85f306ae021c016404b80fe2c8a016cbc10007006c001401d856202c2009c5890029000e001801302020072009c05d000618c4009401d8e0222243f391b3112221843e2888b1056000c12e815f00ba1b6411a800700b600b400a801d0086150c05d8a7d01a62f3c593825700d60a2a00ec00300ba057c3808889236600b400a88951002222c3f7882b0bea1bec02d801d001209ac0288a550096274453184c309ee46ec0d78dc906e2159a016c25d0f1a335a00ec701112a200400185f504ba017437d82350012034c009837b10f200543ec870111121f9c8d98069278e0c641898ac1001f49146e49211097a165c2cd835d065e00b2001c07d0005003675282c280070034003801d0122028400781271d3614ec0018d2d03f640a40674003800e1bec00181c70122007400780a1163a0eec19840a18006073c007c00f1699024600e80070df6000c0e380910e0100760038bcc801b001c5e6800700b6000c37d81c7001a007436f86ff012322544008090803b028400386fb00b6000c0e3801d0232003496681fb1a59028605083c1160d02861dd80070df6016c00181c7003a073c067400d803a000c59c8a650e02150c44a88011e161f64006867b15860eec1b58b1c801b24c40d68c9b1e160f8c1f081dd097a0364178800c803b000c329800f13ea24c45948b3914ca16141e187010a86334444a8801014207fc0fe8c9b1e160f843ec84bd05e219e400e40a1801e1b644fa8105165102464888aa680df164c03780148117187c052407180e20292039c1d1052a0b9200ac07301ea0052039c073002a00246184073811601f400a8073001230ea039c073172200542c8808b1696001c5e58091160a02ac050850102fa455a050c0150122233c582409180e62e440038bcb01162d2c0488135235230fc146856118921cfc55240918fe21ff43ec8aa4811726d400a4073802a002461d808b01222c143d08bcb066e2a944da8b4b1e4a1cfc03940918f420ccc0e7408b802a022c4cd8029015601ec35480cd201e064c7a88f890f25022e7338014805f10ac02d4015805e30dc1cd80e3003600540228a8f166a02446064015953e0e6c00d801513e201140508066802b006c5a2808b002a161402d864307360d8c791805b184230d408e81071865022e618802f003230da017c02f0036047a017c05d0036001c017800f168d00be003801b0026034c3188a9f168a097411a85f5002a00bc5e1831515fd01ae23a89030c0100be380889510024f1c1f090f4802b00bc00a80a90786001c5e2402f81520f0c04580af01520f0c1e2806b073e005408f80ad23ea1c5c368802f179102b61c6811e8153022c0358015146228dc08f80a9078e283a054c3c113c6022c51b80151462047c08888892366273c320806b073e1c8c0548a35005e1002054c6d9055a1ce4951801081172284045800714660f0c5e3408b800e02b403580150e4a02a45078a31011618dc4f1807f13e202fc0848a348153001c056806b002a0f0c0548bc50c6e01fc59280bf02122f22056ca7b0786273a050c2571465005600a806b85f202841df806a8143001c5b04015815a005405040ad8152005600a83370bea091c0d384c7146a30fc1e183991791005600a80ad07860064057c0071795) (q (ReplayFast.packedGroup 6 0x4e40b988cb017100ce00186770da6002444c92910912057c08888590066471a015c855003a04a401380030da62abc06a40298052000c0ba80da805300a400e800f0012163400d83d30056329a01dc423013d00ae36380b7010a4752014c01d001e04ac0138447005200ac09c402f801202b42c686d300d205a42c9815f267619cc074402b8012000c00d83b902420d4c11a8de700ae03a2014c01d001e002444c85f302e6006c05e812d07a63b0408340238b1a2264056815f01f2057c0568060803b23bc004400b819616a2004c0070012018c00d80090016007401183ab0056033c59780ee8047002400583ab01fa013c0158591077601ca00ec0090016000c02186d50012013c015801d0036008c441935301fa473418780a30026033c0af8355222608fc122803a804700a4004401d805e03a436a8009009e00ac011802910da014c6e687e90ffa0072014c00f0051008e004800f004626d40954023809e00ac4648052803b036c13c8283279a039c37290928013035406d80fd0012013c01586b10daa0eac00e801b01c1007601f803d023d002602780fd0056007406b802300120eaa011c0b100561ac200ec04f01fa008c01586d510da220c3fe883d008e4a44244815f02f6035406d811113fe007403b40478272013c01580230012000c017801b038e0e4a004c009008d008e09480230235002e049800a80570144001867301d20174015859101560782015c04300e2006c02880030ce603a43908723005e01bc0158ed301de1b9403c8847116649142c980870986061403d805480df03a406787210e4601e441888b3017613ac037924480f30cac3ad87f724223f546d780f080bb014402e800280e30144001867701aa001c031c00f00ed015609c8051000616bc33980e901b6033c195871f0e46095c794835f0fd2164c1d4808680a30144003801b0126002c00e805501a604e407d80fd01aa033c18a810900ed0156049800b01d219d406a405180a203a433a80070126002c06a40518aa23b4c028801b000e077c069813908da015407890be80ab05cc07f40518aa23b4c02882b500fa006c00380d300e203ec1e98139215e458c12b8173020d01469728051048e092404d855880a316ec2df82410bb500ee0be80c702d204fc01c4035a2823fec2af913c801f00d4007879302ba21dc1528f2b019900de090800f1e5621dc15480350f26055419b8085141900d612f813b0266000c36980a902fa097c013805101d219cc0078877051a16c466680350aaa044444c804301b600bc0ba8dcc806b1abc2ad933a803b008c00e401f866e00da00ec71d006a0074948801b24de0eb200ec00701aa00d402a85bb106e1c7400e823512d604e406d801f01fa00ec067401d803a0cdc67491f50286006c086814d02ce475c29b8eeb2492342a02ac035014a01540018139004e018c07a81c301d9018e001813901aa009c04480da80bb19dc06a4055872e04a201ac0e9066e20dc013871d1132001c09480351d6a015400183ab023a16c402e8ce923ea018c2ac85c504660a3442e867b122618c46e6802f0085018e10a81de80bb03a438e8837066e00d402a80031132001c0948027046a379c0ba809680ab3ad46f985b91b1623b201ac007113204e406d801f003604a402a80e90cfa02fc01a405581d2009c1d5811d1dd1014e06080e8806f24ec92483b680671abc65b402981fa0eec03b40238012008612f8021018604e4019824d1fbd008612f8029006e029c01180210132164438e833708c23abc0a2805500c641e4653816d012100de0e985b4806701e4021808f0f42097c04c802901b2000c33b86d3004200cc01b80530566228c0ab817d0912017407588410782215446580b280f3399c12f8099005201e4266869d1912062c32a8147041901e612f802900f2172402982b3032605fa03cc25f0052028406880990caa032436486cd014e01e40c180828143097c04c80290142158494882b3092e03246e3812481d716046e140d984be0352061c25f022a00a2047c151011d02664608c78811f04f406c809901860314480808e81b3097c01480d922ee0edc1da86cb25c1036609e825f0052031c02980d90f82042c01c40d9827a03ac04781eb01b103ae09e80cd054607a486f8014818f05040ad81688153003c3c9408f82a204f40b5408b81d64922030c13700d5015e9488561089e022c862401f827205dc06d401d803a008c00f861700c215aa01ac0190252031c02b80e6803b0cdc9728035003a06e40ae80cc806b16ec08980a900e24b9401a8159031a0574047418d82260edc11182b1007203340ad8eeb02c5056608992e502861a0c10f8f97056203340ae815902c500d62dd811301524b9401a40fb8032036a01ac155006a00cc3c987c90ab203ea054c6f70151016e23a805a831311ec02d418188fe016a0bbc63d00b505d6321805a82e7114c02d41718aa6169a0b7c553254900562bb801482d715e400a41698af600520b1c57d0029057e24c801482bb067c00a415b893600520acc5a1002905560d0801482a3066c00a414189b6005209fc4dd002904f62c58014826f161c00a411389aa0052087c71b0029020e2c78082800b17140024109877631a2068c5c704590126068804880e301c427340939186024a06cc5a91ece169a04bc027026d) (ReplayFast.packedGroup 5 0x1441b800700363e6444e8223004a0d4443b830b0081007639b80028027000c39b84a9209900469218002801b000c1cd8003000a1c540018337001a1bb4236400d8e3a37fa002c003066e1c7400687070a9a37fc0018005001a1c3483c816102ca006c0038337029e1c741a68707003a077c0008709106e004c68582251dd615640088e8b02820b5c02d80348027000c006871d066e1c341a690790e0e00740b2800502c2490c00d8007029e077c00084550022004c0118e3a8027000c006870d20f20434921871d000e02bc00f8013194d0046003801b1f6a38f481c91372262076c28984b9006243ec0369122800b000c006870d20f205840b2810d0a9a006c00383370e3a0d34383801d03be1c2441b86cf23e232cc00285e31952488420f8021057e1cbc256808105ca0044057827a8047016c892401180061c3429d816305ae012c02d8011227a450477a80491ff50036001801b001a0e6c013400d80060064001833707360d3491c924301c6001c00d88370e3a008c57b82231a92156400687130366107c39684b0801b000c19b9239106e0e6c1a6801b000e490c0118af704461564382904d09520032013cf1720f2052c0a48d390139008e8ee8fd680430cdc1a68007003601b407b400d80061bb4377800c802300446f5401d89f206ca008c00300b60234008400f8736000a006c46d09420b52004c0e52439000e00481010012226400681110c7e00a400e801b02422114001800f07a647b48b240038036008400e80030252035433b800911320c5c00681110042009c00186d32675003600e8021004e00242c680031132043c0568023006e04a400d88371d9a077c11a8a870e52003475280390d7a1be43b1802510ee209c074830b1bce18c47a2402380061b4c0108027003a04ac01180e90ce6220442b85b10012163444c801b01b60c5c0198175005e40cc04a803b01a9008e0118008804300242c68899007a00b4010810f015a322490184371f72049c00d8123173e1ca400686f900560352010c0091132044431f80e9003a0084093801b03ea0f4c87480b501a900b601e80090046002444c81110c7e0084014801d056a01f48b2801b07a500a601680d5005200f62e78008805b00a40108003003a002444c803d027205cc0168105030e02e201ec0090052049c15f81231f72163c223801b14923c94394802b0d8a329c214402b846a000c15f80090042163c00e8c89240633bc750876306da108c25389270ce205f40748b8510a24d4c0328134805300a406a8029005603a400185b1003a04a401380db006705d40a9402b803a04a400480270006226401580d50066))) (q (q (ReplayFast.packedGroup 3 0x448c02281191ebe01342c981ad001e34e490c8fb301ba040c94991250f1e1dda007c0031a461b04366854d1a0a14ba004c003019603140b88013003e00448958023001e1bbc2a691290012046480b8d2305de14bc03a801c8013008c06580110042007c0b780091fed008e00f80668043032c3c990790262022a008c0070021007e0228002801f003c12b8d828027006c009401da5a2448c0c08e3a80373c8c00140118022000a009c003019605c406f912b000e00461e99079066e342c921808a801f165c54c400d801e045a002c00307360034002871d002600743888e8b05aa000c00e833707360d3483c805f0022) (ReplayFast.packedGroup 2 0x1a6400b400780120016003800507a500260028003001e038c00480cb002244a42a6800b0006003471d8019114211b4892805b224603cc254849f034605aa008c003001a001c00791dd019614ec0bc8f170e9d003e001800f22563c8c005400f8006348c36586c10d9a002409e9017021e164c035801510f6)) (q (ReplayFast.packedGroup 1 0x11b40039123030204ba003c0050002475c8924001800e09c40008005001a38ec0048189225a1a9c02c8aa88013001c2f982710002001400d846d21ba) (ReplayFast.packedGroup 0 0xc1cd800300fe000c0228003000a003471d8001224a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42108 : (runProg 6 (evenMask 217) (s42108,get4 s42108 0) p42108).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h48 h63 h64 h76 h84 h90 h94 h102 h104 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s42108 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R Z7360 u28 28),(R u1 Z4 1)⟩,⟨(R Z779 u12 12),(R (R Z4972 u48 48) u112 112),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1659,(R Z5698 u100 100),Z1659,Z1659⟩,⟨Z2637,(R Z6796 u28 28),Z2637,Z2637⟩⟩,⟨⟨Z164,Z3839,(R Z7568 u28 28),Z164⟩,⟨Z982,(R (R Z5128 u84 84) u100 100),Z982,Z982⟩,⟨Z1834,Z6040,Z1834,Z1834⟩,⟨Z2838,Z6887,Z2838,Z2838⟩⟩,⟨⟨Z458,(R Z4168 u84 84),(R Z7693 u28 28),Z458⟩,⟨(R u71 Z1167 71),Z5287,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2186 u122 122),Z6352,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7003 u31 31),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z605,Z4584,Z7802,Z605⟩,⟨Z1389,(R (R Z5552 u48 48) u112 112),Z1389,Z1389⟩,⟨(R u62 Z2354 62),Z6692,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3412,Z7161,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3666,Z7415,(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R (R (R Z4995 u48 48) u100 100) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,(R (R Z5789 u48 48) u112 112),Z1706,Z1706⟩,⟨Z2658,(R Z6819 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R Z270 u38 38),Z3876,(R Z7591 u28 28),(R Z270 u38 38)⟩,⟨Z1048,(R Z5167 u84 84),Z1048,Z1048⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6112,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6910,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z4227 u48 48) u112 112),Z7728,(R u90 (R u76 Z482 76) 90)⟩,⟨(R u120 Z1212 120),Z5433,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2223,Z6420,Z2223,Z2223⟩,⟨(R u62 Z3191 62),Z7046,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z644,(R (R Z4651 u48 48) u112 112),Z644,Z644⟩,⟨Z1464,(R Z5588 u100 100),Z1464,Z1464⟩,⟨Z2440,Z6727,Z2440,Z2440⟩,⟨Z3447,Z7219,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3737,(R Z7454 u31 31),(R u1 Z38 1)⟩,⟨Z897,Z5042,Z897,Z897⟩,⟨(R u102 Z1757 102),(R (R Z5838 u48 48) u112 112),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2681,(R Z6842 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u7 Z317 7),Z4056,Z7616,(R u7 Z317 7)⟩,⟨Z1077,(R (R Z5215 u48 48) u112 112),Z1077,Z1077⟩,⟨(R u57 Z2086 57),Z6204,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2957 121),Z6942,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z532,(R (R Z4395 u48 48) u112 112),(R Z7751 u28 28),Z532⟩,⟨(R u121 Z1277 121),Z5477,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2250,(R Z6496 u28 28),Z2250,Z2250⟩,⟨Z3319,(R Z7097 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z683,Z4716,Z683,Z683⟩,⟨(R u62 Z1515 62),Z5623,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u121 Z2544 121),Z6747,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3506,(R Z7259 u31 31),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3789,(R Z7502 u28 28),(R u65 Z70 65)⟩,⟨Z942,(R Z5094 u84 84),Z942,Z942⟩,⟨Z1789,Z5976,Z1789,Z1789⟩,⟨(R Z2743 u61 61),Z6863,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u1 Z398 1),Z4116,(R Z7650 u28 28),(R u1 Z398 1)⟩,⟨(R Z1123 u94 94),(R (R Z5240 u48 48) u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2136,Z6272,Z2136,Z2136⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6978,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4482 u100 100),(R Z7776 u31 31),(R u76 Z585 76)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5513,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2316 u61 61),(R Z6577 u31 31),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3352,(R Z7130 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z720 7),Z4928,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5668 u100 100),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2589,Z6773,Z2589,Z2589⟩,⟨Z3547,(R Z7310 u28 28),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3637,Z7377,(R u1 Z10 1)⟩,⟨Z787,(R Z4979 u100 100),Z787,Z787⟩,⟨(R u1 Z1672 1),Z5757,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2643,Z6806,Z2643,Z2643⟩⟩,⟨⟨Z194,Z3858,Z7577,Z194⟩,⟨(R Z992 u28 28),(R (R Z5133 u84 84) u100 100),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1871,Z6056,Z1871,Z1871⟩,⟨(R u63 Z2843 63),(R Z6891 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R Z4176 u84 84),(R Z7701 u31 31),(R (R Z466 u12 12) u26 26)⟩,⟨(R u71 Z1174 71),(R (R Z5293 u48 48) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2193,(R Z6368 u31 31),Z2193,Z2193⟩,⟨Z3114,Z7014,Z3114,Z3114⟩⟩,⟨⟨Z618,(R (R Z4596 u48 48) u112 112),Z7817,Z618⟩,⟨Z1393,(R (R Z5559 u48 48) u112 112),Z1393,Z1393⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6714,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3418,Z7172,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3707,Z7427,(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R (R Z5014 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1720,(R (R Z5798 u48 48) u112 112),Z1720,Z1720⟩,⟨Z2662,Z6823,Z2662,Z2662⟩⟩,⟨⟨(R u102 Z292 102),Z3880,(R Z7596 u28 28),(R u102 Z292 102)⟩,⟨Z1054,(R (R (R Z5173 u48 48) u84 84) u112 112),Z1054,Z1054⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6144,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u120 (R u104 Z2924 104) 120),(R Z6922 u28 28),(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R u90 Z486 90),Z4248,(R (R Z7737 u28 28) u31 31),(R u90 Z486 90)⟩,⟨Z1235,Z5437,Z1235,Z1235⟩,⟨Z2232,Z6440,Z2232,Z2232⟩,⟨(R u126 Z3195 126),(R Z7059 u31 31),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z650,(R (R Z4657 u48 48) u112 112),Z650,Z650⟩,⟨(R Z1472 u61 61),(R Z5592 u100 100),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R (R Z2452 u103 103) u112 112) u127 127),Z6731,(R (R (R Z2452 u103 103) u112 112) u127 127),(R (R (R Z2452 u103 103) u112 112) u127 127)⟩,⟨Z3458,(R Z7228 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3752,Z7462,(R u1 Z42 1)⟩,⟨Z909,(R Z5059 u84 84),Z909,Z909⟩,⟨Z1766,(R (R Z5845 u48 48) u112 112),Z1766,Z1766⟩,⟨(R u120 Z2693 120),(R Z6847 u28 28),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4076 u100 100),Z7622,(R u71 Z328 71)⟩,⟨Z1082,Z5222,Z1082,Z1082⟩,⟨(R u57 Z2095 57),Z6228,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2961 121),Z6953,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z573 76),Z4416,(R Z7756 u28 28),(R u76 Z573 76)⟩,⟨(R u90 Z1322 90),Z5484,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2271,Z6512,Z2271,Z2271⟩,⟨Z3323,Z7104,Z3323,Z3323⟩⟩,⟨⟨Z693,(R (R Z4909 u84 84) u100 100),Z693,Z693⟩,⟨Z1581,Z5628,Z1581,Z1581⟩,⟨(R u121 Z2551 121),(R Z6754 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3517,Z7270,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3803,Z7516,(R u7 (R u1 Z99 1) 7)⟩,⟨Z961,(R (R Z5103 u84 84) u100 100),Z961,Z961⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5992 u28 28),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2764,Z6868,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z415 65),(R Z4135 u84 84),(R Z7657 u31 31),(R u65 Z415 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5245,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2151,Z6296,Z2151,Z2151⟩,⟨(R u57 Z3033 57),Z6986,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4492 u100 100),(R Z7781 u31 31),(R u76 Z589 76)⟩,⟨Z1372,(R Z5522 u100 100),Z1372,Z1372⟩,⟨(R Z2321 u61 61),(R Z6596 u31 31),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3359,Z7145,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z739 71),Z4932,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1638,(R Z5675 u100 100),Z1638,Z1638⟩,⟨(R (R Z2607 u118 118) u122 122),Z6782,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3574,Z7325,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3645,Z7387,(R u1 Z14 1)⟩,⟨Z811,(R (R Z4984 u48 48) u112 112),Z811,Z811⟩,⟨(R u65 Z1692 65),(R (R Z5769 u48 48) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2647,Z6810,Z2647,Z2647⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3862,Z7582,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1028,(R (R (R Z5150 u48 48) u84 84) u112 112),Z1028,Z1028⟩,⟨(R Z1895 u38 38),Z6072,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u120 Z2858 120),Z6895,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u90 Z472 90),Z4204,Z7710,(R u90 Z472 90)⟩,⟨Z1184,Z5308,Z1184,Z1184⟩,⟨Z2202,Z6392,Z2202,Z2202⟩,⟨(R Z3119 u122 122),Z7021,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z626,(R (R Z4624 u48 48) u112 112),Z7827,Z626⟩,⟨(R u76 Z1426 76),Z5564,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6718,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3425,Z7182,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3715,Z7437,(R u65 Z30 65)⟩,⟨(R u65 Z856 65),Z5030,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1734 u38 38),(R (R Z5817 u48 48) u112 112),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2666,Z6831,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z304 7),Z3884,(R Z7603 u31 31),(R u7 Z304 7)⟩,⟨Z1064,(R Z5181 u84 84),Z1064,Z1064⟩,⟨(R (R u102 Z1975 102) u118 118),Z6172,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u57 Z2941 57),Z6928,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z517 u12 12),Z4345,(R Z7741 u28 28),(R Z517 u12 12)⟩,⟨(R u57 Z1253 57),(R Z5445 u100 100),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2237,(R Z6456 u28 28),Z2237,Z2237⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7072 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z654,(R (R Z4667 u48 48) u112 112),Z654,Z654⟩,⟨(R Z1495 u94 94),Z5608,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u57 Z2512 57),Z6737,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3472,Z7242,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3775,Z7472,(R u65 Z62 65)⟩,⟨Z918,(R Z5064 u84 84),Z918,Z918⟩,⟨Z1771,Z5858,Z1771,Z1771⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z6853 u31 31),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4094 u48 48) u112 112),Z7637,(R u7 Z336 7)⟩,⟨Z1097,(R (R Z5228 u48 48) u112 112),Z1097,Z1097⟩,⟨(R u121 Z2117 121),Z6244,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6963,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z577 76),Z4440,(R Z7764 u28 28),(R u76 Z577 76)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5490 u48 48) u112 112),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R (R Z2289 u100 100) u112 112),(R (R Z6536 u28 28) u31 31),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3327,Z7112,Z3327,Z3327⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4914 u48 48) u84 84) u112 112),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1600,(R (R Z5634 u48 48) u112 112),Z1600,Z1600⟩,⟨Z2566,Z6758,Z2566,Z2566⟩,⟨Z3524,Z7292,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3818,(R Z7529 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z968 u84 84),(R Z5110 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1820,Z6005,Z1820,Z1820⟩,⟨(R Z2770 u118 118),Z6878,(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4151 u84 84),Z7672,(R u65 Z424 65)⟩,⟨(R u7 Z1139 7),(R Z5253 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2162,(R Z6312 u28 28),Z2162,Z2162⟩,⟨(R u121 Z3048 121),(R (R Z6992 u28 28) u31 31),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4506 u100 100),(R Z7786 u31 31),(R u76 Z593 76)⟩,⟨Z1378,(R Z5527 u100 100),Z1378,Z1378⟩,⟨Z2336,Z6628,Z2336,Z2336⟩,⟨Z3376,Z7151,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z746 71),Z4958,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1642,(R Z5683 u100 100),Z1642,Z1642⟩,⟨(R (R Z2612 u118 118) u122 122),Z6786,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3591,(R Z7334 u31 31),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3656,(R Z7402 u31 31),(R u1 Z18 1)⟩,⟨(R u1 Z825 1),Z4989,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1700 65),Z5777,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2652,Z6815,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3868,Z7587,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1041,(R (R (R Z5158 u48 48) u84 84) u112 112),Z1041,Z1041⟩,⟨(R u102 Z1905 102),Z6096,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u120 (R u104 Z2910 104) 120),Z6900,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4221,Z7719,(R u90 (R u76 Z478 76) 90)⟩,⟨Z1199,Z5423,Z1199,Z1199⟩,⟨Z2217,Z6408,Z2217,Z2217⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7026,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z632,Z4636,Z7838,Z632⟩,⟨(R u90 Z1433 90),(R (R Z5570 u48 48) u112 112),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u63 Z2415 63),(R Z6722 u31 31),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3441,Z7200,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3725,(R Z7445 u28 28),(R u65 Z34 65)⟩,⟨Z877,(R (R Z5036 u48 48) u112 112),Z877,Z877⟩,⟨(R u102 Z1744 102),Z5823,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2674,Z6837,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z310 7),(R Z3903 u84 84),Z7610,(R u7 Z310 7)⟩,⟨Z1073,Z5209,Z1073,Z1073⟩,⟨(R u7 Z1995 7),Z6188,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6936 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u76 Z523 76),Z4364,(R Z7746 u28 28),(R u76 Z523 76)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5467,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2241,Z6472,Z2241,Z2241⟩,⟨(R u126 Z3303 126),Z7078,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z667,Z4688,Z667,Z667⟩,⟨Z1499,Z5613,Z1499,Z1499⟩,⟨(R u121 Z2535 121),Z6742,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3500,(R Z7251 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3782,(R Z7491 u28 28),(R u65 Z66 65)⟩,⟨Z928,(R Z5068 u84 84),Z928,Z928⟩,⟨Z1779,Z5960,Z1779,Z1779⟩,⟨Z2726,Z6857,Z2726,Z2726⟩⟩,⟨⟨(R u7 Z342 7),Z4100,(R Z7645 u28 28),(R u7 Z342 7)⟩,⟨Z1103,(R Z5235 u100 100),Z1103,Z1103⟩,⟨(R u121 Z2125 121),(R Z6256 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6969,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u76 Z581 76),Z4464,(R Z7768 u28 28),(R u76 Z581 76)⟩,⟨Z1355,Z5504,Z1355,Z1355⟩,⟨Z2304,(R Z6564 u28 28),Z2304,Z2304⟩,⟨Z3337,Z7121,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z707 7),Z4923,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1604 u127 127),(R Z5664 u100 100),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2582,Z6766,Z2582,Z2582⟩,⟨Z3531,Z7300,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z157,Z3830,Z7546,Z157⟩,⟨Z974,(R Z5118 u84 84),Z974,Z974⟩,⟨Z1827,Z6024,Z1827,Z1827⟩,⟨(R (R Z2795 u38 38) u56 56),Z6883,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4160 u84 84),(R (R Z7688 u28 28) u31 31),(R u65 Z431 65)⟩,⟨(R u71 Z1158 71),Z5273,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2177,Z6328,Z2177,Z2177⟩,⟨(R Z3069 u127 127),(R Z6997 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z4564 u48 48) u112 112),(R Z7796 u31 31),(R u76 Z597 76)⟩,⟨Z1385,(R (R Z5544 u48 48) u112 112),Z1385,Z1385⟩,⟨Z2345,Z6652,Z2345,Z2345⟩,⟨Z3385,Z7156,Z3385,Z3385⟩⟩,⟨⟨Z754,(R Z4967 u100 100),Z754,Z754⟩,⟨(R Z1653 u94 94),(R (R (R Z5689 u48 48) u100 100) u112 112),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2623,Z6792,Z2623,Z2623⟩,⟨Z3613,(R Z7354 u28 28),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R Z7364 u31 31),(R u1 Z5 1)⟩,⟨(R (R Z780 u12 12) u48 48),Z4973,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u1 Z1663 1),(R Z5700 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2638,Z6799,Z2638,Z2638⟩⟩,⟨⟨(R Z165 u12 12),Z3840,Z7571,(R Z165 u12 12)⟩,⟨Z983,(R (R Z5129 u84 84) u100 100),Z983,Z983⟩,⟨Z1838,Z6044,Z1838,Z1838⟩,⟨(R u63 Z2839 63),Z6888,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4170 u84 84),(R Z7695 u28 28),(R (R Z461 u12 12) u26 26)⟩,⟨(R u71 Z1169 71),Z5288,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2187 u122 122),Z6356,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7006 u31 31),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z606,Z4590,Z7806,Z606⟩,⟨Z1390,Z5554,Z1390,Z1390⟩,⟨(R u62 Z2358 62),Z6704,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3413,Z7162,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3668,Z7416,(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R Z4996 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,Z5792,Z1712,Z1712⟩,⟨Z2659,(R Z6820 u31 31),Z2659,Z2659⟩⟩,⟨⟨(R Z271 u38 38),Z3877,(R Z7593 u28 28),(R Z271 u38 38)⟩,⟨Z1049,(R Z5168 u84 84),Z1049,Z1049⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6120,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u120 (R u104 Z2921 104) 120),Z6911,(R u120 (R u104 Z2921 104) 120),(R u120 (R u104 Z2921 104) 120)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4228 u48 48) u112 112),(R (R Z7733 u28 28) u31 31),(R u90 Z483 90)⟩,⟨(R u120 Z1217 120),Z5434,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2224,Z6424,Z2224,Z2224⟩,⟨(R u62 Z3192 62),Z7047,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z646,(R (R Z4652 u48 48) u112 112),Z646,Z646⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5589 u100 100),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R (R (R Z2448 u103 103) u112 112) u127 127),Z6728,(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R (R Z2448 u103 103) u112 112) u127 127)⟩,⟨Z3451,Z7220,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3738,(R Z7455 u31 31),(R u1 Z39 1)⟩,⟨(R u90 Z899 90),Z5047,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1758,(R (R Z5839 u48 48) u112 112),Z1758,Z1758⟩,⟨Z2682,(R Z6844 u28 28),Z2682,Z2682⟩⟩,⟨⟨(R u71 Z324 71),Z4064,Z7619,(R u71 Z324 71)⟩,⟨Z1078,Z5216,Z1078,Z1078⟩,⟨(R u57 Z2089 57),Z6208,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2958 121),Z6944,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z535,(R (R Z4396 u48 48) u112 112),(R Z7752 u28 28),Z535⟩,⟨(R u121 Z1279 121),Z5479,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2256,(R Z6500 u31 31),Z2256,Z2256⟩,⟨Z3320,Z7099,Z3320,Z3320⟩⟩,⟨⟨Z685,(R Z4904 u84 84),Z685,Z685⟩,⟨(R u62 Z1516 62),(R (R Z5625 u48 48) u112 112),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u121 Z2547 121),Z6748,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3510,Z7265,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,Z7506,(R u65 Z71 65)⟩,⟨Z943,(R (R (R Z5095 u48 48) u84 84) u112 112),Z943,Z943⟩,⟨Z1790,Z5980,Z1790,Z1790⟩,⟨(R Z2744 u61 61),Z6865,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4121 u84 84),(R Z7651 u28 28),(R u1 Z401 1)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5241,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2141,Z6284,Z2141,Z2141⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6982 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4484 u100 100),(R Z7778 u31 31),(R u76 Z586 76)⟩,⟨(R Z1365 u28 28),(R (R Z5514 u48 48) u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2318 u61 61),(R Z6580 u31 31),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3353,(R Z7131 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z723 7),Z4929,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z5670 u100 100),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨Z2590,Z6777,Z2590,Z2590⟩,⟨Z3548,Z7314,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3641,Z7379,(R u1 Z11 1)⟩,⟨(R u76 Z790 76),Z4981,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u1 Z1677 1),(R (R Z5761 u48 48) u112 112),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2644,Z6807,Z2644,Z2644⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3859,(R Z7578 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z994 u28 28),(R (R Z5134 u84 84) u100 100),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1885,Z6060,Z1885,Z1885⟩,⟨(R Z2848 u56 56),(R Z6892 u31 31),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4182 u84 84),(R Z7703 u31 31),(R u76 Z467 76)⟩,⟨(R u71 Z1175 71),(R (R Z5294 u48 48) u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2194,Z6372,Z2194,Z2194⟩,⟨Z3116,Z7016,Z3116,Z3116⟩⟩,⟨⟨Z620,Z4599,Z7819,Z620⟩,⟨(R u90 Z1421 90),Z5560,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u126 Z2384 126),Z6715,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3420,(R Z7178 u28 28),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3708,Z7428,(R u65 Z27 65)⟩,⟨(R u65 Z851 65),Z5015,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1726,(R (R Z5800 u48 48) u112 112),Z1726,Z1726⟩,⟨Z2663,Z6827,Z2663,Z2663⟩⟩,⟨⟨(R u102 Z293 102),Z3881,(R Z7598 u31 31),(R u102 Z293 102)⟩,⟨Z1056,(R (R (R Z5174 u48 48) u84 84) u112 112),Z1056,Z1056⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6148,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u120 (R Z2926 u118 118) 120),(R Z6923 u31 31),(R u120 (R Z2926 u118 118) 120),(R u120 (R Z2926 u118 118) 120)⟩⟩,⟨⟨Z493,(R Z4322 u100 100),(R (R Z7738 u28 28) u31 31),Z493⟩,⟨(R u57 Z1248 57),Z5438,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2233,Z6444,Z2233,Z2233⟩,⟨(R u126 Z3198 126),Z7060,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z651,(R (R Z4659 u48 48) u112 112),Z651,Z651⟩,⟨Z1484,(R Z5593 u100 100),Z1484,Z1484⟩,⟨(R (R Z2453 u103 103) u127 127),Z6732,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3469,Z7232,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3754,Z7466,(R u1 Z43 1)⟩,⟨(R u90 Z910 90),(R Z5060 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1767,(R (R Z5848 u48 48) u112 112),Z1767,Z1767⟩,⟨Z2694,(R Z6849 u31 31),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z330 71),Z4082,Z7628,(R u71 Z330 71)⟩,⟨Z1086,Z5225,Z1086,Z1086⟩,⟨Z2105,Z6232,Z2105,Z2105⟩,⟨(R u121 Z2962 121),Z6955,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4422 u100 100),(R Z7757 u28 28),(R u76 Z574 76)⟩,⟨(R u90 Z1328 90),Z5486,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u76 Z2272 76),Z6524,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3324,Z7105,Z3324,Z3324⟩⟩,⟨⟨Z696,(R Z4911 u84 84),Z696,Z696⟩,⟨Z1582,Z5630,Z1582,Z1582⟩,⟨Z2560,(R Z6755 u31 31),Z2560,Z2560⟩,⟨Z3519,Z7274,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3805,Z7518,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z964 u84 84),(R Z5105 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5996 u31 31),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R Z2766 u118 118),Z6870,(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4136 u84 84),Z7665,(R u65 Z418 65)⟩,⟨Z1129,(R Z5248 u100 100),Z1129,Z1129⟩,⟨Z2157,Z6300,Z2157,Z2157⟩,⟨(R u57 Z3034 57),Z6988,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4494 u100 100),(R Z7783 u31 31),(R u76 Z590 76)⟩,⟨Z1373,(R Z5523 u100 100),Z1373,Z1373⟩,⟨Z2323,(R Z6600 u31 31),Z2323,Z2323⟩,⟨Z3372,Z7146,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z740 71),Z4933,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1639,(R Z5676 u100 100),Z1639,Z1639⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z6783 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3575,Z7326,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3647,Z7398,(R u1 Z15 1)⟩,⟨(R u1 Z814 1),Z4985,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R (R Z5770 u48 48) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2648,Z6811,Z2648,Z2648⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3863,Z7584,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1032,(R Z5151 u84 84),Z1032,Z1032⟩,⟨Z1897,Z6076,Z1897,Z1897⟩,⟨Z2864,Z6897,Z2864,Z2864⟩⟩,⟨⟨Z473,(R Z4206 u100 100),Z7712,Z473⟩,⟨Z1187,Z5418,Z1187,Z1187⟩,⟨Z2207,Z6396,Z2207,Z2207⟩,⟨(R Z3120 u122 122),Z7023,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z628,Z4627,Z7828,Z628⟩,⟨Z1427,(R (R Z5566 u48 48) u112 112),Z1427,Z1427⟩,⟨Z2401,Z6719,Z2401,Z2401⟩,⟨Z3427,Z7194,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,Z7438,(R u65 Z31 65)⟩,⟨Z859,Z5031,Z859,Z859⟩,⟨(R Z1735 u38 38),(R (R Z5818 u48 48) u112 112),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2668,Z6832,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z305 7),Z3886,Z7605,(R u7 Z305 7)⟩,⟨Z1067,(R Z5185 u84 84),Z1067,Z1067⟩,⟨(R u7 Z1990 7),Z6176,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),Z6932,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z518 u12 12),Z4348,(R Z7742 u28 28),(R Z518 u12 12)⟩,⟨(R u57 Z1254 57),(R (R (R Z5447 u48 48) u100 100) u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2238,(R Z6460 u31 31),Z2238,Z2238⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7073 u31 31),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z656,(R (R Z4668 u48 48) u112 112),Z656,Z656⟩,⟨(R Z1496 u94 94),(R (R Z5610 u48 48) u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u57 Z2518 57),(R Z6738 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3489,(R (R Z7248 u28 28) u31 31),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3776,Z7475,(R u65 Z63 65)⟩,⟨Z919,(R Z5065 u84 84),Z919,Z919⟩,⟨Z1773,Z5886,Z1773,Z1773⟩,⟨Z2719,(R Z6854 u31 31),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4095 u48 48) u112 112),Z7639,(R u7 Z337 7)⟩,⟨Z1098,Z5229,Z1098,Z1098⟩,⟨(R u121 Z2119 121),Z6245,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6964,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4442 u48 48) u112 112),(R Z7765 u28 28),(R u76 Z578 76)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5492 u48 48) u112 112),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2295,(R Z6544 u28 28),Z2295,Z2295⟩,⟨Z3328,Z7116,Z3328,Z3328⟩⟩,⟨⟨(R Z703 u94 94),(R Z4915 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1601 u127 127),(R (R Z5636 u48 48) u112 112),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2572,Z6760,Z2572,Z2572⟩,⟨Z3525,Z7293,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3823,(R Z7533 u31 31),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,(R Z5111 u84 84),Z969,Z969⟩,⟨Z1821,Z6008,Z1821,Z1821⟩,⟨(R u62 Z2777 62),Z6879,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4154 u84 84),Z7675,(R u65 Z427 65)⟩,⟨(R u7 Z1141 7),(R Z5256 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2164,(R Z6316 u31 31),Z2164,Z2164⟩,⟨(R u121 Z3058 121),(R Z6993 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z594 76),Z4554,(R Z7791 u31 31),(R u76 Z594 76)⟩,⟨Z1379,(R Z5528 u100 100),Z1379,Z1379⟩,⟨Z2339,Z6632,Z2339,Z2339⟩,⟨Z3378,Z7152,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4959 u48 48) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1649,(R Z5685 u100 100),Z1649,Z1649⟩,⟨Z2613,Z6787,Z2613,Z2613⟩,⟨Z3593,Z7337,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,Z7405,(R u65 Z19 65)⟩,⟨(R u1 Z827 1),(R Z4992 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1701 65),Z5779,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2655,Z6816,Z2655,Z2655⟩⟩,⟨⟨Z247,Z3873,(R (R Z7588 u28 28) u31 31),Z247⟩,⟨Z1044,(R Z5161 u84 84),Z1044,Z1044⟩,⟨Z1914,Z6100,Z1914,Z1914⟩,⟨(R u120 Z2911 120),(R Z6907 u28 28),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u76 Z479 76),Z4223,Z7720,(R u76 Z479 76)⟩,⟨Z1203,(R (R Z5424 u48 48) u112 112),Z1203,Z1203⟩,⟨Z2220,(R Z6409 u28 28),Z2220,Z2220⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7034,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z635,Z4644,Z7842,Z635⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5577,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u63 Z2417 63),Z6723,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3443,(R Z7205 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z35,Z3729,(R Z7446 u28 28),Z35⟩,⟨(R Z885 u26 26),(R (R Z5037 u48 48) u112 112),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1746,Z5826,Z1746,Z1746⟩,⟨Z2675,(R (R Z6839 u28 28) u31 31),Z2675,Z2675⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z3947 u48 48) u112 112),Z7611,(R u7 Z314 7)⟩,⟨Z1074,(R Z5210 u100 100),Z1074,Z1074⟩,⟨(R u7 Z1996 7),Z6192,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2954 121),(R Z6937 u31 31),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4376 u100 100),(R Z7747 u28 28),(R u76 Z525 76)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5469,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2242,Z6484,Z2242,Z2242⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7080,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z677,Z4696,Z677,Z677⟩,⟨(R u62 Z1504 62),(R (R Z5618 u48 48) u112 112),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u121 Z2538 121),Z6744,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3501,(R Z7253 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3783,Z7495,(R u65 Z67 65)⟩,⟨Z938,(R Z5069 u84 84),Z938,Z938⟩,⟨Z1782,Z5964,Z1782,Z1782⟩,⟨Z2735,Z6859,Z2735,Z2735⟩⟩,⟨⟨Z387,Z4102,(R Z7646 u28 28),Z387⟩,⟨Z1105,Z5237,Z1105,Z1105⟩,⟨(R u121 Z2126 121),(R Z6260 u31 31),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3020 57),(R Z6972 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4474 u100 100),(R Z7769 u31 31),(R u76 Z582 76)⟩,⟨Z1361,(R Z5509 u100 100),Z1361,Z1361⟩,⟨Z2306,(R Z6568 u28 28),Z2306,Z2306⟩,⟨Z3339,Z7122,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z710 7),Z4924,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1605 u127 127),(R (R (R Z5665 u48 48) u100 100) u112 112),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2584,(R Z6769 u28 28),Z2584,Z2584⟩,⟨Z3534,Z7301,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z160,Z3833,Z7548,Z160⟩,⟨Z976,(R Z5119 u84 84),Z976,Z976⟩,⟨Z1828,Z6028,Z1828,Z1828⟩,⟨Z2825,Z6884,Z2825,Z2825⟩⟩,⟨⟨Z436,(R (R (R Z4162 u48 48) u84 84) u112 112),(R Z7689 u28 28),Z436⟩,⟨(R u71 Z1161 71),Z5275,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2180,Z6340,Z2180,Z2180⟩,⟨Z3071,(R Z6999 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z598 76),Z4567,Z7797,(R u76 Z598 76)⟩,⟨Z1386,Z5546,Z1386,Z1386⟩,⟨Z2346,Z6664,Z2346,Z2346⟩,⟨Z3386,Z7157,Z3386,Z3386⟩⟩,⟨⟨Z758,Z4969,Z758,Z758⟩,⟨(R Z1654 u94 94),(R (R (R Z5691 u48 48) u100 100) u112 112),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2632,Z6793,Z2632,Z2632⟩,⟨Z3614,(R Z7355 u28 28),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,Z7370,(R u1 Z6 1)⟩,⟨(R (R Z783 u12 12) u48 48),Z4975,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u1 Z1666 1),(R Z5703 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2640,Z6800,Z2640,Z2640⟩⟩,⟨⟨(R Z166 u12 12),Z3841,Z7572,(R Z166 u12 12)⟩,⟨Z986,(R (R (R (R Z5131 u48 48) u84 84) u100 100) u112 112),Z986,Z986⟩,⟨(R Z1839 u40 40),Z6048,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u63 Z2840 63),Z6889,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4171 u84 84),(R Z7696 u28 28),(R Z462 u12 12)⟩,⟨(R u71 Z1171 71),Z5290,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2188 u122 122),Z6360,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3102,Z7009,Z3102,Z3102⟩⟩,⟨⟨Z609,(R (R Z4594 u48 48) u112 112),Z7813,Z609⟩,⟨Z1391,Z5555,Z1391,Z1391⟩,⟨(R u62 Z2367 62),Z6708,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3415,Z7168,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3670,Z7417,(R u65 Z24 65)⟩,⟨(R u65 Z845 65),(R Z4997 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1714,(R (R Z5796 u48 48) u112 112),Z1714,Z1714⟩,⟨Z2660,Z6821,Z2660,Z2660⟩⟩,⟨⟨(R Z272 u38 38),Z3878,(R Z7594 u28 28),(R Z272 u38 38)⟩,⟨Z1051,(R Z5170 u84 84),Z1051,Z1051⟩,⟨(R u102 Z1955 102),Z6124,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u120 Z2922 120),Z6915,(R u120 Z2922 120),(R u120 Z2922 120)⟩⟩,⟨⟨Z484,Z4233,(R (R Z7734 u28 28) u31 31),Z484⟩,⟨(R u120 Z1223 120),Z5435,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2226,Z6425,Z2226,Z2226⟩,⟨(R u62 Z3193 62),Z7051,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z647,(R (R Z4654 u48 48) u112 112),Z647,Z647⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5590 u100 100),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R (R Z2449 u103 103) u112 112),Z6729,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3452,Z7221,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,(R Z7459 u31 31),(R u1 Z40 1)⟩,⟨(R u90 Z907 90),Z5052,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1762 u100 100),(R (R Z5841 u48 48) u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2686,(R Z6845 u28 28),Z2686,Z2686⟩⟩,⟨⟨(R u71 Z325 71),Z4067,Z7620,(R u71 Z325 71)⟩,⟨Z1079,Z5218,Z1079,Z1079⟩,⟨(R u57 Z2091 57),Z6212,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2959 121),Z6948,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z538,Z4399,(R Z7753 u28 28),Z538⟩,⟨(R u121 Z1280 121),(R (R Z5481 u48 48) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2264 u12 12) u48 48),Z6504,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3321,Z7100,Z3321,Z3321⟩⟩,⟨⟨Z687,(R Z4906 u84 84),Z687,Z687⟩,⟨(R u62 Z1520 62),Z5626,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u121 Z2548 121),Z6749,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3512,Z7266,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z88,Z3800,Z7508,Z88⟩,⟨Z954,(R Z5096 u84 84),Z954,Z954⟩,⟨Z1791,Z5984,Z1791,Z1791⟩,⟨(R Z2745 u61 61),Z6866,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4123 u84 84),(R Z7654 u31 31),(R u1 Z402 1)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5242,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2145,Z6288,Z2145,Z2145⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6984,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u76 Z587 76),(R (R (R Z4486 u48 48) u100 100) u112 112),(R Z7779 u31 31),(R u76 Z587 76)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5515,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R Z2319 u61 61),(R Z6588 u31 31),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3355,(R Z7135 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4930 u48 48) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R (R Z5673 u48 48) u100 100) u112 112),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2596,Z6780,Z2596,Z2596⟩,⟨Z3550,(R Z7322 u28 28),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,Z7385,(R u1 Z12 1)⟩,⟨(R u76 Z796 76),Z4982,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u1 Z1678 1),Z5763,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2645,(R Z6808 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3860,(R Z7579 u31 31),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,(R (R Z5136 u84 84) u100 100),Z1023,Z1023⟩,⟨(R Z1893 u38 38),(R Z6064 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u120 Z2852 120),Z6893,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4184 u84 84),Z7706,(R u90 (R u76 Z469 76) 90)⟩,⟨Z1177,(R (R Z5296 u48 48) u112 112),Z1177,Z1177⟩,⟨Z2196,Z6376,Z2196,Z2196⟩,⟨Z3117,Z7018,Z3117,Z3117⟩⟩,⟨⟨Z621,(R (R Z4622 u48 48) u112 112),Z7821,Z621⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5561,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6716,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3422,Z7180,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3710,Z7432,(R u65 Z28 65)⟩,⟨(R u65 Z853 65),Z5023,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1727,Z5802,Z1727,Z1727⟩,⟨Z2664,(R Z6829 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R Z294 u72 72),Z3882,(R Z7599 u31 31),(R Z294 u72 72)⟩,⟨Z1058,(R (R (R Z5176 u48 48) u84 84) u112 112),Z1058,Z1058⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6160,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u57 Z2939 57),Z6925,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4343 u48 48) u112 112),(R (R Z7739 u28 28) u31 31),(R Z514 u12 12)⟩,⟨(R u57 Z1250 57),Z5441,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2235,Z6448,Z2235,Z2235⟩,⟨(R u126 Z3202 126),Z7062,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z652,(R (R Z4660 u48 48) u112 112),Z652,Z652⟩,⟨Z1485,(R Z5594 u100 100),Z1485,Z1485⟩,⟨Z2507,Z6733,Z2507,Z2507⟩,⟨Z3470,Z7240,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,Z7468,(R u1 Z44 1)⟩,⟨(R Z913 u84 84),(R (R Z5061 u84 84) u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1768,Z5853,Z1768,Z1768⟩,⟨(R u120 Z2697 120),(R Z6850 u31 31),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),Z4086,(R Z7633 u28 28),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨Z1088,Z5226,Z1088,Z1088⟩,⟨(R u121 Z2112 121),Z6236,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2963 121),Z6960,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4424 u100 100),(R Z7758 u28 28),(R u76 Z575 76)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5488 u48 48) u112 112),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u76 Z2278 76),Z6528,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3325,Z7106,Z3325,Z3325⟩⟩,⟨⟨(R Z699 u94 94),(R Z4912 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1590,(R (R Z5632 u48 48) u112 112),Z1590,Z1590⟩,⟨Z2561,Z6756,Z2561,Z2561⟩,⟨Z3521,Z7276,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3806,Z7520,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z966 u84 84),(R Z5107 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1816 u100 100) u103 103),Z6000,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R Z2767 u118 118),Z6871,(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4142 u84 84) u100 100),Z7667,(R u65 Z421 65)⟩,⟨(R u7 Z1132 7),(R Z5249 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2159,Z6304,Z2159,Z2159⟩,⟨(R u121 Z3046 121),Z6989,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4496 u100 100),(R Z7784 u31 31),(R u76 Z591 76)⟩,⟨Z1374,(R Z5524 u100 100),Z1374,Z1374⟩,⟨Z2325,Z6604,Z2325,Z2325⟩,⟨Z3373,Z7148,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z742 71),Z4935,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1640,(R Z5678 u100 100),Z1640,Z1640⟩,⟨(R Z2610 u122 122),(R Z6784 u31 31),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3579,Z7329,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3649,Z7399,(R u1 Z16 1)⟩,⟨(R u1 Z817 1),Z4986,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),(R (R Z5772 u48 48) u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2649,Z6812,Z2649,Z2649⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3864,Z7585,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1034,(R Z5152 u84 84),Z1034,Z1034⟩,⟨(R u102 Z1902 102),Z6080,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R Z2877 u103 103) u127 127),Z6898,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4208 u100 100),Z7714,(R u90 Z476 90)⟩,⟨Z1193,(R Z5419 u100 100),Z1193,Z1193⟩,⟨Z2210,Z6400,Z2210,Z2210⟩,⟨(R Z3121 u122 122),Z7024,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z629,Z4630,Z7830,Z629⟩,⟨(R u76 Z1430 76),(R (R Z5567 u48 48) u112 112),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2412,Z6720,Z2412,Z2412⟩,⟨Z3428,Z7195,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,Z7442,(R u65 Z32 65)⟩,⟨Z864,Z5032,Z864,Z864⟩,⟨(R Z1737 u38 38),(R (R Z5819 u48 48) u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2669,Z6833,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z306 7),Z3898,Z7606,(R u7 Z306 7)⟩,⟨Z1070,(R Z5188 u84 84),Z1070,Z1070⟩,⟨(R u7 Z1992 7),Z6180,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),Z6933,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z519,Z4352,(R Z7744 u28 28),Z519⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5465,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2239,Z6464,Z2239,Z2239⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z7075,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z657,Z4674,Z657,Z657⟩,⟨(R Z1497 u94 94),Z5611,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u57 Z2521 57),Z6740,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3491,(R Z7249 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3778,Z7477,(R u65 Z64 65)⟩,⟨Z922,(R (R (R Z5066 u48 48) u84 84) u112 112),Z922,Z922⟩,⟨Z1776,(R Z5918 u31 31),Z1776,Z1776⟩,⟨Z2722,(R Z6855 u31 31),Z2722,Z2722⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4096 u48 48) u112 112),(R (R Z7643 u28 28) u31 31),(R u7 Z339 7)⟩,⟨Z1101,Z5231,Z1101,Z1101⟩,⟨(R u121 Z2121 121),Z6248,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6965,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4443 u48 48) u112 112),(R Z7766 u28 28),(R u76 Z579 76)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5495,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2297,(R Z6548 u28 28),Z2297,Z2297⟩,⟨Z3331,(R Z7118 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R Z704 u94 94),(R Z4919 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1602 u127 127),Z5639,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2576,Z6762,Z2576,Z2576⟩,⟨Z3528,(R Z7297 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3824,(R Z7535 u31 31),(R u71 (R u65 Z127 65) 71)⟩,⟨Z971,(R Z5113 u84 84),Z971,Z971⟩,⟨Z1822,Z6016,Z1822,Z1822⟩,⟨(R u62 Z2781 62),Z6880,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4156 u84 84),Z7676,(R u65 Z428 65)⟩,⟨(R u7 Z1145 7),(R (R Z5270 u48 48) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2169,Z6320,Z2169,Z2169⟩,⟨(R u121 Z3059 121),(R Z6994 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4561 u48 48) u112 112),(R Z7792 u31 31),(R u76 Z595 76)⟩,⟨Z1381,(R Z5530 u100 100),Z1381,Z1381⟩,⟨Z2342,Z6644,Z2342,Z2342⟩,⟨Z3382,Z7154,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z749 71),Z4960,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1651,(R (R (R Z5687 u48 48) u100 100) u112 112),Z1651,Z1651⟩,⟨Z2619,Z6790,Z2619,Z2619⟩,⟨Z3595,Z7347,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3663,Z7412,(R u65 Z20 65)⟩,⟨(R u1 Z828 1),(R Z4993 u100 100),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1703 65),Z5781,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2656,Z6817,Z2656,Z2656⟩⟩,⟨⟨Z268,Z3874,(R Z7589 u28 28),Z268⟩,⟨Z1046,(R Z5163 u84 84),Z1046,Z1046⟩,⟨(R Z1923 u103 103),Z6104,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u120 (R u104 Z2912 104) 120),(R Z6908 u31 31),(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R Z4225 u48 48) u112 112),Z7721,(R u90 (R u76 Z480 76) 90)⟩,⟨(R Z1205 u56 56),Z5425,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2221,(R Z6412 u28 28),Z2221,Z2221⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7043 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z637,(R (R Z4649 u48 48) u112 112),Z7849,Z637⟩,⟨(R u76 Z1439 76),Z5579,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u63 Z2420 63),Z6724,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3445,Z7209,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R Z7447 u28 28),(R u1 Z36 1)⟩,⟨Z887,(R (R Z5038 u48 48) u112 112),Z887,Z887⟩,⟨(R u102 Z1755 102),Z5828,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2676,(R Z6840 u28 28),Z2676,Z2676⟩⟩,⟨⟨(R u7 Z315 7),(R Z4050 u84 84),Z7612,(R u7 Z315 7)⟩,⟨Z1075,Z5212,Z1075,Z1075⟩,⟨(R u7 Z1997 7),(R Z6196 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),Z6939,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z526 76),Z4391,(R Z7748 u28 28),(R u76 Z526 76)⟩,⟨(R u121 Z1274 121),Z5471,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2244,Z6488,Z2244,Z2244⟩,⟨Z3317,Z7089,Z3317,Z3317⟩⟩,⟨⟨Z679,Z4702,Z679,Z679⟩,⟨(R u62 Z1509 62),Z5619,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u121 Z2541 121),Z6745,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3503,(R Z7254 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3784,Z7497,(R u65 Z68 65)⟩,⟨Z940,(R Z5071 u84 84),Z940,Z940⟩,⟨Z1787,Z5968,Z1787,Z1787⟩,⟨(R Z2740 u61 61),Z6861,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u1 Z389 1),Z4108,(R Z7648 u28 28),(R u1 Z389 1)⟩,⟨Z1108,Z5238,Z1108,Z1108⟩,⟨(R u121 Z2128 121),Z6264,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3021 57),(R Z6973 u31 31),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4478 u100 100),(R Z7770 u31 31),(R u76 Z583 76)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5511,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2308,(R Z6572 u31 31),Z2308,Z2308⟩,⟨Z3341,Z7126,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z714 7),(R Z4925 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,(R Z5666 u100 100),Z1606,Z1606⟩,⟨Z2585,(R Z6770 u31 31),Z2585,Z2585⟩,⟨Z3545,Z7303,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3835,Z7555,(R Z162 u12 12)⟩,⟨Z977,(R (R (R Z5120 u48 48) u84 84) u112 112),Z977,Z977⟩,⟨Z1832,Z6032,Z1832,Z1832⟩,⟨(R u63 Z2836 63),Z6885,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z440,(R (R (R Z4163 u48 48) u84 84) u112 112),(R Z7690 u28 28),Z440⟩,⟨(R u71 Z1163 71),(R (R Z5278 u48 48) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2183 u122 122),Z6344,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z3092 u64 64),(R Z7000 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z599,Z4570,Z7799,Z599⟩,⟨Z1387,Z5547,Z1387,Z1387⟩,⟨Z2347,Z6668,Z2347,Z2347⟩,⟨Z3388,Z7159,Z3388,Z3388⟩⟩,⟨⟨Z761,Z4970,Z761,Z761⟩,⟨(R Z1655 u94 94),(R Z5693 u100 100),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2633,Z6794,Z2633,Z2633⟩,⟨Z3615,(R Z7356 u28 28),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3633,Z7371,(R u1 Z7 1)⟩,⟨(R u76 Z785 76),Z4977,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u1 Z1668 1),(R (R Z5754 u48 48) u112 112),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2642,Z6804,Z2642,Z2642⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3854,Z7575,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z989,(R (R Z5132 u84 84) u100 100),Z989,Z989⟩,⟨(R Z1843 u40 40),Z6052,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u63 Z2842 63),Z6890,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4172 u84 84),(R Z7699 u31 31),(R (R Z464 u12 12) u26 26)⟩,⟨(R u71 Z1172 71),(R (R Z5292 u48 48) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2189,(R Z6364 u28 28),Z2189,Z2189⟩,⟨Z3105,Z7010,Z3105,Z3105⟩⟩,⟨⟨Z615,(R (R Z4595 u48 48) u112 112),Z7815,Z615⟩,⟨Z1392,Z5557,Z1392,Z1392⟩,⟨(R u126 Z2380 126),Z6713,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3417,Z7170,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3706,Z7421,(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R Z5000 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1715,(R (R Z5797 u48 48) u112 112),Z1715,Z1715⟩,⟨Z2661,Z6822,Z2661,Z2661⟩⟩,⟨⟨(R u102 Z291 102),Z3879,(R Z7595 u28 28),(R u102 Z291 102)⟩,⟨Z1053,(R (R (R Z5172 u48 48) u84 84) u112 112),Z1053,Z1053⟩,⟨(R u102 Z1957 102),(R Z6136 u31 31),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u120 (R u104 Z2923 104) 120),Z6920,(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩⟩,⟨⟨(R u90 Z485 90),Z4240,(R (R Z7735 u28 28) u31 31),(R u90 Z485 90)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R Z5436 u48 48) u112 112),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2230,Z6428,Z2230,Z2230⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7058 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z649,(R (R Z4655 u48 48) u112 112),Z649,Z649⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R (R Z5591 u48 48) u100 100) u112 112),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),Z6730,(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3454,Z7225,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3741,Z7461,(R u1 Z41 1)⟩,⟨(R u90 Z908 90),(R Z5058 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1765,(R (R Z5843 u48 48) u112 112),Z1765,Z1765⟩,⟨(R Z2689 u56 56),(R Z6846 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 Z327 71),Z4072,Z7621,(R u71 Z327 71)⟩,⟨Z1080,Z5220,Z1080,Z1080⟩,⟨(R u57 Z2093 57),Z6224,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2960 121),(R Z6949 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z545,Z4404,(R Z7755 u28 28),Z545⟩,⟨(R u90 Z1316 90),Z5482,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R (R Z2267 u12 12) u48 48),Z6508,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3322,Z7101,Z3322,Z3322⟩⟩,⟨⟨Z689,(R Z4907 u84 84),Z689,Z689⟩,⟨Z1580,Z5627,Z1580,Z1580⟩,⟨(R u121 Z2550 121),Z6751,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3515,Z7268,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3801,(R Z7512 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,(R Z5098 u84 84),Z958,Z958⟩,⟨Z1805,Z5988,Z1805,Z1805⟩,⟨Z2761,Z6867,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z405 1),(R Z4124 u84 84),(R Z7656 u31 31),(R u1 Z405 1)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5243,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2147,Z6292,Z2147,Z2147⟩,⟨(R u57 Z3032 57),Z6985,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R Z4488 u48 48) u100 100) u112 112),(R Z7780 u31 31),(R u76 Z588 76)⟩,⟨Z1369,Z5519,Z1369,Z1369⟩,⟨(R Z2320 u61 61),(R Z6592 u31 31),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3357,(R Z7139 u31 31),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z736 71),Z4931,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1637,(R Z5674 u100 100),Z1637,Z1637⟩,⟨Z2602,Z6781,Z2602,Z2602⟩,⟨Z3572,Z7324,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3644,Z7386,(R u1 Z13 1)⟩,⟨(R (R Z808 u72 72) u112 112),Z4983,(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨(R u65 Z1689 65),(R (R Z5768 u48 48) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2646,(R Z6809 u31 31),Z2646,Z2646⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3861,Z7580,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1027,(R Z5149 u84 84),Z1027,Z1027⟩,⟨(R Z1894 u38 38),(R Z6068 u31 31),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u120 Z2855 120),Z6894,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u76 Z470 76),Z4199,Z7708,(R u76 Z470 76)⟩,⟨Z1182,Z5301,Z1182,Z1182⟩,⟨Z2198,Z6380,Z2198,Z2198⟩,⟨(R Z3118 u122 122),Z7020,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z625,(R (R Z4623 u48 48) u112 112),Z7822,Z625⟩,⟨(R u90 Z1424 90),Z5562,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u126 Z2393 126),Z6717,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3424,Z7181,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3713,Z7436,(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R (R Z5029 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1732,Z5807,Z1732,Z1732⟩,⟨Z2665,(R Z6830 u31 31),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z302 7),Z3883,(R Z7601 u31 31),(R u7 Z302 7)⟩,⟨Z1060,(R Z5178 u84 84),Z1060,Z1060⟩,⟨(R u102 Z1968 102),Z6168,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u57 Z2940 57),Z6926,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4344 u48 48) u112 112),(R (R Z7740 u28 28) u31 31),(R Z515 u12 12)⟩,⟨(R u57 Z1251 57),(R Z5444 u100 100),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2236,Z6452,Z2236,Z2236⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126),Z7064,(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126)⟩⟩,⟨⟨Z653,(R (R Z4666 u48 48) u112 112),Z653,Z653⟩,⟨Z1487,(R Z5596 u100 100),Z1487,Z1487⟩,⟨(R u57 Z2509 57),Z6735,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3471,Z7241,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,Z7470,(R u1 Z45 1)⟩,⟨Z917,(R Z5063 u84 84),Z917,Z917⟩,⟨Z1770,Z5855,Z1770,Z1770⟩,⟨(R u120 Z2703 120),(R Z6852 u31 31),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u7 Z335 7),Z4092,(R Z7634 u31 31),(R u7 Z335 7)⟩,⟨Z1092,Z5227,Z1092,Z1092⟩,⟨(R u121 Z2115 121),Z6240,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6961 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u76 Z576 76),Z4432,(R Z7763 u28 28),(R u76 Z576 76)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5489 u48 48) u112 112),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u76 Z2284 76),Z6532,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3326,Z7110,Z3326,Z3326⟩⟩,⟨⟨(R Z701 u94 94),(R Z4913 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1591,(R (R Z5633 u48 48) u112 112),Z1591,Z1591⟩,⟨Z2563,Z6757,Z2563,Z2563⟩,⟨Z3522,Z7288,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3811,(R Z7525 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z967 u84 84),(R (R (R Z5108 u48 48) u84 84) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1817 u103 103),Z6004,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2769 u118 118),Z6872,(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4144 u84 84) u100 100),Z7671,(R u65 Z422 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z5251 u48 48) u100 100) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2161,Z6308,Z2161,Z2161⟩,⟨(R u121 Z3047 121),Z6990,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4500 u100 100),(R Z7785 u31 31),(R u76 Z592 76)⟩,⟨Z1375,(R (R (R Z5525 u48 48) u100 100) u112 112),Z1375,Z1375⟩,⟨Z2334,Z6620,Z2334,Z2334⟩,⟨Z3375,Z7150,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z745 71),Z4953,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1641,(R (R (R Z5680 u48 48) u100 100) u112 112),Z1641,Z1641⟩,⟨(R (R Z2611 u118 118) u122 122),Z6785,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3589,(R Z7333 u28 28),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3651,Z7400,(R u1 Z17 1)⟩,⟨(R u1 Z823 1),Z4987,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),Z5775,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2651,Z6814,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3866,Z7586,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1038,(R Z5155 u84 84),Z1038,Z1038⟩,⟨(R u102 Z1903 102),Z6092,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u120 Z2909 120),Z6899,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u76 Z477 76),Z4215,Z7716,(R u76 Z477 76)⟩,⟨Z1196,Z5421,Z1196,Z1196⟩,⟨Z2213,Z6404,Z2213,Z2213⟩,⟨(R Z3123 u122 122),Z7025,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z631,Z4632,Z7832,Z631⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5568 u48 48) u112 112),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u63 Z2413 63),(R Z6721 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3430,Z7196,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3722,(R (R Z7444 u28 28) u31 31),(R u65 Z33 65)⟩,⟨Z868,Z5034,Z868,Z868⟩,⟨(R u102 Z1743 102),(R (R Z5821 u48 48) u112 112),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2670,Z6835,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z309 7),Z3899,Z7608,(R u7 Z309 7)⟩,⟨Z1072,Z5208,Z1072,Z1072⟩,⟨(R u7 Z1993 7),Z6184,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),Z6935,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z522 76),Z4355,(R Z7745 u28 28),(R u76 Z522 76)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5466 u48 48) u112 112),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2240,Z6468,Z2240,Z2240⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7076,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z663,Z4676,Z663,Z663⟩,⟨(R Z1498 u94 94),Z5612,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u57 Z2522 57),Z6741,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3498,(R Z7250 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3780,Z7490,(R u65 Z65 65)⟩,⟨Z926,(R Z5067 u84 84),Z926,Z926⟩,⟨Z1777,Z5956,Z1777,Z1777⟩,⟨Z2723,Z6856,Z2723,Z2723⟩⟩,⟨⟨(R u7 Z340 7),Z4098,(R Z7644 u28 28),(R u7 Z340 7)⟩,⟨Z1102,Z5233,Z1102,Z1102⟩,⟨(R u121 Z2123 121),Z6252,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3018,Z6968,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z580 76),Z4452,(R Z7767 u28 28),(R u76 Z580 76)⟩,⟨Z1341,Z5501,Z1341,Z1341⟩,⟨Z2302,(R Z6560 u28 28),Z2302,Z2302⟩,⟨Z3333,Z7120,Z3333,Z3333⟩⟩,⟨⟨Z705,Z4922,Z705,Z705⟩,⟨(R Z1603 u127 127),Z5643,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2581,Z6764,Z2581,Z2581⟩,⟨Z3530,(R Z7298 u31 31),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z141,Z3825,Z7540,Z141⟩,⟨Z973,(R Z5117 u84 84),Z973,Z973⟩,⟨Z1826,Z6020,Z1826,Z1826⟩,⟨(R u62 Z2790 62),Z6881,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4159 u84 84),Z7677,(R u65 Z430 65)⟩,⟨(R u7 Z1148 7),Z5271,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2175,Z6324,Z2175,Z2175⟩,⟨(R u121 Z3060 121),(R Z6995 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4562 u48 48) u112 112),(R Z7793 u31 31),(R u76 Z596 76)⟩,⟨Z1384,Z5542,Z1384,Z1384⟩,⟨Z2344,Z6648,Z2344,Z2344⟩,⟨Z3384,Z7155,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z751 71),Z4966,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1652,(R (R (R Z5688 u48 48) u100 100) u112 112),Z1652,Z1652⟩,⟨Z2620,Z6791,Z2620,Z2620⟩,⟨Z3596,(R (R Z7353 u28 28) u31 31),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R Z7413 u28 28),(R u65 Z21 65)⟩,⟨(R u1 Z830 1),(R Z4994 u100 100),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1704 65),Z5784,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2657,Z6818,Z2657,Z2657⟩⟩,⟨⟨(R Z269 u38 38),Z3875,(R Z7590 u28 28),(R Z269 u38 38)⟩,⟨Z1047,(R (R (R Z5165 u48 48) u84 84) u112 112),Z1047,Z1047⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6108,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u120 Z2913 120),Z6909,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4226 u48 48) u112 112),Z7722,(R u76 Z481 76)⟩,⟨(R Z1207 u56 56),(R Z5431 u100 100),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2222,(R Z6416 u31 31),Z2222,Z2222⟩,⟨(R u62 Z3188 62),Z7045,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z641,(R (R Z4650 u48 48) u112 112),Z7851,Z641⟩,⟨Z1447,Z5582,Z1447,Z1447⟩,⟨(R Z2423 u48 48),Z6725,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3446,(R Z7217 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R Z7451 u28 28),(R u1 Z37 1)⟩,⟨(R u90 Z895 90),(R (R Z5040 u48 48) u112 112),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u102 Z1756 102),Z5833,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2680,(R Z6841 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z316 7),(R Z4052 u84 84),Z7614,(R u7 Z316 7)⟩,⟨Z1076,Z5214,Z1076,Z1076⟩,⟨Z2083,(R Z6200 u31 31),Z2083,Z2083⟩,⟨(R u121 Z2956 121),Z6940,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4393 u48 48) u112 112),(R Z7750 u28 28),(R u76 Z529 76)⟩,⟨(R u121 Z1276 121),(R (R Z5474 u48 48) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2245,Z6492,Z2245,Z2245⟩,⟨Z3318,Z7096,Z3318,Z3318⟩⟩,⟨⟨Z680,Z4704,Z680,Z680⟩,⟨(R u62 Z1510 62),Z5620,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u121 Z2542 121),Z6746,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3505,(R Z7255 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3786,Z7499,(R u65 Z69 65)⟩,⟨Z941,(R Z5088 u84 84),Z941,Z941⟩,⟨Z1788,Z5972,Z1788,Z1788⟩,⟨(R Z2741 u61 61),Z6862,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u1 Z392 1),Z4114,(R Z7649 u28 28),(R u1 Z392 1)⟩,⟨Z1114,Z5239,Z1114,Z1114⟩,⟨Z2131,Z6268,Z2131,Z2131⟩,⟨(R u57 Z3022 57),Z6976,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4480 u100 100),(R Z7772 u31 31),(R u76 Z584 76)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5512,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2310,(R Z6576 u31 31),Z2310,Z2310⟩,⟨Z3351,(R (R Z7128 u28 28) u31 31),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z716 7),Z4927,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1627 u28 28) u31 31),(R Z5667 u100 100),(R (R Z1627 u28 28) u31 31),(R (R Z1627 u28 28) u31 31)⟩,⟨Z2586,Z6772,Z2586,Z2586⟩,⟨Z3546,Z7305,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3837,Z7567,(R Z163 u12 12)⟩,⟨Z980,(R Z5125 u84 84),Z980,Z980⟩,⟨Z1833,Z6036,Z1833,Z1833⟩,⟨Z2837,Z6886,Z2837,Z2837⟩⟩,⟨⟨Z447,(R Z4166 u84 84),(R Z7691 u28 28),Z447⟩,⟨(R u71 Z1165 71),(R (R Z5285 u48 48) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2185 u122 122),Z6348,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7002 u31 31),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z602,Z4582,Z7801,Z602⟩,⟨Z1388,Z5549,Z1388,Z1388⟩,⟨Z2348,Z6672,Z2348,Z2348⟩,⟨Z3390,Z7160,Z3390,Z3390⟩⟩,⟨⟨Z772,Z4971,Z772,Z772⟩,⟨(R Z1658 u94 94),(R Z5696 u100 100),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2635,Z6795,Z2635,Z2635⟩,⟨Z3616,(R Z7359 u28 28),Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42108 ok42108)
