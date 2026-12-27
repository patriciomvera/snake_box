import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s32502 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473719) (lf 57349) (lf 57349)) (node (lf 12013838499) (lf 900814488306401324) (lf 12013838499) (lf 12013838499)) (node (lf 5033730115) (lf 8855464093750886432854) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 7674638249566820237332) (lf 15504007363) (lf 15504007363))) (node (node (lf 11611021453) (lf 3473779) (lf 11611021453) (lf 11611021453)) (node (lf 1053936882281627786) (lf 8265123228703135580212) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 129206509461699) (lf 1103473178103300116) (lf 129206509461699) (lf 129206509461699)) (node (lf 1941677) (lf 7453367395972985421850) (lf 1941677) (lf 1941677))) (node (node (lf 10537312403) (lf 131948912001035) (lf 10537312403) (lf 10537312403)) (node (lf 132504104607917) (lf 1035937872303685690) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698602707) (lf 747674506507681800) (lf 14698602707) (lf 14698602707)) (node (lf 7986798647) (lf 909831590682116158) (lf 7986798647) (lf 7986798647))) (node (node (lf 88521223397525) (lf 8412526031313100505116) (lf 88521223397525) (lf 88521223397525)) (node (lf 136902151184565) (lf 1080973869248577608) (lf 136902151184565) (lf 136902151184565)) (node (lf 999919527894007962) (lf 6124994649384040972300) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260681))) (node (node (node (lf 1597579) (lf 3522881) (lf 1597579) (lf 1597579)) (node (lf 15369281699) (lf 1116987273641623596) (lf 15369281699) (lf 15369281699)) (node (lf 11953940559313576148996) (lf 8486529217773582450784) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1099008066820014244) (lf 7453223278585886048278) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1433745) (lf 85767544340491) (lf 1433745) (lf 1433745)) (node (lf 103915728511117) (lf 9150620987438333214772) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465227) (lf 1103512761327796256) (lf 5436465227) (lf 5436465227)) (node (lf 16175194319) (lf 7453340377673756033056) (lf 16175194319) (lf 16175194319))) (node (node (lf 10671546515) (lf 1117002668079775816) (lf 10671546515) (lf 10671546515)) (node (lf 1482805) (lf 1080987063388209210) (lf 1482805) (lf 1482805)) (node (lf 12618104422856315822162) (lf 792716001010696200) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1153058410315284664) (lf 8781623067663315697738) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2080595991) (lf 1035913683047759900) (lf 2080595991) (lf 2080595991)) (node (lf 12953559197) (lf 8634085142770878251080) (lf 12953559197) (lf 12953559197)) (node (lf 123710025195727) (lf 7969732107153134878732) (lf 123710025195727) (lf 123710025195727)) (lf 3277077))) (node (node (node (lf 10000375941) (lf 3277145) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 8486322028001467220020) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503909059) (lf 8855491124144743727206) (lf 15503909059) (lf 15503909059)) (node (lf 8121098341) (lf 7453367393773962166294) (lf 8121098341) (lf 8121098341))) (node (node (lf 5435957257) (lf 98965375107124) (lf 5435957257) (lf 5435957257)) (node (lf 4228243499) (lf 8855337975369133785142) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 134702523826218) (lf 16040845519) (lf 16040845519)) (node (lf 141303419363505) (lf 7453250308979743342630) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14564139157) (lf 1026940568519524363) (lf 14564139157) (lf 14564139157)) (node (lf 30239992635415) (lf 963875879145603136) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106603593) (lf 792724797103849480) (lf 48934106603593) (lf 48934106603593)) (lf 16577716415)) (node (node (lf 8191210140627843104918) (lf 981870486714220572) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691372703) (lf 1035945568885194836) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843297) (lf 7453367388276404027404) (lf 1843297) (lf 1843297)) (lf 3293473))) (node (node (node (lf 221195) (lf 3391851) (lf 221195) (lf 221195)) (node (lf 11812520100) (lf 8265042163909842763828) (lf 11812520100) (lf 11812520100)) (node (lf 5973286921) (lf 134704133701640) (lf 5973286921) (lf 5973286921)) (node (lf 131407411765419) (lf 8781397861293667696666) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10403094675) (lf 1008906381418037302) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 8412724203990356328502) (lf 1450033) (lf 1450033)) (node (lf 16174948553) (lf 1103489673596534846) (lf 16174948553) (lf 16174948553)) (node (lf 2007219) (lf 936849888971980842) (lf 2007219) (lf 2007219))) (node (node (lf 85232590957989897410068490) (lf 1053968763756265483) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 7010591510958326464662) (lf 8634085138372831739968) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885015) (lf 972891874627551240) (lf 16711885015) (lf 16711885015)) (lf 17248821441)) (node (node (lf 106113677893777) (lf 8486511165991677591580) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691389105) (lf 1117018059967332436) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214564909216) (lf 7231817312605183361044) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3391789)))) (node (node (node (node (lf 548871) (lf 3440955) (lf 548871) (lf 548871)) (node (lf 15235080355) (lf 7896107278036934131756) (lf 15235080355) (lf 15235080355)) (node (lf 11880144581317376901187) (lf 9150666042126304673878) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 8634112179769926238370) (lf 7453367392674450538516) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 6346382602072256233604) (lf 3408249) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 8855419039062914973748) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027415693) (lf 1103496267847827476) (lf 14027415693) (lf 14027415693)) (node (lf 62129856897103) (lf 8191264180520473935898) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12147990677) (lf 105562445086784) (lf 12147990677) (lf 12147990677)) (node (lf 132504104607889) (lf 123151745450042) (lf 132504104607889) (lf 132504104607889)) (node (lf 14698569875) (lf 936825693675814920) (lf 14698569875) (lf 14698569875)) (node (lf 16712130775) (lf 936859785516154954) (lf 16712130775) (lf 16712130775))) (node (node (lf 103914654638221) (lf 7379517370382741323804) (lf 103914654638221) (lf 103914654638221)) (node (lf 1581241) (lf 8412679177889687191624) (lf 1581241) (lf 1581241)) (node (lf 794709) (lf 6125012663782550487052) (lf 794709) (lf 794709)) (lf 3195149))) (node (node (node (lf 873787397950750852) (lf 3162443) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11611185285) (lf 8412724198492798189612) (lf 11611185285) (lf 11611185285)) (node (lf 15369543875) (lf 8634112177562782056544) (lf 15369543875) (lf 15369543875)) (node (lf 16040911075) (lf 7674593214670058078230) (lf 16040911075) (lf 16040911075))) (node (node (lf 1695883) (lf 1026906486276390940) (lf 1695883) (lf 1695883)) (node (lf 6936768500368374268044) (lf 100061195747382) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731147) (lf 1103496268921569316) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994799) (lf 8191264183819008819232) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14429708439) (lf 125351037141003) (lf 14429708439) (lf 14429708439)) (node (lf 169328347742228) (lf 1117018059967332410) (lf 169328347742228) (lf 169328347742228)) (node (lf 122610110881943) (lf 972859988789870600) (lf 122610110881943) (lf 122610110881943)) (lf 2105589)) (node (node (lf 6375596055) (lf 8265006121918684200988) (lf 6375596055) (lf 6375596055)) (node (lf 864795044384964764) (lf 8634103157169387765832) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101321431) (lf 7453250294686092181516) (lf 15101321431) (lf 15101321431)) (lf 3277079))) (node (node (node (lf 13221666949) (lf 3162463) (lf 13221666949) (lf 13221666949)) (node (lf 12282355879) (lf 1008905279020417076) (lf 12282355879) (lf 12282355879)) (node (lf 126458200129730) (lf 134699569741832) (lf 126458200129730) (lf 126458200129730)) (node (lf 1621357445350457416) (lf 828750302701420570) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 10805715085) (lf 981883680853491723) (lf 10805715085) (lf 10805715085)) (node (lf 7449600047) (lf 1026920777310175286) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192783) (lf 1103500667370799146) (lf 62128917192783) (lf 62128917192783)) (node (lf 1153054011731837104) (lf 909828290939273254) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 972878685320429716) (lf 1080983766665396314) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 11437512784544503578646) (lf 1035933474257272896) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882121) (lf 909823886718533640) (lf 66526426882121) (lf 66526426882121)) (lf 140753998954686)) (node (node (lf 10625612834976808796176) (lf 1053928081825890332) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12819292335) (lf 1026940568519524436) (lf 12819292335) (lf 12819292335)) (node (lf 6510288977) (lf 6493929535256949604372) (lf 6510288977) (lf 6510288977)) (lf 3162407))) (node (node (node (lf 1269899) (lf 3162479) (lf 1269899) (lf 1269899)) (node (lf 1400875) (lf 8855337974269622157364) (lf 1400875) (lf 1400875)) (node (lf 119311039013061) (lf 1103463281961631756) (lf 119311039013061) (lf 119311039013061)) (node (lf 1071986469458493610) (lf 7674611231267590848538) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 12013723795) (lf 1116992772475125814) (lf 12013723795) (lf 12013723795)) (node (lf 11215908654132681342992) (lf 8486529194683838267446) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16174948497) (lf 1103500669115629636) (lf 16174948497) (lf 16174948497)) (node (lf 1859795) (lf 7674755355251759988778) (lf 1859795) (lf 1859795))) (node (node (lf 120407194820755) (lf 1117021359777448042) (lf 120407194820755) (lf 120407194820755)) (node (lf 9076653869361651826838) (lf 8855464081656258527296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1117015867454570696) (lf 6051198665889813790732) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3219847)) (node (node (lf 15100813457) (lf 8486529180390187106332) (lf 15100813457) (lf 15100813457)) (node (lf 141300197744801) (lf 1080992560946430036) (lf 141300197744801) (lf 141300197744801)) (node (lf 6913040483) (lf 8781343814799604269076) (lf 6913040483) (lf 6913040483)) (lf 3211569)))) (node (node (node (node (lf 548899) (lf 3244351) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 8486403088396713525292) (lf 1351717) (lf 1351717)) (node (lf 15235326147) (lf 9150593986731289870426) (lf 15235326147) (lf 15235326147)) (node (lf 1603336999258325028) (lf 8781559987581718446100) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 647185) (lf 3187075) (lf 647185) (lf 647185)) (node (lf 1351106279510458380) (lf 8634085131775761973300) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 15906513037) (lf 1103469879971020826) (lf 15906513037) (lf 15906513037)) (node (lf 13503521126143398363182) (lf 7453223284083444187168) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1237015) (lf 1026926277485690944) (lf 1237015) (lf 1237015)) (node (lf 3959857203) (lf 136347495596090) (lf 3959857203) (lf 3959857203)) (node (lf 5704933397) (lf 765693303332175880) (lf 5704933397) (lf 5704933397)) (node (lf 2023607) (lf 7453367415764194721854) (lf 2023607) (lf 2023607))) (node (node (lf 846764701413228684) (lf 8412535038512355262492) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 34638576050203) (lf 8265123239698251857992) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 7010456379322219577356) (lf 53332690034775) (lf 53332690034775)) (lf 3211535))) (node (node (node (lf 2483101701) (lf 3457359) (lf 2483101701) (lf 2483101701)) (node (lf 15369281669) (lf 8855464070661142249516) (lf 15369281669) (lf 15369281669)) (node (lf 15369543813) (lf 9150639026026098540640) (lf 15369543813) (lf 15369543813)) (node (lf 16577781927) (lf 7453250300183650320406) (lf 16577781927) (lf 16577781927))) (node (node (lf 927837191354318986) (lf 1116978478823964700) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 8707709974640019669132) (lf 864791189650931766) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712335) (lf 1103486373450989606) (lf 1712335) (lf 1712335)) (node (lf 16040911023) (lf 7969759141945038684196) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805764245) (lf 131950724382804) (lf 10805764245) (lf 10805764245)) (node (lf 101716973625493) (lf 900825484228100160) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967038163) (lf 792718200033984520) (lf 14967038163) (lf 14967038163)) (lf 2007229)) (node (node (lf 12819112095) (lf 900805693018800156) (lf 12819112095) (lf 12819112095)) (node (lf 35738356211759) (lf 8855473093253559795784) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245099727) (lf 7674638245168773726220) (lf 122610245099727) (lf 122610245099727)) (lf 3195163))) (node (node (node (lf 319495) (lf 3391845) (lf 319495) (lf 319495)) (node (lf 127005875364007) (lf 7379562419573154644020) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436416069) (lf 134701180551176) (lf 5436416069) (lf 5436416069)) (node (lf 61030076801067) (lf 828752501724708890) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 14027071633) (lf 1080962874132037643) (lf 14027071633) (lf 14027071633)) (node (lf 16040468655) (lf 8043744286519220420662) (lf 16040468655) (lf 16040468655)) (node (lf 101553901350691461298454544) (lf 1103500667773452336) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1153054011597390000) (lf 7969903258232626429990) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1269787) (lf 1026943867054456843) (lf 1269787) (lf 1269787)) (node (lf 105015777091735) (lf 8043744292016778559552) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769417) (lf 118759604551688) (lf 66526963769417) (lf 66526963769417)) (lf 2105585)) (node (node (lf 106113677910173) (lf 8412679153700431380508) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738356162593) (lf 1026943867054456916) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025179345) (lf 7969669061156398088212) (lf 123710025179345) (lf 123710025179345)) (lf 3309863))) (node (node (node (lf 80999653353768227677749252) (lf 3285391) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884532267570048622602) (lf 1026919677798547508) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12175328513094792527882) (lf 1103473177566429196) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726117) (lf 7674638252865355120666) (lf 15906726117) (lf 15906726117))) (node (node (lf 7748434236364146507923) (lf 5637619723) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751783085) (lf 9150620988537844842550) (lf 106114751783085) (lf 106114751783085)) (node (lf 132506252353681) (lf 1103500669518282826) (lf 132506252353681) (lf 132506252353681)) (node (lf 2040053) (lf 909828291610361904) (lf 2040053) (lf 2040053))) (node (node (lf 981870491076804746) (lf 8264916049926136627228) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12416639157) (lf 8855491103254022799424) (lf 12416639157) (lf 12416639157)) (node (lf 12765570287405265141786) (lf 828743704692031500) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3293443)) (node (node (lf 1335331) (lf 8855473069064303984668) (lf 1335331) (lf 1335331)) (node (lf 141300197630113) (lf 8412697199984778100822) (lf 141300197630113) (lf 141300197630113)) (node (lf 6913024067) (lf 7453205263087864905748) (lf 6913024067) (lf 6913024067)) (lf 3375413)))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 1335429) (lf 1335429)) (node (lf 10773348923200854310916) (lf 1008900880974118956) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14161633475) (lf 8855473103149164445786) (lf 14161633475) (lf 14161633475)) (node (lf 1099008066820260036) (lf 6493947550754970746902) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 647215) (lf 819740903416971292) (lf 647215) (lf 647215)) (node (lf 97318390292621) (lf 8855464075059188760628) (lf 97318390292621) (lf 97318390292621)) (node (lf 129756332376204) (lf 1103473178908606496) (lf 129756332376204) (lf 129756332376204)) (node (lf 132507192090831) (lf 855785095008075808) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10256777031044682629126) (lf 109960491597896) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12148170899) (lf 1080983764853276730) (lf 12148170899) (lf 12148170899)) (node (lf 5704818709) (lf 693636807732150280) (lf 5704818709) (lf 5704818709)) (node (lf 2039929) (lf 8781560010671462629438) (lf 2039929) (lf 2039929))) (node (node (lf 2214846491) (lf 85767544586268) (lf 2214846491) (lf 2214846491)) (node (lf 1414164371814563866) (lf 8855419050058031251528) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12913153249393756520478) (lf 828750301761896460) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3326223))) (node (node (node (lf 4630618117) (lf 3342673) (lf 4630618117) (lf 4630618117)) (node (lf 56628540203047) (lf 9150666019036560490540) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430101705) (lf 9150621013826612281444) (lf 14430101705) (lf 14430101705)) (node (lf 6913040457) (lf 7674638250666331865110) (lf 6913040457) (lf 6913040457))) (node (node (lf 3288473613) (lf 1080958476085461003) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 8043681236124437119030) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 1103500667102363686) (lf 14966972619) (lf 14966972619)) (node (lf 7584210993) (lf 7453340379872779288612) (lf 7584210993) (lf 7584210993))) (node (node (lf 14563942551) (lf 1008923973604081750) (lf 14563942551) (lf 14563942551)) (node (lf 9002839869819446395028) (lf 8412616123096857378880) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16577650839) (lf 1071941381091704840) (lf 16577650839) (lf 16577650839)) (lf 17248936127)) (node (node (lf 14966579355) (lf 8412616103305648078876) (lf 14966579355) (lf 14966579355)) (node (lf 11732417495893935505438) (lf 9150666034429723279432) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14967070879) (lf 909828289194442764) (lf 14967070879) (lf 14967070879)) (lf 3178785))) (node (node (node (lf 1188989884648439812) (lf 3178857) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12416589991) (lf 8855301945472603127860) (lf 12416589991) (lf 12416589991)) (node (lf 4899512329) (lf 16443179016) (lf 4899512329) (lf 4899512329)) (node (lf 1630363545428901930) (lf 7231871359099246788634) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1543675923) (lf 864791188308672523) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 8412697182392592056374) (lf 12819226791) (lf 12819226791)) (node (lf 16174948559) (lf 134703731900490) (lf 16174948559) (lf 16174948559)) (node (lf 1666396739890462770) (lf 7674638261661448142890) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 50031738740763) (lf 1117015862219309152) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642841239) (lf 8855419045659984740416) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709622509769) (lf 936859778536783880) (lf 123709622509769) (lf 123709622509769)) (lf 17249018081)) (node (node (lf 123708011454623) (lf 8486484144393913319452) (lf 123708011454623) (lf 123708011454623)) (node (lf 175926222913568) (lf 1117015860944044116) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709622460577) (lf 6272586620770541846548) (lf 123709622460577) (lf 123709622460577)) (lf 3244331))) (node (node (node (lf 9887652997285959254020) (lf 3482023) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 129204361715875) (lf 1116991671688134708) (lf 129204361715875) (lf 129204361715875)) (node (lf 15772278987) (lf 1103486371706159116) (lf 15772278987) (lf 15772278987)) (node (lf 1974509) (lf 909828290133966874) (lf 1974509) (lf 1974509))) (node (node (lf 46732801122309) (lf 123154631229498) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953460909) (lf 109956800512058) (lf 12953460909) (lf 12953460909)) (node (lf 6107603027) (lf 1103512765085892696) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 7674755358550294872112) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888236557) (lf 7379508363183486566428) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622839) (lf 1008916274136907848) (lf 16711622839) (lf 16711622839)) (node (lf 122060489244874) (lf 7674512144379207122956) (lf 122060489244874) (lf 122060489244874)) (lf 3383707)) (node (node (lf 6644097059) (lf 7379508371979579588652) (lf 6644097059) (lf 6644097059)) (node (lf 9445602264933595480224) (lf 8412724221582542372950) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15772459235) (lf 7453232284685629177876) (lf 15772459235) (lf 15772459235)) (lf 3522869))))) (node (node (node (node (node (lf 90117) (lf 3522871) (lf 90117) (lf 90117)) (node (lf 15235063971) (lf 864785692092792876) (lf 15235063971) (lf 15235063971)) (node (lf 5570601027) (lf 9150611998930776129622) (lf 5570601027) (lf 5570601027)) (node (lf 15504007331) (lf 909828289731313684) (lf 15504007331) (lf 15504007331))) (node (node (lf 10537246853) (lf 3539315) (lf 10537246853) (lf 10537246853)) (node (lf 1053937981793255562) (lf 8412697181293080428596) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8634058124478159274122) (lf 1103478675661520916) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 8781532969282489057306) (lf 1957999) (lf 1957999))) (node (node (lf 12147925139) (lf 131950724382778) (lf 12147925139) (lf 12147925139)) (node (lf 12953460881) (lf 1080973869248479290) (lf 12953460881) (lf 12953460881)) (node (lf 14430134467) (lf 765688905285599240) (lf 14430134467) (lf 14430134467)) (node (lf 7986667575) (lf 972881985465417790) (lf 7986667575) (lf 7986667575))) (node (node (lf 88521223397517) (lf 8486313007608072929308) (lf 88521223397517) (lf 88521223397517)) (node (lf 1515701) (lf 1117002666804412488) (lf 1515701) (lf 1515701)) (node (lf 794715) (lf 6272568601973985820684) (lf 794715) (lf 794715)) (lf 3293449))) (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 8855401020266358947884) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953940565910847266820) (lf 8634103170363527299168) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1892455) (lf 6494001593950499291158) (lf 1892455) (lf 1892455))) (node (node (lf 1695889) (lf 85771235786780) (lf 1695889) (lf 1695889)) (node (lf 130304007577741) (lf 8855491096656953032756) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376005711) (lf 1103475378200330276) (lf 6376005711) (lf 6376005711)) (node (lf 16175194287) (lf 7453367399271520305184) (lf 16175194287) (lf 16175194287))) (node (node (lf 12282159251) (lf 117657073008724) (lf 12282159251) (lf 12282159251)) (node (lf 169328347856932) (lf 1117015860944044090) (lf 169328347856932) (lf 169328347856932)) (node (lf 12618104419557713788950) (lf 882787994900283400) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 9445854497302812229816)) (node (node (lf 4228112411) (lf 1080949679992553500) (lf 4228112411) (lf 4228112411)) (node (lf 12685058221) (lf 8855446071655795523656) (lf 12685058221) (lf 12685058221)) (node (lf 15101321435) (lf 7453232280287582666764) (lf 15101321435) (lf 15101321435)) (lf 3162391))) (node (node (node (lf 11074117765) (lf 3342681) (lf 11074117765) (lf 11074117765)) (node (lf 11745419427) (lf 8855256909476329340980) (lf 11745419427) (lf 11745419427)) (node (lf 15503909071) (lf 9150639029324633423974) (lf 15503909071) (lf 15503909071)) (node (lf 7584129097) (lf 7674755344256643710998) (lf 7584129097) (lf 7584129097))) (node (node (lf 3288604689) (lf 864790088797028363) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 9150485880549023481910) (lf 7449468971) (lf 7449468971)) (node (lf 1712209) (lf 1103489672254357546) (lf 1712209) (lf 1712209)) (node (lf 132507191877809) (lf 7453277330577507614758) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14564139169) (lf 1026940571136852058) (lf 14564139169) (lf 14564139169)) (node (lf 34638307581975) (lf 981890277923520576) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 909818389160312840) (lf 66526426882133) (lf 66526426882133)) (lf 16040845503)) (node (node (lf 1318945) (lf 1008892084881096732) (lf 1318945) (lf 1318945)) (node (lf 12953575607) (lf 1080981565829988436) (lf 12953575607) (lf 12953575607)) (node (lf 53332690018385) (lf 7969903243938975268876) (lf 53332690018385) (lf 53332690018385)) (lf 3178789))) (node (node (node (lf 352267) (lf 3441003) (lf 352267) (lf 352267)) (node (lf 12349391012) (lf 8412616116499787612212) (lf 12349391012) (lf 12349391012)) (node (lf 14027399365) (lf 134704670638088) (lf 14027399365) (lf 14027399365)) (node (lf 129207851638955) (lf 6494019610548032061466) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 12013707411) (lf 1026920777309929483) (lf 12013707411) (lf 12013707411)) (node (lf 35737416605713) (lf 8486511180285328752694) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027399313) (lf 1103492972131467326) (lf 14027399313) (lf 14027399313)) (node (lf 2023651) (lf 972878685991010346) (lf 2023651) (lf 2023651))) (node (node (lf 87421711769747) (lf 1053968765970890854) (lf 87421711769747) (lf 87421711769747)) (node (lf 9076653869361651925158) (lf 8855446067257749012544) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930377) (lf 5534689831825006821388) (lf 136904298930377) (lf 136904298930377)) (lf 3162371)) (node (node (lf 123705863938193) (lf 8634085118581622439964) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691389089) (lf 1053968763756265556) (lf 106115691389089) (lf 106115691389089)) (node (lf 1153045214564843680) (lf 7453178241490100633620) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3440941)))) (node (node (node (node (lf 155659) (lf 3473723) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 8043681230626878980140) (lf 12013887651) (lf 12013887651)) (node (lf 1614019) (lf 8412724223781565628506) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 7674755343157132083220) (lf 1876069) (lf 1876069))) (node (node (lf 139275) (lf 3424633) (lf 139275) (lf 139275)) (node (lf 24741897609229) (lf 9150566944242804670516) (lf 24741897609229) (lf 24741897609229)) (node (lf 13624713357) (lf 1103489670912180246) (lf 13624713357) (lf 13624713357)) (node (lf 13503521126143666995246) (lf 8781559990880253329434) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 12147925125) (lf 981890281211904064) (lf 12147925125) (lf 12147925125)) (node (lf 8855301943827497320592) (lf 125351037141050) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 981902380672499858) (lf 1071933684510195720) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130743) (lf 972888582535184458) (lf 16712130743) (lf 16712130743))) (node (node (lf 103914386137229) (lf 819740899725983772) (lf 103914386137229) (lf 103914386137229)) (node (lf 16711688377) (lf 8486466154184659615816) (lf 16711688377) (lf 16711688377)) (node (lf 794653) (lf 6272586616372495335436) (lf 794653) (lf 794653)) (lf 3244301))) (node (node (node (lf 1089541) (lf 3195211) (lf 1089541) (lf 1089541)) (node (lf 15369347237) (lf 8855446056262632734764) (lf 15369347237) (lf 15369347237)) (node (lf 15369576645) (lf 8855473106447699329120) (lf 15369576645) (lf 15369576645)) (node (lf 15504007335) (lf 7969741119849947774998) (lf 15504007335) (lf 15504007335))) (node (node (lf 1433759) (lf 1035913683047514123) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486564) (lf 981884780365168694) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449862223) (lf 1103500666968145956) (lf 7449862223) (lf 7449862223)) (node (lf 16040943823) (lf 8781559994178788212768) (lf 16040943823) (lf 16040943823))) (node (node (lf 14429905047) (lf 125353654517844) (lf 14429905047) (lf 14429905047)) (node (lf 101716973740197) (lf 1080990361923141690) (lf 101716973740197) (lf 101716973740197)) (node (lf 16577667287) (lf 1071939182068416520) (lf 16577667287) (lf 16577667287)) (lf 2105581)) (node (node (lf 6375858207) (lf 8412580074508629049372) (lf 6375858207) (lf 6375858207)) (node (lf 1564735) (lf 8855464086054305038408) (lf 1564735) (lf 1564735)) (node (lf 123710025162911) (lf 7969759128750899150860) (lf 123710025162911) (lf 123710025162911)) (lf 3293463))) (node (node (node (lf 13221798021) (lf 3277151) (lf 13221798021) (lf 13221798021)) (node (lf 15503581351) (lf 1026919677798334516) (lf 15503581351) (lf 15503581351)) (node (lf 126458200178888) (lf 134700106678280) (lf 126458200178888) (lf 126458200178888)) (node (lf 1621361843396968520) (lf 7010483408616565243930) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 11879456909) (lf 1026919680415924276) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 1035927976699134006) (lf 11879702699) (lf 11879702699)) (node (lf 12396644407632502259728) (lf 134702523875376) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1085498367919390896) (lf 7453340380972290916390) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 118759605059732) (lf 1117012562409111563) (lf 118759605059732) (lf 118759605059732)) (node (lf 11437512780695877238806) (lf 1053947873035190336) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287332425) (lf 107764488110088) (lf 53332287332425) (lf 53332287332425)) (lf 140753462083774)) (node (node (lf 10625756950164884652048) (lf 1080949679992766492) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12819292319) (lf 1035947767908483156) (lf 12819292319) (lf 12819292319)) (node (lf 6510288929) (lf 7231799298206673846292) (lf 6510288929) (lf 6510288929)) (lf 3211559))) (node (node (node (lf 1400971) (lf 3211631) (lf 1400971) (lf 1400971)) (node (lf 58827831877675) (lf 9150485879449511854132) (lf 58827831877675) (lf 58827831877675)) (node (lf 118761216090308) (lf 1103466580496564236) (lf 118761216090308) (lf 118761216090308)) (node (lf 1062978719843958954) (lf 7969759136447480545306) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14161207443) (lf 105557411708939) (lf 14161207443) (lf 14161207443)) (node (lf 11216124826914795126800) (lf 8855464076158700388406) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132506252353737) (lf 1103503967650562116) (lf 132506252353737) (lf 132506252353737)) (node (lf 1859763) (lf 7969903260431649685546) (lf 1859763) (lf 1859763))) (node (node (lf 711654513434574986) (lf 1117024657037197319) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 9076653868811560468630) (lf 9150611986836148224064) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 6124985642184786214924) (lf 1794139) (lf 1794139)) (lf 3227907)) (node (node (lf 15101075617) (lf 8634103132980131954716) (lf 15101075617) (lf 15101075617)) (node (lf 106115557171377) (lf 1117021358502264916) (lf 106115557171377) (lf 106115557171377)) (node (lf 7181475939) (lf 6272613642368306118676) (lf 7181475939) (lf 7181475939)) (lf 3244337)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277119) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078338053) (lf 8855337969871575646252) (lf 29140078338053) (lf 29140078338053)) (node (lf 1663171) (lf 8486529214475047567450) (lf 1663171) (lf 1663171)) (node (lf 130307497681093) (lf 8781587009179482718228) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 253963) (lf 3219847) (lf 253963) (lf 253963)) (node (lf 1351104630041640972) (lf 8855446060660679245876) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15906414733) (lf 134702523695130) (lf 15906414733) (lf 15906414733)) (node (lf 13503516619794991923246) (lf 7453232291282698944544) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 30238650327059) (lf 1035933474257109003) (lf 30238650327059) (lf 30238650327059)) (node (lf 3959873587) (lf 1080981565829988410) (lf 3959873587) (lf 3959873587)) (node (lf 5973385285) (lf 792714901499052040) (lf 5973385285) (lf 5973385285)) (node (lf 16577781975) (lf 7674755366246876266558) (lf 16577781975) (lf 16577781975))) (node (node (lf 846763051944411276) (lf 8486322014807327686684) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 32439015923739) (lf 8412697192288196706376) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690034767) (lf 7453178237092054122508) (lf 53332690034767) (lf 53332690034767)) (lf 3244303))) (node (node (node (lf 4630585349) (lf 3178833) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436549) (lf 9150611975841031946284) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026930679425286276) (lf 9150666047623862812768) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1108016365720846502) (lf 7674611229068567592982) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1187857) (lf 810742500255236140) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488437388) (lf 8855301946572114755638) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966989007) (lf 1103489671985922086) (lf 14966989007) (lf 14966989007)) (node (lf 8855513644349823500462) (lf 7969786163542802956324) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12416376981) (lf 136347495596043) (lf 12416376981) (lf 12416376981)) (node (lf 103915996881045) (lf 7896107289032050409536) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134423) (lf 882790193923571720) (lf 14430134423) (lf 14430134423)) (lf 1941693)) (node (node (lf 14966595743) (lf 7896107269240841109532) (lf 14966595743) (lf 14966595743)) (node (lf 35738356211743) (lf 9150620998433449492552) (lf 35738356211743) (lf 35738356211743)) (node (lf 14967070935) (lf 7969786150348663422988) (lf 14967070935) (lf 14967070935)) (lf 3244315))) (node (node (node (lf 1188959098322862084) (lf 3424613) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1035927981531652258) (lf 864790090139303988) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535120437257) (lf 134701314785288) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076604459) (lf 7453223280784909303834) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14027202705) (lf 1080962875944468532) (lf 14027202705) (lf 14027202705)) (node (lf 11745452199) (lf 8486466144289054965814) (lf 11745452199) (lf 11745452199)) (node (lf 12396716473473078722576) (lf 1103512762401538096) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 974947) (lf 8191264187117543702566) (lf 974947) (lf 974947))) (node (node (lf 32437673631771) (lf 1026943869671735392) (lf 32437673631771) (lf 32437673631771)) (node (lf 101717107859607) (lf 8855401031261475225664) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691792317210438565960) (lf 909831583300042760) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 2105569)) (node (node (lf 123705863954589) (lf 8855401011470265925660) (lf 123705863954589) (lf 123705863954589)) (node (lf 1441187619047604256) (lf 1035951066443415636) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 141302345490641) (lf 8191029990041315360788) (lf 141302345490641) (lf 141302345490641)) (lf 3326247))) (node (node (node (lf 9887580933094851559428) (lf 3309935) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 90068884532267569981440010) (lf 1035926877187506228) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12175328519692063694858) (lf 1103475376589717516) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1941739) (lf 7969786158045244817434) (lf 1941739) (lf 1941739))) (node (node (lf 1220629) (lf 9328820282) (lf 1220629) (lf 1220629)) (node (lf 12953460911) (lf 9150666024534118629430) (lf 12953460911) (lf 12953460911)) (node (lf 8855446076609906933904) (lf 1103503968053215306) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2007269) (lf 7453340386469849055280) (lf 2007269) (lf 2007269))) (node (node (lf 981871590588432522) (lf 8412490002516081475612) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953526455) (lf 9150666030031676768320) (lf 12953526455) (lf 12953526455)) (node (lf 122610245066955) (lf 7010429357724455305228) (lf 122610245066955) (lf 122610245066955)) (lf 3318163)) (node (node (lf 2617548835) (lf 9150620974244193681436) (lf 2617548835) (lf 2617548835)) (node (lf 7121298999747529801888) (lf 8486484176279750525014) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7181459523) (lf 8781370836397368541204) (lf 7181459523) (lf 7181459523)) (lf 3391797)))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 1597573) (lf 1597573)) (node (lf 10773348927598900822020) (lf 1026915279752036396) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15235375299) (lf 9150621008329054142554) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820260004) (lf 7453178242589612261398) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 81605370723245044590002182) (lf 85771235573788) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460059301) (lf 9150611980239078457396) (lf 103915460059301) (lf 103915460059301)) (node (lf 129755929673868) (lf 1103489671583268896) (lf 129755929673868) (lf 129755929673868)) (node (lf 132507192090799) (lf 909828290536620064) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10256777044238822162438) (lf 981894679258415176) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12282388643) (lf 1117012562409111610) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 738672804676943880) (lf 1761367) (lf 1761367)) (node (lf 8121147481) (lf 7969903274725300846660) (lf 8121147481) (lf 8121147481))) (node (node (lf 2214846487) (lf 981870486714007580) (lf 2214846487) (lf 2214846487)) (node (lf 1414162721943142426) (lf 9150566955237920948296) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12913153249393488019486) (lf 7010483400919983849484) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3178773))) (node (node (node (lf 2483200005) (lf 3359063) (lf 2483200005) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 7379517383576880857140) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15503843529) (lf 8855491123045232099428) (lf 15503843529) (lf 15503843529)) (node (lf 8121098343) (lf 8781442895090918227990) (lf 8121098343) (lf 8121098343))) (node (node (lf 5435957261) (lf 1080958477897957420) (lf 5435957261) (lf 5435957261)) (node (lf 4228259887) (lf 8265042165009354391606) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 1103503965637296166) (lf 16040714443) (lf 16040714443)) (node (lf 62129856716849) (lf 7453367401470543560740) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14564139159) (lf 1035945568885194763) (lf 14564139159) (lf 14564139159)) (node (lf 9002857884217955877012) (lf 8486403099391829803072) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571222) (lf 909815090625380360) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17248805055)) (node (node (lf 12819095703) (lf 8486403079600620503068) (lf 12819095703) (lf 12819095703)) (node (lf 11732417495893667069982) (lf 981902372551442516) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14967038159) (lf 972878683977744396) (lf 14967038159) (lf 14967038159)) (lf 3211553))) (node (node (node (lf 1188989885118226438) (lf 3309929) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12416589989) (lf 900818887158333492) (lf 12416589989) (lf 12416589989)) (node (lf 5973352521) (lf 134702925594632) (lf 5973352521) (lf 5973352521)) (node (lf 1630361895557480490) (lf 7453232287984164061210) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1812111379) (lf 900819990360948790) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 8486484158687564480566) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573321) (lf 134704134553680) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023669) (lf 7969786166841337839658) (lf 2023669) (lf 2023669))) (node (node (lf 85231410240267290920763402) (lf 1035953265466703883) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642742935) (lf 9150566950839874437184) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930391) (lf 972888576092618760) (lf 136904298930391) (lf 136904298930391)) (lf 17249018049)) (node (node (lf 10805813393) (lf 8855419025868775440412) (lf 10805813393) (lf 10805813393)) (node (lf 106115691421881) (lf 1035953265466703956) (lf 106115691421881) (lf 106115691421881)) (node (lf 141302345375905) (lf 6493947549655459119124) (lf 141302345375905) (lf 141302345375905)) (lf 3260715))) (node (node (node (lf 9731940485) (lf 3359091) (lf 9731940485) (lf 9731940485)) (node (lf 783720904639398026) (lf 8043744285419708792884) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698504387) (lf 1103489670241091596) (lf 14698504387) (lf 14698504387)) (node (lf 16175177901) (lf 972878684917268506) (lf 16175177901) (lf 16175177901))) (node (node (lf 10182836931262867980292) (lf 125351036928011) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11879686289) (lf 981894675969933370) (lf 11879686289) (lf 11879686289)) (node (lf 5704933443) (lf 666609712007053320) (lf 5704933443) (lf 5704933443)) (node (lf 8121147479) (lf 8191264192615101841456) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214830107) (lf 810733700471226396) (lf 2214830107) (lf 2214830107)) (node (lf 16711622839) (lf 1026930672914825288) (lf 16711622839) (lf 16711622839)) (node (lf 122060489244826) (lf 7969660049559096819724) (lf 122060489244826) (lf 122060489244826)) (lf 3178761)) (node (node (lf 6644129827) (lf 8412526040109193527340) (lf 6644129827) (lf 6644129827)) (node (lf 9445602264933327044768) (lf 8486511197877514797142) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15369789635) (lf 7453250299084138692628) (lf 15369789635) (lf 15369789635)) (lf 3359031))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 8855301941074556616748) (lf 11476983971) (lf 11476983971)) (node (lf 5570650179) (lf 8855473100950141190230) (lf 5570650179) (lf 5570650179)) (node (lf 15772442819) (lf 7453340371076686266388) (lf 15772442819) (lf 15772442819))) (node (node (lf 11610988677) (lf 3252619) (lf 11610988677) (lf 11610988677)) (node (lf 1417261) (lf 8486484157588052852788) (lf 1417261) (lf 1417261)) (node (lf 14027415749) (lf 134702523645972) (lf 14027415749) (lf 14027415749)) (node (lf 62129856929895) (lf 7674755346455666966554) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 99516339626131) (lf 136348770959418) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174817457) (lf 1117002666804314170) (lf 16174817457) (lf 16174817457)) (node (lf 14430134419) (lf 792710503452475400) (lf 14430134419) (lf 14430134419)) (node (lf 2040055) (lf 909834889216999492) (lf 2040055) (lf 2040055))) (node (node (lf 103914386186389) (lf 8633886960198017777692) (lf 103914386186389) (lf 103914386186389)) (node (lf 16711622837) (lf 8043744296414825070664) (lf 16711622837) (lf 16711622837)) (node (lf 745557) (lf 6493929530858903093260) (lf 745557) (lf 745557)) (lf 3326217))) (node (node (node (lf 1597587) (lf 3457347) (lf 1597587) (lf 1597587)) (node (lf 125906229436579) (lf 8265123224305089069100) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490495683) (lf 8855464099248444571744) (lf 13490495683) (lf 13490495683)) (node (lf 6913024039) (lf 7231871356900223533078) (lf 6913024039) (lf 6913024039))) (node (node (lf 1302667) (lf 981870490002604060) (lf 1302667) (lf 1302667)) (node (lf 103915460010125) (lf 9150639001836842729524) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449747535) (lf 1103478676735262756) (lf 7449747535) (lf 7449747535)) (node (lf 16040943847) (lf 7674755349754201849888) (lf 16040943847) (lf 16040943847))) (node (node (lf 14429642899) (lf 119856096297044) (lf 14429642899) (lf 14429642899)) (node (lf 169328347856916) (lf 1035953265466703930) (lf 169328347856916) (lf 169328347856916)) (node (lf 14564384979) (lf 909809593067159560) (lf 14564384979) (lf 14564384979)) (lf 1121531563521802424)) (node (node (lf 6375596059) (lf 864776895999770652) (lf 6375596059) (lf 6375596059)) (node (lf 12685058205) (lf 9150593976835685220424) (lf 12685058205) (lf 12685058205)) (node (lf 123710025195679) (lf 7674593209172499939340) (lf 123710025195679) (lf 123710025195679)) (lf 3211543))) (node (node (node (lf 13221601413) (lf 3473755) (lf 13221601413) (lf 13221601413)) (node (lf 12282290339) (lf 900818886352912436) (lf 12282290339) (lf 12282290339)) (node (lf 117661570236610) (lf 9150666050922397696102) (lf 117661570236610) (lf 117661570236610)) (node (lf 8121000009) (lf 7969903249436533407766) (lf 8121000009) (lf 8121000009))) (node (node (lf 5436088337) (lf 900818890849321012) (lf 5436088337) (lf 5436088337)) (node (lf 4228243495) (lf 981884780365381686) (lf 4228243495) (lf 4228243495)) (node (lf 53331750412361) (lf 1103492970789290026) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419117745) (lf 7674638259462424887334) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 101165808402580) (lf 1035947767908483083) (lf 101165808402580) (lf 101165808402580)) (node (lf 65424633159703) (lf 1008911876090396736) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348809) (lf 792726996127137800) (lf 53332287348809) (lf 53332287348809)) (lf 140753999085790)) (node (node (lf 53330676293663) (lf 1026906483659014172) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575599) (lf 1117010363385823316) (lf 12953575599) (lf 12953575599)) (node (lf 53332690018337) (lf 6124994653782087483412) (lf 53332690018337) (lf 53332690018337)) (lf 3195173))) (node (node (node (lf 614411) (lf 3457387) (lf 614411) (lf 614411)) (node (lf 12349472934) (lf 8486403092794760036404) (lf 12349472934) (lf 12349472934)) (node (lf 14564270277) (lf 134705073340424) (lf 14564270277) (lf 14564270277)) (node (lf 1071986469458690250) (lf 7231889373497756303386) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 14161191059) (lf 1080963973643681803) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446957) (lf 8855446061760190873654) (lf 62126769446957) (lf 62126769446957)) (node (lf 16175079633) (lf 1103492972534120516) (lf 16175079633) (lf 16175079633)) (node (lf 2023635) (lf 7453340383171314171946) (lf 2023635) (lf 2023635))) (node (node (lf 120407194837147) (lf 1117019159478976523) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361651925142) (lf 9150593972437638709312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272265) (lf 5682263784414951669772) (lf 15101272265) (lf 15101272265)) (lf 3187075)) (node (node (lf 123708011454621) (lf 8855446047466539712540) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691323553) (lf 1080990361923141716) (lf 106115691323553) (lf 106115691323553)) (node (lf 1153045214162190496) (lf 7674539170375017906196) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3457325)))) (node (node (node (node (lf 286731) (lf 3522875) (lf 286731) (lf 286731)) (node (lf 15235113123) (lf 8265042159511796252716) (lf 15235113123) (lf 15235113123)) (node (lf 13624713411) (lf 8486511200076538052698) (lf 13624713411) (lf 13624713411)) (node (lf 6778806309) (lf 7969903248337021779988) (lf 6778806309) (lf 6778806309))) (node (node (lf 253969) (lf 3449251) (lf 253969) (lf 253969)) (node (lf 26941055082509) (lf 8412724202890844700724) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906463885) (lf 1103492969447112726) (lf 15906463885) (lf 15906463885)) (node (lf 110620845065368920025317422) (lf 8781587012478017601562) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 99516339626117) (lf 1008911878976176192) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466419) (lf 126450682986554) (lf 1466419) (lf 1466419)) (node (lf 5973385299) (lf 675621309442588680) (lf 5973385299) (lf 5973385299)) (node (lf 2023655) (lf 999910180299456586) (lf 2023655) (lf 2023655))) (node (node (lf 720662262378037388) (lf 8043600157037493141532) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 16711688377) (lf 8855401035659521736776) (lf 16711688377) (lf 16711688377)) (node (lf 696349) (lf 6493947545257412608012) (lf 696349) (lf 696349)) (lf 3293453))) (node (node (node (lf 872488965) (lf 3342667) (lf 872488965) (lf 872488965)) (node (lf 12148056197) (lf 9150593961442522431532) (lf 12148056197) (lf 12148056197)) (node (lf 13490495621) (lf 9150621011627589025888) (lf 13490495621) (lf 13490495621)) (node (lf 16577847527) (lf 6494019608349008805910) (lf 16577847527) (lf 16577847527))) (node (node (lf 1695903) (lf 1035913685531148316) (lf 1695903) (lf 1695903)) (node (lf 8707655931444491223180) (lf 1008906378532044854) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12322920488879407095882) (lf 1103512761596231716) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 16040943791) (lf 7453232293481722200100) (lf 16040943791) (lf 16040943791))) (node (node (lf 118209782145171) (lf 126450682986507) (lf 118209782145171) (lf 118209782145171)) (node (lf 103915996995733) (lf 1117019159478976570) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564384919) (lf 747682203089190920) (lf 14564384919) (lf 14564384919)) (lf 2105533)) (node (node (lf 10805829787) (lf 8486367050803601473564) (lf 10805829787) (lf 10805829787)) (node (lf 35738356244535) (lf 9150611991234194735176) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321423) (lf 7231916387398939181068) (lf 15101321423) (lf 15101321423)) (lf 3326231))) (node (node (node (lf 73735) (lf 3318163) (lf 73735) (lf 73735)) (node (lf 15503646887) (lf 1035926877187293236) (lf 15503646887) (lf 15503646887)) (node (lf 126458200178882) (lf 134700240912392) (lf 126458200178882) (lf 126458200178882)) (node (lf 1621361844068073544) (lf 7453205266386399789082) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 14026940557) (lf 1035926879670681652) (lf 14026940557) (lf 14026940557)) (node (lf 11879702695) (lf 1080963973643927606) (lf 11879702695) (lf 11879702695)) (node (lf 12396716465226540187664) (lf 1103489672657010736) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 9445818464107209818288) (lf 7453367402570055188518) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 118759605141654) (lf 1117012563684425818) (lf 118759605141654) (lf 118759605141654)) (node (lf 101717107957927) (lf 1080969471202066496) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 111063023042568) (lf 66526963769429) (lf 66526963769429)) (lf 135255903944894)) (node (node (lf 10625756967207516225552) (lf 1116978477548601372) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 864796144030826654) (lf 1080983764853276756) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510223393) (lf 7453160227091591118868) (lf 6510223393) (lf 6510223393)) (lf 3227943))) (node (node (node (lf 1663115) (lf 3244399) (lf 1663115) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 981883680853753908) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663051) (lf 1103469879031496716) (lf 1663051) (lf 1663051)) (node (lf 1071985919098699946) (lf 7231916395095520575514) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 12013756563) (lf 105562444922938) (lf 12013756563) (lf 12013756563)) (node (lf 11216124835161333678096) (lf 9150611981338590085174) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123709085524113) (lf 1103512763743715396) (lf 123709085524113) (lf 123709085524113)) (node (lf 1728691) (lf 8191264189316566958122) (lf 1728691) (lf 1728691))) (node (node (lf 8043492070650799079562) (lf 774704903452196892) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115288719541) (lf 8855473088855513284672) (lf 106115288719541) (lf 106115288719541)) (node (lf 6107521051) (lf 6272559594774731063308) (lf 6107521051) (lf 6107521051)) (lf 3252619)) (node (node (lf 123708011454609) (lf 8855464061865049227292) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115557105825) (lf 1117024657037197396) (lf 106115557105825) (lf 106115557105825)) (node (lf 6778806339) (lf 828750302298767380) (lf 6778806339) (lf 6778806339)) (lf 3309873)))) (node (node (node (node (lf 1138821) (lf 3309887) (lf 1138821) (lf 1138821)) (node (lf 55528894341157) (lf 9150485875051465343020) (lf 55528894341157) (lf 55528894341157)) (node (lf 1728707) (lf 8855464095949909688410) (lf 1728707) (lf 1728707)) (node (lf 130307497681061) (lf 6125012669280108625942) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 385055) (lf 3416479) (lf 385055) (lf 385055)) (node (lf 1351106279510409228) (lf 9150593965840568942644) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 129756332376260) (lf 1103489671180615706) (lf 129756332376260) (lf 129756332376260)) (node (lf 132507192090855) (lf 7453250305681208459296) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 47832447049751) (lf 1080969473014235200) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282405043) (lf 1008926169741606970) (lf 12282405043) (lf 12282405043)) (node (lf 5973385237) (lf 909808493555515400) (lf 5973385237) (lf 5973385237)) (node (lf 16577781943) (lf 7969903271426765963326) (lf 16577781943) (lf 16577781943))) (node (node (lf 846764701413179532) (lf 8855256896282189807644) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1414164371814629418) (lf 8486484168583169130568) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690001999) (lf 8781343810401557757964) (lf 53332690001999) (lf 53332690001999)) (lf 3260687))) (node (node (node (lf 1409392645) (lf 3244369) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 8855473077860397006892) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893181635) (lf 8634112179761805312100) (lf 13893181635) (lf 13893181635)) (node (lf 7584145509) (lf 7969759134248457289750) (lf 7584145509) (lf 7584145509))) (node (node (lf 1140957193) (lf 94561892663307) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 900819986669961270) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 1103492970520854566) (lf 16040730831) (lf 16040730831)) (node (lf 1974385) (lf 855785095276511268) (lf 1974385) (lf 1974385))) (node (node (lf 14563860629) (lf 136348770959444) (lf 14563860629) (lf 14563860629)) (node (lf 9002857885867424759972) (lf 8043681241621995257920) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16577716439) (lf 909811792090447880) (lf 16577716439) (lf 16577716439)) (lf 140753864851644)) (node (node (lf 10671579287) (lf 8043681221830785957916) (lf 10671579287) (lf 10671579287)) (node (lf 34638576148511) (lf 8855491107652069310536) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610245099679) (lf 8781442889593360089100) (lf 122610245099679) (lf 122610245099679)) (lf 3277083))) (node (node (node (lf 9740205138888510980100) (lf 3457381) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879637157) (lf 8265006135112823734324) (lf 11879637157) (lf 11879637157)) (node (lf 5973286981) (lf 134701583253512) (lf 5973286981) (lf 5973286981)) (node (lf 1630363545429098570) (lf 6272640667264605274138) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 936845490254913676) (lf 1116991672963498036) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12819226795) (lf 8855401025763917086774) (lf 12819226795) (lf 12819226795)) (node (lf 14027448521) (lf 134702926594110) (lf 14027448521) (lf 14027448521)) (node (lf 974899) (lf 8781559997477323096102) (lf 974899) (lf 974899))) (node (node (lf 50031738724379) (lf 1035951066443415563) (lf 50031738724379) (lf 50031738724379)) (node (lf 135802102669479) (lf 8265123235300205346880) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691900403601495457864) (lf 909834881834975240) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 2105537)) (node (node (lf 12953329823) (lf 8265123215508996046876) (lf 12953329823) (lf 12953329823)) (node (lf 175926223028272) (lf 1053965465221333076) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025113761) (lf 8781325800401094754324) (lf 123710025113761) (lf 123710025113761)) (lf 3162411))) (node (node (node (lf 9887652990688889487364) (lf 3342703) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 129204361732267) (lf 1053941275965423668) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893198019) (lf 1103478675124649996) (lf 13893198019) (lf 13893198019)) (node (lf 15906726061) (lf 8781442897289941483546) (lf 15906726061) (lf 15906726061))) (node (node (lf 46732801122323) (lf 119852807700491) (lf 46732801122323) (lf 46732801122323)) (node (lf 16174686383) (lf 900825483422728250) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 1103500669920936016) (lf 1728595) (lf 1728595)) (node (lf 2007221) (lf 7453367408067613327408) (lf 2007221) (lf 2007221))) (node (node (lf 1286173) (lf 8486276978811053899804) (lf 1286173) (lf 1286173)) (node (lf 136902151184567) (lf 963880277192114248) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066907) (lf 7231790286609372577804) (lf 122610245066907) (lf 122610245066907)) (lf 3482023)) (node (node (lf 2885984291) (lf 8855491083462813499420) (lf 2885984291) (lf 2885984291)) (node (lf 9445602264933595545776) (lf 8855419057754612645974) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7181459491) (lf 7453223277486374420500) (lf 7181459491) (lf 7181459491)) (lf 3424565)))) (node (node (node (node (lf 1204363) (lf 3440961) (lf 1204363) (lf 1204363)) (node (lf 11611185315) (lf 1035922479140995116) (lf 11611185315) (lf 11611185315)) (node (lf 1613893) (lf 9150639022727563657306) (lf 1613893) (lf 1613893)) (node (lf 1099004218327990436) (lf 8781343815899115896854) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1187979) (lf 864776899690758172) (lf 1187979) (lf 1187979)) (node (lf 95119232770189) (lf 8634112153373526245428) (lf 95119232770189) (lf 95119232770189)) (node (lf 129756332327052) (lf 1103492970118201376) (lf 129756332327052) (lf 129756332327052)) (node (lf 16175194343) (lf 972878685319921696) (lf 16175194343) (lf 16175194343))) (node (node (lf 10256777044239291965446) (lf 1026930675532202056) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12282388627) (lf 1026943867054456890) (lf 12282388627) (lf 12282388627)) (node (lf 48934106587159) (lf 747680004065902600) (lf 48934106587159) (lf 48934106587159)) (node (lf 206716307161176) (lf 7969930296323065118788) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 4228128799) (lf 1008892084880883740) (lf 4228128799) (lf 4228128799)) (node (lf 12953559221) (lf 8412724213885960978504) (lf 12953559221) (lf 12953559221)) (node (lf 12913148743045081579550) (lf 7453205258689818394636) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3195157))) (node (node (node (lf 4630683653) (lf 3408215) (lf 4630683653) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 819754093865517108) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15503909065) (lf 9150639028225121796196) (lf 15503909065) (lf 15503909065)) (node (lf 7584145481) (lf 909828289865531414) (lf 7584145481) (lf 7584145481))) (node (node (lf 2214731785) (lf 1116987274916986924) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 8412616117599299239990) (lf 7449485359) (lf 7449485359)) (node (lf 1827023) (lf 1103512761730449446) (lf 1827023) (lf 1827023)) (node (lf 7583965233) (lf 7674755351953225105444) (lf 7583965233) (lf 7583965233))) (node (node (lf 12416458901) (lf 1080981567642140758) (lf 12416458901) (lf 12416458901)) (node (lf 9002857885867424645268) (lf 8855337980866691924032) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 909817289648668680) (lf 1777753) (lf 1777753)) (lf 16577847519)) (node (node (lf 14966579351) (lf 8855337961075482624028) (lf 14966579351) (lf 14966579351)) (node (lf 11732412989545260630046) (lf 1008923970718318676) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14967038111) (lf 7453340366678639755276) (lf 14967038111) (lf 14967038111)) (lf 3244321))) (node (node (node (lf 1138699) (lf 3342697) (lf 1138699) (lf 1138699)) (node (lf 101166882275492) (lf 7896107282434980642868) (lf 101166882275492) (lf 101166882275492)) (node (lf 48933703852041) (lf 134703328296968) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407411962059) (lf 7674593216869081333786) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1812127763) (lf 100064886947894) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 8855419040162426601526) (lf 16040583343) (lf 16040583343)) (node (lf 132505178595529) (lf 134704671424600) (lf 132505178595529) (lf 132505178595529)) (node (lf 2007267) (lf 855785095679164458) (lf 2007267) (lf 2007267))) (node (node (lf 85232590831888008332066826) (lf 1080989262411497483) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802505322663) (lf 8412724209487914467392) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272279) (lf 999910174259494920) (lf 15101272279) (lf 15101272279)) (lf 17248952545)) (node (node (lf 12953329821) (lf 9150566931048665137180) (lf 12953329821) (lf 12953329821)) (node (lf 106115691421873) (lf 1053967664244621396) (lf 106115691421873) (lf 106115691421873)) (node (lf 1153045214564909264) (lf 828747003763834900) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3309867))) (node (node (node (lf 95118293082253) (lf 3391859) (lf 95118293082253) (lf 95118293082253)) (node (lf 8633859947400709554314) (lf 8412679166894570913844) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772246211) (lf 1103496267310956556) (lf 15772246211) (lf 15772246211)) (node (lf 1941733) (lf 7453340374375221149722) (lf 1941733) (lf 1941733))) (node (node (lf 10182981046450943836164) (lf 125353654517818) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16174686381) (lf 1008916274136809530) (lf 16174686381) (lf 16174686381)) (node (lf 6107619411) (lf 675616911396012040) (lf 6107619411) (lf 6107619411)) (node (lf 8121147447) (lf 8781560002974881234992) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944730714125) (lf 8043591149838238384156) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526453) (lf 1035937872303784008) (lf 12953526453) (lf 12953526453)) (node (lf 122060489179290) (lf 8191020978444014092300) (lf 122060489179290) (lf 122060489179290)) (lf 3211529)) (node (node (lf 11208532131) (lf 8486313016404165951532) (lf 11208532131) (lf 11208532131)) (node (lf 9445602263833815416992) (lf 8855446079352376918102) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15369789603) (lf 8781415872393642328084) (lf 15369789603) (lf 15369789603)) (lf 3408183))))) (node (node (node (node (node (lf 286725) (lf 3391803) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 900814489111822380) (lf 12013854883) (lf 12013854883)) (node (lf 6644392003) (lf 8855491115348650704982) (lf 6644392003) (lf 6644392003)) (node (lf 15772442787) (lf 7969849205141493235732) (lf 15772442787) (lf 15772442787))) (node (node (lf 11611119757) (lf 3375481) (lf 11611119757) (lf 11611119757)) (node (lf 26941055131685) (lf 8634058110177997701172) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906513099) (lf 1103489670777962516) (lf 15906513099) (lf 15906513099)) (node (lf 62129856929871) (lf 7969903251635556663322) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10537312389) (lf 900825487919087680) (lf 10537312389) (lf 10537312389)) (node (lf 16174686353) (lf 119852807913530) (lf 16174686353) (lf 16174686353)) (node (lf 14698569923) (lf 909804095508938760) (lf 14698569923) (lf 14698569923)) (node (lf 16712130791) (lf 936856486981271620) (lf 16712130791) (lf 16712130791))) (node (node (lf 88521223348365) (lf 8855247889082935050268) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711622837) (lf 8265105225299742343240) (lf 16711622837) (lf 16711622837)) (node (lf 745501) (lf 7453160222693544607756) (lf 745501) (lf 745501)) (lf 3178765))) (node (node (node (lf 1597603) (lf 3195205) (lf 1597603) (lf 1597603)) (node (lf 12148121765) (lf 9150566939844758159404) (lf 12148121765) (lf 12148121765)) (node (lf 125907571876035) (lf 9150612004428334268512) (lf 125907571876035) (lf 125907571876035)) (node (lf 7449927719) (lf 7453232285785140805654) (lf 7449927719) (lf 7449927719))) (node (node (lf 1433739) (lf 1008892087766876188) (lf 1433739) (lf 1433739)) (node (lf 130303739076749) (lf 9150666023434607001652) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 1103489671851704356) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994831) (lf 7969903254934091546656) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 12282224791) (lf 123154631229524) (lf 12282224791) (lf 12282224791)) (node (lf 1387137825643986964) (lf 1080989262411497530) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14967054551) (lf 936831191234035720) (lf 14967054551) (lf 14967054551)) (lf 1153058410180837560)) (node (node (lf 4228112407) (lf 8043645193033766928412) (lf 4228112407) (lf 4228112407)) (node (lf 12684992669) (lf 8486529204579442917448) (lf 12684992669) (lf 12684992669)) (node (lf 123710025162959) (lf 7969741114352389636108) (lf 123710025162959) (lf 123710025162959)) (lf 3227927))) (node (node (node (lf 11074183301) (lf 3539291) (lf 11074183301) (lf 11074183301)) (node (lf 15503515811) (lf 98961684119604) (lf 15503515811) (lf 15503515811)) (node (lf 126457663258818) (lf 9150666053121420951658) (lf 126457663258818) (lf 126457663258818)) (node (lf 8121098313) (lf 6272613645666841002010) (lf 8121098313) (lf 8121098313))) (node (node (lf 5436219409) (lf 98961684070411) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 1008906378532257846) (lf 7449468967) (lf 7449468967)) (node (lf 62127843434569) (lf 1103496269324222506) (lf 62127843434569) (lf 62127843434569)) (node (lf 1153054011731837136) (lf 8781442903887011250214) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 118757994446996) (lf 1035947770391609434) (lf 118757994446996) (lf 118757994446996)) (node (lf 11437512784544503578662) (lf 1026926274868314176) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769431) (lf 909820588183601160) (lf 66526963769431) (lf 66526963769431)) (lf 140753999085758)) (node (node (lf 53330676293661) (lf 1035913683047972892) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575583) (lf 1008926169741606996) (lf 12953575583) (lf 12953575583)) (node (lf 53332689952801) (lf 6272568606372032331796) (lf 53332689952801) (lf 53332689952801)) (lf 3227941))) (node (node (node (lf 1155211) (lf 3539307) (lf 1155211) (lf 1155211)) (node (lf 12349472932) (lf 8633977045384704884788) (lf 12349472932) (lf 12349472932)) (node (lf 14564335817) (lf 134706147213320) (lf 14564335817) (lf 14564335817)) (node (lf 1071986469458690218) (lf 7453250302382673575962) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10403111059) (lf 1080963975456096310) (lf 10403111059) (lf 10403111059)) (node (lf 62125695672337) (lf 9150593966940080570422) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101206673) (lf 1103496271069052996) (lf 15101206673) (lf 15101206673)) (node (lf 2023603) (lf 7453367404769078444074) (lf 2023603) (lf 2023603))) (node (node (lf 120407060603027) (lf 1117019160754192486) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076626847213796245654) (lf 8486529200181396406336) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950553) (lf 5903624713299868942348) (lf 16711950553) (lf 16711950553)) (lf 3195139)) (node (node (lf 12953329809) (lf 9150593952646429409308) (lf 12953329809) (lf 12953329809)) (node (lf 141300197744817) (lf 1117019159478976596) (lf 141300197744817) (lf 141300197744817)) (node (lf 1859683) (lf 7969687075554907602964) (lf 1859683) (lf 1859683)) (lf 3178801)))) (node (node (node (node (lf 286739) (lf 3211583) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 8412616112101741101100) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 8855446081551400173658) (lf 14161584323) (lf 14161584323)) (node (lf 6778560549) (lf 8191264177221939052564) (lf 6778560549) (lf 6778560549))) (node (node (lf 385041) (lf 3539321) (lf 385041) (lf 385041)) (node (lf 1351106279510458404) (lf 8486511179185817124916) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027366541) (lf 1103512760656707606) (lf 14027366541) (lf 14027366541)) (node (lf 13503521126143666798638) (lf 8781623041275036631066) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 810733704834072708) (lf 1026926274868150283) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3691421747) (lf 131948912214074) (lf 3691421747) (lf 3691421747)) (node (lf 48933972369429) (lf 693635708220506120) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023639) (lf 1071967774337515594) (lf 2023639) (lf 2023639))) (node (node (lf 846764701413228692) (lf 8264961085922410414108) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 2039993) (lf 9150548940839411433544) (lf 2039993) (lf 2039993)) (node (lf 1826911) (lf 828747003226963980) (lf 1826911) (lf 1826911)) (lf 3162383))) (node (node (node (lf 1409359877) (lf 3440975) (lf 1409359877) (lf 1409359877)) (node (lf 15369412773) (lf 8486529189186280128556) (lf 15369412773) (lf 15369412773)) (node (lf 125907571875973) (lf 8855491120846208843872) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911015) (lf 7231889371298733047830) (lf 16040911015) (lf 16040911015))) (node (node (lf 1695919) (lf 1080949681804935196) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488486540) (lf 1080963973643714614) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448523) (lf 134702523793446) (lf 14027448523) (lf 14027448523)) (node (lf 16040911055) (lf 7453250307880231714852) (lf 16040911055) (lf 16040911055))) (node (node (lf 963870386419851410) (lf 126453166162004) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 99517816152213) (lf 1117024657037197370) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415255) (lf 765696601867108360) (lf 135804250415255) (lf 135804250415255)) (lf 2007277)) (node (node (lf 10805829783) (lf 8855301932278463594524) (lf 10805829783) (lf 10805829783)) (node (lf 35738356244511) (lf 8634112164368642523208) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101321375) (lf 7453277316283856453644) (lf 15101321375) (lf 15101321375)) (lf 3162395))) (node (node (node (lf 188423) (lf 3342687) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 1080962874132086836) (lf 127005875298467) (lf 127005875298467)) (node (lf 1646665) (lf 134700912082952) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 6493992588950267789338) (lf 1925227) (lf 1925227))) (node (node (lf 11879587985) (lf 1053941278180196404) (lf 11879587985) (lf 11879587985)) (node (lf 12819243183) (lf 1116992771199762486) (lf 12819243183) (lf 12819243183)) (node (lf 12396716473473078771728) (lf 1103496269726875696) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1153054011731607728) (lf 7674755353052736733222) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 118759605141652) (lf 1026943867054456839) (lf 118759605141652) (lf 118759605141652)) (node (lf 105015777091751) (lf 1116998268757901376) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426865737) (lf 114361557975048) (lf 66526426865737) (lf 66526426865737)) (lf 2105593)) (node (node (lf 10805829789) (lf 8043744272225569259548) (lf 10805829789) (lf 10805829789)) (node (lf 1581121) (lf 1117012562409111636) (lf 1581121) (lf 1581121)) (node (lf 53332287299617) (lf 7674521155976508391444) (lf 53332287299617) (lf 53332287299617)) (lf 3260711))) (node (node (node (lf 1155085) (lf 3260783) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 1008905279020630068) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979639883) (lf 1103472078054785036) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177963) (lf 7453277323980437848090) (lf 16175177963) (lf 16175177963))) (node (node (lf 14161240211) (lf 109960491499578) (lf 14161240211) (lf 14161240211)) (node (lf 11879702701) (lf 8855473083357955145782) (lf 11879702701) (lf 11879702701)) (node (lf 132505178546321) (lf 1103496271471706186) (lf 132505178546321) (lf 132505178546321)) (node (lf 1108019663920054450) (lf 8781559999676346351658) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 981871590655615114) (lf 8043555121041219354652) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12416639157) (lf 9150620994035402981440) (lf 12416639157) (lf 12416639157)) (node (lf 52232909840411) (lf 6493920523659648335884) (lf 52232909840411) (lf 52232909840411)) (lf 3260675)) (node (node (lf 8265006124671624773776) (lf 9150611967044938924060) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115288670369) (lf 8265123247394833252438) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181492323) (lf 7010483405318030360596) (lf 7181492323) (lf 7181492323)) (lf 3326257)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 10773132750418740527108) (lf 981879282807242796) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1859779) (lf 9150612001129799385178) (lf 1859779) (lf 1859779)) (node (lf 125909316706469) (lf 6272586621870053474326) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 647199) (lf 3383707) (lf 647199) (lf 647199)) (node (lf 97318390292645) (lf 8486529193584326639668) (lf 97318390292645) (lf 97318390292645)) (node (lf 114362766885004) (lf 1103492969715548186) (lf 114362766885004) (lf 114362766885004)) (node (lf 16175194347) (lf 7453277327278972731424) (lf 16175194347) (lf 16175194347))) (node (node (lf 10256632915856606773254) (lf 1116998270033264704) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12148170915) (lf 1026940568519524410) (lf 12148170915) (lf 12148170915)) (node (lf 48933972254741) (lf 1071938082556772360) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577650871) (lf 8191264200311683235902) (lf 16577650871) (lf 16577650871))) (node (node (lf 1302559) (lf 900805692213379100) (lf 1302559) (lf 1302559)) (node (lf 1414164371814629402) (lf 8634058121173113978952) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232909938767) (lf 6272613637970259607564) (lf 52232909938767) (lf 52232909938767)) (lf 3293455))) (node (node (node (lf 2483134469) (lf 3293521) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 9150620983040286703660) (lf 1368103) (lf 1368103)) (node (lf 15503794371) (lf 8855473108646722584676) (lf 15503794371) (lf 15503794371)) (node (lf 8121016421) (lf 7453277321781414592534) (lf 8121016421) (lf 8121016421))) (node (node (lf 2214731789) (lf 1026915282369413164) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 7896107283534492270646) (lf 3288719403) (lf 3288719403)) (node (lf 1695947) (lf 1103496269055787046) (lf 1695947) (lf 1695947)) (node (lf 7584211025) (lf 909828290805055524) (lf 7584211025) (lf 7584211025))) (node (node (lf 12416458903) (lf 981902375839809622) (lf 12416458903) (lf 12416458903)) (node (lf 9002857885867424759956) (lf 8265042170506912530496) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967038103) (lf 972862187813158920) (lf 14967038103) (lf 14967038103)) (lf 17248936159)) (node (node (lf 12819095707) (lf 8265042150715703230492) (lf 12819095707) (lf 12819095707)) (node (lf 96111964126363120197550110) (lf 9150639012831959007304) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967070927) (lf 855785093665898508) (lf 14967070927) (lf 14967070927)) (lf 3293467))) (node (node (node (lf 9740205138888510980100) (lf 3539301) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416508069) (lf 8486367063997741006900) (lf 12416508069) (lf 12416508069)) (node (lf 48933166948361) (lf 134701985955848) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630363545429098538) (lf 6494001596149522546714) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1204243) (lf 100064886734902) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 8265123229802647207990) (lf 16040452267) (lf 16040452267)) (node (lf 15101206735) (lf 134703329247300) (lf 15101206735) (lf 15101206735)) (node (lf 811059) (lf 7453277332776530870314) (lf 811059) (lf 811059))) (node (node (lf 32437673615379) (lf 1080987065200279648) (lf 32437673615379) (lf 32437673615379)) (node (lf 105015642841255) (lf 8412697187890150195264) (lf 105015642841255) (lf 105015642841255)) (node (lf 12691900407449987481672) (lf 972885277557686280) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 17249018097)) (node (node (lf 15100813471) (lf 8412697168098940895260) (lf 15100813471) (lf 15100813471)) (node (lf 175926223028256) (lf 1080987063388209236) (lf 175926223028256) (lf 175926223028256)) (node (lf 141302345490593) (lf 6125012668180596998164) (lf 141302345490593) (lf 141302345490593)) (lf 3195179))) (node (node (node (lf 9887652997286160605194) (lf 3457393) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 129204227498147) (lf 1080962874132299828) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698537163) (lf 134702523580428) (lf 14698537163) (lf 14698537163)) (node (lf 16175177957) (lf 855785094605422618) (lf 16175177957) (lf 16175177957))) (node (node (lf 46732801187861) (lf 119856096297018) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607919) (lf 1080969471201902650) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839167571) (lf 1103512764549021776) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 7674728336952530599984) (lf 2023543) (lf 2023543))) (node (node (lf 18143888236565) (lf 8855211860285916020764) (lf 18143888236565) (lf 18143888236565)) (node (lf 1515703) (lf 981894675970031688) (lf 1515703) (lf 1515703)) (node (lf 122610245001371) (lf 7453151215494289850380) (lf 122610245001371) (lf 122610245001371)) (lf 3547567)) (node (node (lf 2886000675) (lf 9150666010240467468316) (lf 2886000675) (lf 2886000675)) (node (lf 9445602264933595545760) (lf 9150566962934502342742) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15504023779) (lf 8781388850795878055956) (lf 15504023779) (lf 15504023779)) (lf 3473717)))) (node (node (node (node (lf 1335435) (lf 3473729) (lf 1335435) (lf 1335435)) (node (lf 12148056227) (lf 1080958476085788716) (lf 12148056227) (lf 12148056227)) (node (lf 55531042054213) (lf 9150666044325327929434) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074083391570215076) (lf 7453205264187376533526) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1302673) (lf 900805696709787676) (lf 1302673) (lf 1302673)) (node (lf 97318390243469) (lf 8855473082258443518004) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 1103503965234642976) (lf 1695823) (lf 1695823)) (node (lf 132507192058031) (lf 999900283084193824) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84023517546408279781031942) (lf 1080973871060746312) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 819754100241744018) (lf 1035951066443415610) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 52232775720983) (lf 765694402843820040) (lf 52232775720983) (lf 52232775720983)) (node (lf 1153058410315284696) (lf 7969930299621600002122) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 6375612447) (lf 1026906483658801180) (lf 6375612447) (lf 6375612447)) (node (lf 12953559213) (lf 8486511190180933402696) (lf 12953559213) (lf 12953559213)) (node (lf 123710025195735) (lf 7453223273088327909388) (lf 123710025195735) (lf 123710025195735)) (lf 3227925))) (node (node (node (lf 4630814725) (lf 3539287) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912193109417990) (lf 8264961099116549947444) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15503843523) (lf 9150666049822886068324) (lf 15503843523) (lf 15503843523)) (node (lf 8121016393) (lf 7453340372176197894166) (lf 8121016393) (lf 8121016393))) (node (node (lf 3288473609) (lf 819754091852234763) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 8486403093894271664182) (lf 3154468903) (lf 3154468903)) (node (lf 1958095) (lf 1103478677137915946) (lf 1958095) (lf 1958095)) (node (lf 1657386792661942320) (lf 8191264186018032074788) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14563942549) (lf 1008926172627337306) (lf 14563942549) (lf 14563942549)) (node (lf 1499191) (lf 9150485886046581620800) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 936838887815544840) (lf 53332287348821) (lf 53332287348821)) (lf 16577847487)) (node (node (lf 14966841503) (lf 9150485866255372320796) (lf 14966841503) (lf 14966841503)) (node (lf 106115691372719) (lf 1026938369496236116) (lf 106115691372719) (lf 106115691372719)) (node (lf 8265145767599913156766) (lf 7969849200743446724620) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3277089))) (node (node (node (lf 106507) (lf 3359083) (lf 106507) (lf 106507)) (node (lf 101166882275492) (lf 8043681235024925491252) (lf 101166882275492) (lf 101166882275492)) (node (lf 5436416009) (lf 134703730999304) (lf 5436416009) (lf 5436416009)) (node (lf 131407411962027) (lf 7969741122048971030554) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10134659219) (lf 981884783653765174) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 9150566945342316298294) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101206729) (lf 134706147819630) (lf 15101206729) (lf 15101206729)) (node (lf 2007251) (lf 909828291207708714) (lf 2007251) (lf 2007251))) (node (node (lf 85232590957989897477251082) (lf 1080989264223535204) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 135802505322647) (lf 8486511185782886891584) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564384969) (lf 1071967769371164680) (lf 14564384969) (lf 14564384969)) (lf 17248952513)) (node (node (lf 15100813469) (lf 8412724189696705167388) (lf 15100813469) (lf 15100813469)) (node (lf 106115691421857) (lf 1080989262411497556) (lf 106115691421857) (lf 106115691421857)) (node (lf 1013431976446263456) (lf 7010456383720266088468) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3375405))) (node (node (node (lf 10537279629) (lf 3424627) (lf 10537279629) (lf 10537279629)) (node (lf 1053937981860438154) (lf 8855401024664405458996) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15772377291) (lf 1103500665357533196) (lf 15772377291) (lf 15772377291)) (node (lf 15906676909) (lf 7969849208440028119066) (lf 15906676909) (lf 15906676909))) (node (node (lf 10182981059645083369476) (lf 126450682773515) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106114751766673) (lf 1026930672914726970) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839151171) (lf 693631310173929480) (lf 5839151171) (lf 5839151171)) (node (lf 7986798679) (lf 7969930285327948841008) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888187405) (lf 8264952078723155656732) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526453) (lf 1053952271081701448) (lf 12953526453) (lf 12953526453)) (node (lf 120410617757850) (lf 8781316788803793485836) (lf 120410617757850) (lf 120410617757850)) (lf 3227913)) (node (node (lf 11476967587) (lf 8855247897879028072492) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 9150593984532266614870) (lf 1597507) (lf 1597507)) (node (lf 15772475619) (lf 7453277320681902964756) (lf 15772475619) (lf 15772475619)) (lf 3424567))))))
set_option maxRecDepth 524288 in
private def p32502 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f347d750b1858a068c854d0a91c6142867658ef31cfa3b946a98dbd057201840fb80bf005a0a24850826ea15f131c856cf111e8e3c4a7f4ce5b1cde364c7338051058a017c1448fe8a15740a413950a99a8e02fc3e850a78d2e42963a8874aa05340a43da50a380c20b141a18e371a4a38c46c380bf072207dc016828904e642863ee884d0f1a01d240acfdf07f7213440a43f387f61cb41f9509f9d920d0c71e482d902e20b284ec8910f5d426e44288930f8e1f343f48219047a18d4175509981b2045a84bc1af0161425620584328ed31da41394f3b80d63cea849c0510479424606384a301351e563ca809aa11f1af4266503f80a240fa846c5650bc9422e06984b1016142260699087896602c2842c2f30161420e17a80b08f4321c43d05059813641643c7508186ee0d8a83fc77b00b541f60368498a0f7001c0295079857e3eba83bc0d320e920ae449882aa0eb01ac16580b0a0e7013404d878f11221dec02b80071f653f4e04d8fd30231120e0368482a0e30b34058506f89ca1b42836c05b20060732835c6bb099941a61a187d0a0cf09cc007815aa0cb00b403a5063a0021f623ccc7990135418604d878f11221dec02b505f809a046282ec15b0b0e058282dc3ad03913d362e38f4ca0b3224441984cca0af400441a50558f1e026a7d9cfb304794106820809a90fb225443e86d8a09b01348265053a0021faa828c40b0889413e026805aa09b00c4029504b817a0ae43e85049809a3f2a823c04d0066116402a504587a20bb27e0c5c709a11f460268fdf109a1f4411d800f000e3f027efc04d0f061eac7ef504382ea072a820c795102721c4409503f81ba068403183910686056c816903d9faa1eca81dc84d0fb940e63c8809a9e9b026c2688f4d0f1d40de16886c6a06b40841ec5033a0060722818c04d016a01c402a902fa0021e2a816c0dd022d09b6031826c900f2254403502b809a02f40cd81c9022e3f543de502990e21f6a813c071204b1f74426878ca047019c065829f1fd94086445881ca03f21ac349501d9faa1f62445c88d11151e5e3cb809aa0370c441924f6d8faa3db41744fe983ee3fa47d74f9387aa20167c98804a03309541b14f999f320c8a80bc4e50d9940561888322a0270ff47e8c0c91fa140463ce88930ef9403e25a80b0a01b0b841324877813e029443b4ffd86223ff23b4c09b0ed21f5a805c8910fa940260df80b0a00f0f3c1765005910a1f32801c7bd200322143bf4ff580a23fd27ffc04f01363f4c08f4ffd864608241cb4ffb912e20127fcc40d09393fde02f828d00e93f6e3eb8fdb05d53fd601780528f13224c3c44fad9f5a0baa7f9c4890d993fc63c787d5013605641394fef819a3fb602180889fd7018c02881f71fc23fa613787cb1fcf224c3eb4fe583ca0ff27f1c0511fc11e4e3c9809a8f931f247f0c1f704793f7e0298005022d3f763c48fdb91261fa27ecc06d095e02c27ebcfd301351fb63f6809a9fab22143d34fd38f4e22143c947ed8f2a3d9408b47738ee61fb27e8c067030e21da7e7c8910f451d9602787649f9b013c01880bd1f97014c7d5c09b1f561dea7e4c8710f693ef67de87c89f8f068408b4fc591221f227e1c8930f611db604d87b10ed3224c3c8416f80d205ba3b2c0dd01361e3c3c887930eca1da43b687b90f621e9c0e5815d0b2204623d4c7a910e21f3a7e0c11700a63efe3d18fbd91221dea7ddc7bb1f73224c3ce4f3186223cc4443889710f53ec60358fb09ebb01b47ae4fb78ee61f427dac1e50bc5218644a88609f671f4404d87730f2d3ec616a827e82e701a40b94faf83ee08ea0b9c0e702e53eb604d87e71f5722443c74877808202223bac77510ed3ea61178f709f4f01a40b94f8d897a17727c4c4df0d8d200e3a8869d0e8d1dde3bb880284133e344024207840e08243774a299f1228a27d2c12b06cd3e8e03f849c9f0b3e144024fa186223e7e38e83251f3322243f9c8950fe520ee37a8f988ef320ec3bc88870e393e761d287349f371bfc2904f99862a0cda7cbc6f10eae1c8238fc6f10eae1c7a7cac20300513e4e3bc88189f230f5c1a48f8f90321fee44b87fa9f1b225c3f84f8b861e0c927c4c589143521fe43f86d89f0f1c143a34f85912e221a7c1c6f10e3d3e0644b883a8feb22343fa42f786120bdc0584f7f804600943044f7d8dba3cf27bdc2d504f53de6169827c9eef1d3c390429b83fe0a6c13d4f758a6e14c40784f7380da12dc20984829ee31bd41be839d06691c9e3ac87268003001c00082b9047a3dbe17587c91edb22443f34f6b897a06f429b85be9ed31d541cf87349ecf111c38984449ecb21c43d44f63815200a2101c20104061bba7b0c713096e111a7afc4b708893d7625c84829eb71b1c36882d11eb313040584f5789663d560d985be9ea71d6c3934849912221227a8c5d5096613ca7a7c0cf06153d3644888329e97176c39a45d38ba61cd27a4c6f5045e18827a3c4b108c63d162058446844b08cc11280289e871a0436f8f41874e1cd279fc6df1e7b0e8439a4f3b85ae09fa79cc20504f5214644a88509e6f1b7c79ac6810e693cce3178f249e6317ac36c4f2f89b613b4058416d81de05b2796cf2d17ae150c5fe4f2d8a8e15345e14f2b8dfa1c72794c71d0daa0c8a793c313075a0e52792c20505a6094a791c2e5051d) (ReplayFast.packedGroup 6 0x216e40b885c909f205c4274843902e210a41cc8171071213642688729097213442d484190e2212a418c87110811efe43887be8ecf224c3b348279126209a3e2c8930f891b6644186d8905f220436c482590f61b62256c83109591dc641784ac8813209420440138ee2004a3b7c76f00251dae3b580128ecf1d9c00947638ec6004a029c0bd009a014a7bcc05120f13dde06e804f1f8d3db60358f789ebf01ac7bd4f538de23dda393c6f10e4d0a6e035829a9ea31bc47a94f3981a23d4230dc6f30c350ce637a833886771bd419d428380d60a0a13dc06b04f509f6035827c84ff01ac13f4f1580d63ce2140c06b0501022603380888c331bcc30c46218de6188230ec6f30c39187e379861e866f1bd419b433d8dea0cf219ac6f506691c8637887208e4b1bc439247238de21c8a0b6c06902d905ae034816a82e301a40b84ef388263d7a3ebc4910e691ede3a9873480b70b74807405780b6015c7658ef30f6e3a8473e8d530efe38140998f008f3b3db4137477f8186066406d8177005e3fd43be877f112622143ce87bd01fa16240e547b7826e3c0204dc67d0e69015e02d809b0f6e0aec3eb80571cb6364c7338e4d00be0a240fb902c80af068c78a805100ae351c6d48e95017e00b41e8817900a740cc0294f1580c20aec7608d431d26368c1c880bf02f200b41448f148faf1f5409882bb00c61f5c6f18e5b1a6a364c0fb828904de3f863ec88850efe42423ebc06302620aec0d183910fae07dc13987d9110a04dc85147dd9a2a05f468347d780c6368c6fc828901b605f4138902902b5026e02d809b0f6f39bc7618ed700c2068c1c882c503ee09cc3ee884d0f6e3bc409b8e970fae04cc6ff47d780c2036c0bb815a8137016c04d8e671d82351c0d187d51d2a0f443eb8dfb02663b7a407c5cf08ba41b23f2c60500511f5e05f817720663fd23eac1371dbd1f362478ee68f23161407e478f852613263fb83b990f21f9204dc05b20f6132402b8d351c9a026c6f181331cf1015e0fb80630576068c1c8805704e61f5c449880f0f1e04cc1dc8e9a8f1f0e440d182bb2155132615d8d431cb63a4c05f81a307220f448548df902663b2204dc3d1033a02fc0fb805100c60aec0338ff50ef61dfc44888850f1e1f543de87eb013609bc0e681c9208a0a1414384c902ea394c7f78e8480af0aec03181f7072209cc3eb88930f221f6444287cd0efe1dac0d1805101b63d5c0bb8d3b017e00bc04d8fe10026015c24f862307fe113c22350ab877237c2854c1770f62072283dc0630576016c83d81f7026e04c485188850fb209cc1c88e78a1471dfc6a6909b9c06424605f8ff49e9712447a5507f8eba1b4283dc05b026e3b22833c0510fb2426c3eb502d84de1f5c44987e91fe1409e813817902ee35da813cd9d02fa37c27f8c2bb01860f441744f5780c6068c1c890ab02b53cd62e38ed28f63018c3df87bb10e2224c3ed87b120cd3c5681382708f6b1d841cf8f348f4f01840d18391058a07dc1a190b104e51e8e0d18051068640b211ec5d51ead016e3d387b51d963bcc73e8ee51aa638fc780823d01ba068405f81f700c20ae402887a31c0a016c09e907f1d41016e3d18e05034207dc03082b900a205d40c38ea10f5e01fc02d47af834202fc3bf88850f7a13162c181ca80b702fc02d844f0f5e09bc3eb88930f221eec3f4809b03960bac24f85c1098a1ad42798f128f5f02fc02980331e22016c2478f131f5e117478b8f15097a149c83d47a381ba068405f81f700c20ae4028802f1fea1dec44887630f463fc40098119093e0ffc28d87c8847b03740d080bf03ee018415c80510f5e3a8411e817502ee381483fd07f1fd609bc31187d90fae2214449877f0f221fa4029805b01360bac01990aea0ff02fc15c805100ce0a141438eb90086022405180cd06623c4c7d78f1721221f2428d852702323c543d1845d112241fa3e4c05120f611343bd862311221f22848c025021d41ee029805b0066113c8288f10a0bb188c2254fafa122128c2e3878f11221ee441981cd05ca133a11ec0dd03420184028815d0f661ec444288930efe1f343c887bb00a6016c11e809b039600cc31184c521591ebe06e81a1017e07dc03082b90f5e09bc3ec88850efe3fd409e8e048f5f032405f806100ce0a141438fd11d7238140218ff501121dec0ba88910f5e05723dacfaf1d863b046a18e5b1c4e018c1c881a301ba1ed482e4fed80c6019c139827103ea0a147f68eac8f6b02fc026839100c60aec3d987b5110a21c43bf87db20f542860268052a0f741ec1394fe99fd2047c820c7ab07f60ef27f4c59720820ef27d7c2c51f5e427c1a18e1b1c6e3494718806103460e440fb82730fb21f5c44288930efe203c7f48e1f07730f441dc4fe9817e04f47fa8dcc9f5f0b147d78d351cde386c05f81a70fa13ebe162805100c23ebc0d182c521523b5a3d3d0a10f4e3fa47618ec11a86396c6d182bb00c60e4405f828904e21f74426878d20c93fa61a190a31c351e9e8508fe9214201840d187a71d863b046d182bb07220a2413890b18fae224c40783bc8f4f068c0308051058a42c46a48ed71c6e36bc1c881f701ba02d401682730fb21f5c44288930ed61e9c3e687910026047c120809b21670ffc28d8623093e1132858c2c500a201848588faf872207dc13987d9110a)) (q (ReplayFast.packedGroup 6 0x3f8402187c7019207dc15b823b1fc61c0486d4ff5817e11747fa50db83ee014415b80631c06036c848802f0ef61df43b1900b1f7217c41378273050a0e4c044817521a303ec86880fca19f3f8402180bf07c604f409b8143219e3edc3c19091209e4354706845d091e382a867c7c7019206c405f81f700a20adc031823b1fc60cfc380862321b21dec3be900b1f7209bc1398285072602241e6817505ba436c06d802f01f61d8c07e90150be2433a86dd09d1f9e373470881a101ba219408c815d094a12ac28d856b1c1608f470750d9817e424482790d51c1a11747a38e0a9fc31f1c75b87c7019202fc02882b700c604f409b90d31fc237d47108175050a036c84881a101121dec432801b1f9e3f1424f81191fc6435e28d86230899435605f9091214200cc70450d383ee014415b80631fc20a1c6fa80db212200bc3bd877d1f8a402c3b18fb904763f8c13985f101f603f4380839321a34054867c4fb219720943f84fe1817e07dc15b90ab04de3f846fa50bf879a1c3c85ec2dd0e89004e00980b91a0e004c69d80c703f6015c62f8d59217e1e6c865828505c63f44248848f0e6a35341f48d551a2a050c85e8d5aa19707ec0638d59011a07dc15b887104de188c3ec8fd521963532866c68f1abd3d2e7a581eea19704f468a80db026e050c6928d5b0232146c28f8d5d096608f47f7844ca17f07dc0288d3d050e21c486590bf1a29432e15b8d3d050e09bc3ec8fd50c46031c6ac808d00c6036c01d8d4d0ed60ffc09b8d250232146c864c4b10899431e66c87350c4e41fe39c8f0e88071c3c3a242ad89be41fa009c1fb080634ec0fb8051056e018c683828910e209bc31187d920763f543c682ad026234940d080dd02321e5c28d849f089a0ffc205801300723552156cd070fba0ab468a50c585ba430e25f80b0855b00d403842a9855a1ccc1544403880634ec85fc13d1a99100e2018d3aa17313843684fdb856e3f6c137506783ee0adc143906704dd100e0fd8057080635323cdc04301920a94267c1890111100e68a80db18be03240fb8051056e018c1d583e321720a141438d3d008602240ba8189026e050c6928d5b034242c41a28341217e133c6ac8491091e1cd46aa8739007a145c33480fd16961e6c1eb8fc50ec6206c7f185f1080621f2267c4cf2183128c25290b6899f21943ca88331eca133c2668545023142fe6ad8d1518be0b9435e8d590922123c39a8d55217b1ce428b8669169542ee3398734a173036c0fb8051056e018c438826f0fb23f9c81d8fd50fd20bac09b81431a4a356c0d081190f2e147c34490b79aba1d0c6af506783ee0adc01d9066a16b10ac33e8f7d0c3142c67bc87a91eed42be16e80b0a1470b741e64ed180e2001c13745d7879e0f320fdc5d71d26030c02b8d4303f6368c1448179005a01c4768878a83f707ec7645045a002413a3cec2b700c60ba43ce87eb000e3b4680090a084e306640bb802f00a507ee06182b70756428c6fc80410266389c0a08ed103f609c4818c461209d09c614280c303321e143d7883902ea02240668ecf08ba173c40782e509a507ee0cc904503f61dec850904f0066117481841fb81ba3f3c805887904e209bc381851d072607ec856c3470eee1b623d7c0dd03321dec84e87af02b942ae0fa8031215309bc83190a0a147030c0cc8f7b82ee036c0178f7b2141426601b81f520f701c4812d02504dd41b62cb81188baf175c8365079867e0d447bb8e26a0db368c05c828920ca37e40be803500e21e2c80090a11a85419609e8ec8a0bf3efc8505055a0c60152825c411081e1bba822cfdf1eee40ec7b2826f0f02001c8505033a1423efc7bb45d78bae3b22818cecd091e3b3a7fac6bb094a13322ebcd43017e015c3e385d7027a37e22ebcead00860f8c06481b1196a0eac06d802f026e050c8508e271da21dec0d08ff51f9e05d408c808903de147c15382a51da6175c39a502d8ea61c3c2d487449feb00bc06d81a121421dec3be8fcf1f72045c08c80fb061e1c0c19183470ff61fc23e3c0bf056e00c414381f504de1f647f390010f8e1fa402a82190c860baa7f7c5070afd3fae3e387d89fd305f41b44fab9f5642427e6c77d0f1201ca7e3c13d1bf53f0628d844a9f6705d40444fafa1223dee3bd877d213a3ee47b0c79102b93d5e7a584f286d3036c442436186c21b9c1b44897818e3eba44ac1ab1fd11d960d28764901f0134407479d856e1e72449c0511f6522460cd8fcc911b3d8429d488585823d5a441c4a31f81220615d904490ff017c818487b8336426243cc19b20bd21d60cd904a90e7017c8324871857e3faa02cc04d00b10156026805482b701840ad423b80a208ea03ac05f00e901e602f807884df018c137415d80c205720b0c06102c101c602f807088e30194238415f80c2057a120c051048108fe028823e823f013c08f4119809e046208dc04f02350476027811c822f013c08b447380ca11ca039c05f00e501de02f807684e7018c139427180c609c2434c88d10fd1ffe44687fe90a7223442947e1912a1f823b5c8850ed51f1e44287c68f3f22143cf4865912241523b1c8910ec520a6448886890472244414482190462082406c82310191fe641187f8895b21e4256440990f2102242fc87910c9215643c8854904b225c412485d912e217a40bc81710e9) (ReplayFast.packedGroup 6 0x123c4008e41208e1e043df81410396172c7224801a1ba0104142808902ea030c0a087af209e411c2308f1a895b37d402181990186070c06684c303ee014415b806307564374142808902ea123c0c790d507421dec3c0909d1f8a402c43287bf04763f8c13981cb0e02189c1c98ea70692383440081bb027612b487685c505ba3c82706c1c3028e14f47064ea7833203747534e0b9f663bf402b8e0b1a6a401c7424e0b9f66032482180b31dfa015c3e08e0b026605048038199056e390c78f80dd10ea0d141a0877180a2018c230904f0ef63f3c7e2886510f23f8c28f851d0c4e189443487709c17401c705480f901e11741e7904f21da1dea803c0b3013e028415b845f0d7a413c3bd90070f05410e0098e4c9f673bf40fb805100ae0eac86780c31f6634d474290d31bc6010409981411c363a1c0cd845d0b9e131c82782850f0202243df90429f67433c77e87c11f6601040218df49f673ecc099814121be0a140448175018643f47218e4508be1af42e7904f20ae134a87ec0c321fe030c78f87af2061437e0cc80c303ee014415b806304de21c426387d91fce188c72190011faa40e406e904f21be21e27d9c1990186070c0fb80511bea382c2638285011205d40c787330e5a0e841d2906300a207dc06181991c16131c3688fb321fa38363bf8e0d0276373287ec0c321fd382e3bf8e0aa19f3bf40fb82b700ae0eac0098d351c9a1f1c09e81370286394c6f18e1b219e010c017909101b20a143bd877d0112402c7dc817521f9434e0fb82b7005e42443e3877b0efa394c7e2900b1f72010c11d8fe304de09cc38082851ffa0c4c044839702ea202407d87ff01b20d22263c2b700c609bc7ed87d91fce400481c84c7209d37d63e390d302ee37d287fc45f0f5e413a87ec2731ffa03ea7b7c2b90c4e1ae47b790929dfb07ec72d4efb89463bf40df8efa9dfb127c25280b105ba3bf287dc627218a3bf287bc4a321ee06fc77650f7893e129405882dd1ddd43d640686d8a1e3041410f80289fdf145c07e4fb3838614f42e785e5185e0b945b047c18026030c0cc81fb00a20adc03180570f823ecc050809f019a35640a090f31ab6173c86088650f72175c0e64fb380ae07ec00987c102660104061819903ee014415b806318be349406e81411ab63ecc6ac8fef0f2e1e4c81d8fd504de0464142851f011235740c590b78922419e39d87349fdf04cc69280dd18be01047f782850112062c24887350e721cec8784fef83ee0adc438826f1fb61f643448fd51abe046428f90f49f67019c0318fef0b9e1e5c432903b0f7209bc0e582851f653fbe24f84a3094a357485b8d5e8f833fbc0668d151ab205dc3e04fef80ce030c0cc81c303ee014415b80631a2a05dc06d902920ce0e4c69e804321ee356487c826f050a02242478491031e355439683a1074a00f48318fef0f2e1e4c4498fb70f3e1dac11d85f10e0243427f7c2b703ee345406d819902ee40a46aa803d00c6014406190f904de419c1c9849f1fde35742558d5f05ba02c40dd8d2521620d142ca81cb0f7a1e7c802876b1fc617c486845958b2a164c08c903d02b93fbe24f8d551a2a06fc3a18fef1ab6145c5a582e50d922fa27f7c5d10a4e119c2df8fef088943e60cc87d90fb63f9c7ea8fc90f7e40e40ae81cb093e15ac2c985c11aba06fc2df851b023214dc69250f781860adc03190f704de225c6ae87431abe129435d8797109a1a3a87bcfe7218240e2707c49f1c16128c2528e0f1c2242de0df90ae8f83027c05080c30332014415b806321e60f341e781c90f721f0443286bb094642da87ac7431ab943ce19f8351216234923e0c09f01420adc3e087b9200f1dcc80390eca17b42f41e650f19aba12ac6af47a181fa1e843b750638cd617e430382348f3b102c226401383f607dc15b8013017e1e7483190a91b3943be850802d1b7143b60fb8fc521d308ec871c33f0799418e3ce8013017e07ec0fb82b720c604f46dc90a9851200b485450dd817e07dc15b887104de3f6c3ec863d2089418e3ce801303f6437483150e18a6e113286ec0bf03ee014415b8063026e050c86782891aee361c06d802f2122068487250d98232438c7f150cf83ee0adc438826f0c461f6480090d8a0c707dc15b8db91c060a24848906304dd426e2b5817502b93a9e2c1815c8f3b1e7400981fb00ae437474d87c71d22010c05f81f700a20adc03181331c3e068406e81411d4e438414290e9019a3a9422e909b209e1dec80590cf04e543a60998e1f011205d487450eb891e3a8a874c0dd034207dc028806321363a942478ea30066439e85090e58ef63f3c7e288650ec60464859d0b31fc5438e1ff90d6a13703740d0845d209e1dec7e7909d10ca046484d815ca1c307dc028806310e209bc31187d91fce40047ea9039209e046486fc49f089e3f0284dc597094a426a814c15b205209ca86ec79d00261f1c7488043017e07ec0fb8051056e018c02b8df101b64244017877b0efa3f1480587631f7208ec7f1826f04e617c4380828507264344867c17502a6022443280cd1d4a1294251909b9d561d0c754479d802607ec3ce80569fc3400402a479d836202fc0fb82b71fc21e6c867909b1fa2061c09f82850f3a09bc1e787d92002413c86dc0c919b23c2c7a5845d1e11426e86790db1f6e1e0c84d50dba19e))) (q (q (ReplayFast.packedGroup 6 0x42743df81cb054a389c06e88791eee05742c8833f1da638f60df83cc854b06ec058849f0f260b0c76a805b054a3cd47674df58e721dec8508005000e221239cc391058242748058df5001e09ca151c0bd019605d40bb90231bf23ab40208089050a0a8415190ab05820b0c7658ed5196a1ce439a4cd999b23b2271bc3e5059e032c3cd829f061619e46a4c7510e6933666a480671a863b0472d801319b2061c6fc80db005e38dc3bd90a101823b3c71e88851d963a5e16781b1211538f60fa825b1d5938de72d80db07de3b047e7909d1bea3b2c16781b120f20f326fac3910346056a6a4c1751d9233660098e5b1d82336476583e503620b3c6a190231d5a00c403381371c4e3524060908b1d9d3526871903299b3350c8118ead0062032c16083911fda1f6480090a100b203047678459091e3b3244bc2cf037e4222417c6790e69203e0df82a4847b07d41378feb0431004e11e80131de1200606f812e80b706ec02d47bb857e21c47f182851f6e02243c1802b00b11e3631184468d13072c03987890f75004e11e80131dbd131e8258432895b12f487044098572189c35c868c854f102441742a585ba3d620fdc4bd0a6e112a02bc5f90cd5004e11e8e7903f607dc15c8057051209bc81d878d0172004c0bc807680af08f473c823d1b72004c0fd823d00ae35340cc84ad054e030c15c8e3d03760a9405080cd1e12203c40042a58f8e3adc02080c303ee0ae402884c71e120a94044818b091e1244782803321421dec7e290c71fc50a9666c81f700c60ae40288285054a09bc7ed88711fce40e4344907e898f010406184c7050a02240ba87af100304d478547af88ba173c827900303950a9e15380cd200e3c22153c111095a01040cc80c3054e3c2c4008df5050a02240ba848f0f5e411c78248018222066406180630572014478490df050a02240ba87af112e42848278f0d0066113c782840b0a4e1dfe25e8444854f037425680410332030c1538285011205d43d790a1209e00cc22e87719e0a123c78444ad8efe380a153c1f700c60ae4028826f1fb621c43ec8fe71faa40e408c86890a3e3c3c3a18f0c847b08f41538ec31cde3b5c6d780610ee23a5c0cc80b71a9200b42568dff0266200471b4ef9816e3f3277ac28b21311dc676b8e6f1b5e3524256813d1bfd12b60be80db005a02d40fb8061057e0144850877b0efa3f1480587631f723de47f1826f04e61c042f8828b07264342153c23d00ae07ec15c82a701861dc47338d9303ee0a242564873805a42823b8c8730ee236a4016817901863a9e7e690a08f830c441ca4771857207dc3b8802d0f811dc63bf8d77026605046e182b9018606646c380dd10ea0d041a28771098605ec87e4e4183ee0144850877b1f9e3f144328763216621e2439c8731a8d383680a82090729382e0998d7690e7382c4398d071a4a00d40998d149c1707dc15c805101ba01840618d07051205e487c826e90e707dc15c8d070f83030c0bc828920f50a9e0fd82b9047a0a9c7338d9303ee0a2405c84ad84de40ec3c688731a690a9e0fd823d00ae004c6d482a71d290cc6219867d09310a9e6a380b905720a9c09b8e30854f00b4850877d1f721dec7e7806100a2068406e9033023221941a283410f823ba470581f903e63f1c0be80fb01fa0c8c27b90ca83f7396c0fd8ec0847b015c11e8ec31cde3b5c6a484ad1d2e0a9c1988ef8998b12c4222489186461fcc40d83d4866302f40cc833121421dec3be909d1f72224471b81331bfe036c0bb8f6091230184400c0dd11210cc60198800854f02f40cc8067054e38dc0dd81331bfe00bc05e819900c20afc13890a1079e1dec19880a121d90a9e06e8061112200cc77a82a7057e01447e78fc510ca04647f1849f0a36188c3ce4891857e07dc02890e6895b39bc76b8137027a38dc6ff802f00c2068425680c903620afc033889100b21dec7e290fb1fc5224622c8801891e3bd23e6c0c91ead12b606480671df20cc606082bf00a242843bd8efb10c908f602b84ad1d82399c6a380510572018405f823d1bf604cc71881a101ba04f474a88011dd222447578331008204cc71880bf057201443e6877b0efa1e0c7e78865104e1dcc08c8e0b03e200440038cc5046a123c3058ee708b21082662ccc5050a0a9417586b90e723bba705c51b093e3f1402890930c4611347a383ff1dce00cc3b147cda08e1f32448c05103e6413401888910ef61df43b3849f1f9e3f141ff811921ae424a400c1331c62399c0d080610f822194153c77b08be413a11ece6701b600bc11e8e95033205dc7d7423d854e3ba40668e6701b602fc03082b900a2019c0d883e3026e38c40d090910ef63f3c84e88650232146c4008eef09563bb42ea823d213607ba400c49f215d0a9e05f8e6700c20ae402882a71d2a0664848877b10ca1f0625284a31dde1d0c77642a7817e399c03082b900a2019c06490f7026e38c40d08faa854b0a9c1528734895b382c0668efd00ae0eac86780c3095a34d48698de3008204cc70d819b1bea0a140448175091e3a0401990a10f021efc0a081cb0b963a1a256ce0b019a433c77e80570f8220042564df5818607dc02882b700c609bc43887d91fce188c8008fd520724284827849f000a00cc227848f1c823f0443c4801826601040cc80c3019a4374142808902ea) (ReplayFast.packedGroup 6 0x38da3e4cebd19de38da3b8c0cb00ce06940cc82cf0f623aa425e88728e7306640cb82cf057e41343bd90ed07ca3a6a1dac21b0342065c16782bf07c243b43bd904d2142413c019802d005e1ce47058d868437086c3b883b521de1df43c48db91d3600b46fa477184360ed416782bf07ca06c42cad0ed0ef643ba1dac2cf07c222141da825b03ee0afc6e0826f191a018c02887710ef61e0443290ed0f7e06fc74887c91c42165475f4c8d857e018c018828b1b0e367406e8e408ee34134850802d1b3d0ed644283e1059e0afc0d890ed079a096c3bd833f209a42c4710421b876a0afc02880630ee21dec43281f7201609bc14287810f7e3f147bc833f04363a6c6468f7b1c05323616780670196127c4398041011205d40e483cf06160f340df8751191921ce0dd80b084371dc43bd8fc51ef20cfc15f8fe303ee402c13782850f021efc3be88270f8a3ee4028806310ca42747e780cb00ce0b3c1f0888506160f3412d81bf0ea23234439802f1c1e05d40bb821b1d21383e06d815d1ef6387c8368ea884370a1404480450cf2188406d81f70c4e086c07d82151ef627ac34b8eaa843705dc10d8ea2991b21dc0c581750cf21cd464e8c8d19e616560e580dd0b2921ce70786270d8638423b8d04d2142413c019873908be1dc239cc25b1d76117c2478ebc876b06c41f280cb00ce0b3c39c849f0161054e0af82a30026054c73e8e271d7221cc1da877a90e721cc6c94eb982be054c00982a31c4e364c15f81f71b823a06137828b1ca6096c73c4e279cfa389c0ce8e4d076a1dec82690a11ca600bc81181871bc50ed615f81f71f8a402c7bc83b504e5389e73e8e271c9a39e415f81f71d023ae43bd87811f8a402c3df8f7920b609ca75cd04d04b6394a740c0cb057e07dc0ba90231ca642ac82682850efa02243e28827008201146f18e81043700c43078459043603dc2114e279cf239f415f9069026e386a2edc70f0ea616a43a4415382be0a8c00981530196033c2ed8dbd1d4205e415f8ef51d72096c78045db8bb60afc0fb83911b8209ca6a1c83909a11f266cf81791d211d967138db88727361c7f48dcc82a7057c15182bf03ee004c6a181110f92068c1c98dbd005a42843bd877d20161e24139815300e50e4e0d185db057e07dc03180510eca3f4470280db005e42843bd877d1f8a402c3b18fb91ef23f8c13985f10e020e4c0a980fd09f61b643bb83488f93004c151815f1a860afc0fb87c91b8209cc1c88dbd005a42843be87891d2638140988ea11beb05e40394dc1857e018c02887d91fce400480290392142413c7f1849f006600b422786231e8a37023e4c0130546057c6a18df51e0237d415f87650f923a8408882e11ef63814020808902ea3b047648eac9d9719cc3354ec9857e07dc826877b1f8a402c7bc8fe304e61c041c983491d873e3c1ea4ec180a6096c0188eb88f93019c15f81f700c601440d78fd11c0a036c01790a10ef621943b1849f07fe02c416887c91e3214dc2558f169beb0afc0fb806300a20e446fa827302ea1f647f390232002401481c904d2142413c7f1849f0066113c3118f451d753a4e0be80729c4f3fa47014d43857e07dc6a18e3f072237d413981750fb2400482690a11c4200b47134d43857e350c3e883431e0203747498ead84b63ae2749c2bf03ee018c028803121ca4132713d0231b0d1d96142829f21563ae20afc2a30026057c3b28d349abf12ac2518e8b0d863a123b2c765013e033c0698d3b1ab2357c0cc82cf057e018c0288e27079a0cfc7bb8f6521821e52713c3e11a9937e61f083cc8ecb1d946afcd25110a35323b2cd4d07c2037416782bf03ee018c02886c11a7637e487c826f050a0c2c87983cd037e35743b284ab0946357c3618d589bf31b040bd8d3a9b4717e430c488583760b3c1f08351079921ee33787db8d2e19a23d8c1990342387a39cc2bf03ee018c0288793200a43a2360c1b107ca0b3c1e6833f2161057e15182bf03ee004c0af80cb019e34d46a98d3b1a0e176c1c881790e7240a20afc15f1a691756028887b0f563edc7bc415f854607dc0af85d50d82354c44287398e7200143c380728d8305e469d45d583ee17546a98fe9207e1b022eac06f057e07dc6a987dd072209cc3ec8fd50f4604c46924593a13e3de20afc2a3057e07dc03180510baa368c2ed8d531a760e4481f87b104e634940e587db1fce17047e4903902be15ac2c98f6b1ab9368e2ea82a303ee354c442903f01b61b0669281311a29175615182bf03ee1b042ea82a3057e07dc03180511aa6341c1c881a300ce09cc3ec8fe71faa40e43d1849f212e34926a1c1a3034238fa2eac17505460afc0fb85d50d83354c69d839102ee09cc68a87d91faa1e8c69281331a99176e0d181991d41175600982bf03ee01446a186c100260b4405581ef0bb617543a546c180260b440318d591aa61b046af4d4387de3532360c391034612943b442a39cb6350c1518da30d8202d40168ea699b317a430846c182f205f474990651bf10f9e2ea81ee854b1d543a342a38026032c0338d43009a396c0308ec1196a33647498199017a0a8c6fa8ecb059e0a940188033005e3ab47668df920460a7c249818b0e6a123c1f38ecf0616117c360904f1daa1dec16184a510c90a9605e8199009a018402990a1079e1dec3c090011f9e)) (q (ReplayFast.packedGroup 6 0x12d435945b18b621d9628085788e7306d4073816a8e4f1a0424d416d8aea05b2362c5650bbd1b06076816a8c5b3d4439381ee8be30f440ce805289f70ddc0974341834e0d0c08b40ff8f8e0afc0fb804d00c600bc84880d90ef61df43b18fc520163ee47bc8fe304e61c041a083430be23ff41cb80ff101213ec43445ed817e0afc0fb90a88bab14042cf85788b2704bc294814e830303840d6818102d513fe20585370efd131615f81f720f500e601c807480af19c402b441782d605bc0778578882b1e247f38ed087e30a1c0fa8fda87df021c0c84393806201521b4c6070fc90a8e314862d0ddd0a86167830a83171c443a241578b521772047c417082a1bba045c3a50669010603182c107221da2009c01305460104047808b1a8e02f406080b51d2a3ba46d48e6702ae3abc12d8ede82af019c74b8156830f3ef4849415783e63b940a987d51c61054e1a187a30f5208ea045c041011a023c05982a3002607dc0ab80bd018202d40458c971c9a3a146c981531bc63f440c38491050a0a841f6826f1e961f640d881af027a40142c98e7c82a7019c74b8e7d02a6386c09b8e7882a70d0c06c8f790f52045a045c04102ae02d405e808f0546004c0458d9d02a6062c6de8db902661b046c3418b83ee0e4413987d91faa1e8c0988d8682a735dc0a98dbd03620f94167802f21da1dec02c8db908c2050c6e1415383ee0e4413987d91faa1e8c1c981370ec9022e0208157018202f4045808d011e02cc151801302a60da41f88ea51d36124464e82cf07c204cc12d8e1f1d22037401883ef03161b121f8c2cf07ca06c47e88187027a43b4150829f1d6e1dec09f803121b601621b4c1530082055c05e82a303ee023c1b48ea1072209cc3ec8fd50f46387c0998e9a86d307dc7e8828504de1f648028f79026204f484f8f0082a701040ab82a30026054c06080bd0116023404783691be23a9474d802f01b60b3c1f088851c3e42c419f83cd015a13143bd83f100b113160fb80511f9e3f1486c876287df0b3c1f083f100b20fbc3bd8e1f037643b21f8c45921d50fbe0fb805100b21eec3bd86231f9e1d8c876811907fe02b428d844c86d303041b483ef1e110da61b483ef859e06c4033908a86d304dc3608e4282a701040ab80c1017a0a8c0fb808b011e01440a98ea11be23a941c880db005e13120a9c04102ae0304045808f0546004c1b481531c06036c01784ff1e010fb61f883ed0e69054e09b808f01820da4045815301b600bc27f8e3f1d5a0fbc046808f0baa006c0228f1108b201643bd8fcf1f8a04647f1851b0c4643222eacce3011e02cc24885d50bda0624362c7350d8a021c18545ed811e02cc0448285091e08f43078f108bab338c05782d105de0bd478c80890c4e06247f187cd1f6e113c3c1805889ff07dc0288391098b09cc3ec9001200a1dac02c8fe307fe113c31183b58962111a0a9ce0502a637321b4c1f71e260e4413987d91faa1e8c72181371e11055e69a80410546004c0ab83691a9a04cc692813d1a7603146ac80dd059e0f840fb808d011e43cc1e680ad037e35741da8fd5200a04647f1851b0a3e188c6ad846708950da668a8d4d011a022c1b48d3b018a356406d81f7059e01441f0888504b6349469e85d500760cfc1e680ad037e35741da8fd50ed604641ff851b0a3e356c2338444876b024404780b30fb221b4137828506161ad436190cc86d3353409b86c11a49055e0ab82a30082023c6a681330769055e15181f702ae354c1b48d14876b07dc6a98d2507221e8c10dd01d04e5055e6a681571a2a05dc69d4157826e354c6928153868642c2020c2a30026054c0ab821b00823b7a10bc6a10e8901061f082cf1cce0ed46fd81331c6201046d4802d214240cc19f82171df20f340d88e94842f05e409e8e94808337ec0998e3101ba06841f082cf00c20144065825b00823abc0f98031209a40cc3bd877d0f020cfc1a283411f9e42743b187c50f7e046427f821702ba0f340df81b11dda3a54256c5910395085e0ba8089050a085c10c83250bda432a1dac3e1059e399c1da8da902fa12b21dace6707c20b3c1da84ad895a221471844ad805e42843c087bf0ef6427406d81a12066057419f83cd0362131474a43b58196019c01790a10ef63f3c06d83e1059e05d41da81771c623a540d08119036207bc0a18eeb0a3e3bb4138c5ad0161086e0a98edf02a60a8c0ab80131cce3b9410d8da9005a42843be878903460b148348e311d2609c210dcee50436399a1dac1371d2a05dc138c1331bf5086e0658067058a068c8348e3100c2014412d8eaf03e600c4826877b0efa3f1443287c52126127c31186271dde0b4405881af037a3a5477684a31dd21b0c7a38ee70c1e0864142830b079e014c138817510ee37ea0afc3150669055e6a381538546004c0af815302ae086c6c9802d057e07dc850877b20163a0210dc1571cf2032c16782bf07c2096c729904d04361dec0cb90ec84370b3c15f806300a242ac82682850ef60c2c43290ed1abe06fc7444157843606940cc82bf03ee018c0288739076a1ec46ce8ea9005a42843bd8fc520163f8c139862302ae1d8c1ff84ac8b2b12f422643b58e720ed410d8197059e0afc1f285948e730ed410d81a5032e0b3c15f80670e721dc41f290ed0ef6413c439889708be1f22439cebf19e6) (q (ReplayFast.packedGroup 6 0x3d943c08061017e38dc67f8033005e35fc6ba84a9090a35da67fc0bf21411e8e08c87ab109a1e947dc8d6f1b6634146da802f01fa145c6d68cff01221e8c7a384631e72188c35a869099ff38dc25284a91b6212146d747a1836216a40f7448d82323d943c0848d1a1634240638e40891b1e8c721802f212201546d3845d1b49044e20283e30dda050c37381370a76394c09e804f067e06c467e87430dce1b8418683cd1c420ad416c82cf05aa16cc39d81ef02ea33fc0c48735092612343d080ff1cc6395c6ed8e731cda39bc03181f701b200bc08947a1809e343c69a8d2f1a6e34b469980d900ca07dc01e81138a2e10043d040ff817e013c07f8de11bce37a46ec8de31bae00cc22b840100c607dc02a877b0f92044c3b140ff817e03640178d8321221df47dc80ff1cca03f428b8e6a81ff02fc06c8d8321221dec017804f00c607dc07f82a70ec63a2c2008e829b0700bc72f8e590ca3115c28b8d8300a90a9e031802f01b2013c32886531cb63a1c848834503ee1dec3be87631f7203f428b850f054d33fe6c58d8d1aca33fc6ca8d891c7e03fa67ec0ed0b663e9a3ebc0d901ba3592202c33f03620f8c37681430dce04dc29d84bd027a10143eb8cfd1b0a371616783cc99fb1b9c3768143026e14ec25e83e303621f141678d2119fa03046c08e389b07404407e4d8183620f9c0c486e1216d3476370879b216d33f609b86e70dda050c0d8853b097a1f141678d21005e1d0c71d82d51c5a0b6471182b50f8d1f5e0d88dc91ac60b3c3e24405867e06c41f186ed02861b9c09b853b1ca604f473c82b505b20b542028dc51ac6371c68680bf0fae21ae71081ee8faf1d0c6ea86e103121f1c83380330926372a3e3d0a10ef63f143138fe2880b0cfc09b86ed02861b9c29d8e531cf20b5416c82b503620f8c3a183ab1c4216cc39d81ef080a03b47d3440582ea0c343e381890fae10123e3ccfd1b0603ec6c0440582ea1b8439a84051c6a347c70b802f0f8e036c3be8fb901fa145c2498e2e880b0c34435802f01f6385471580db0f8e10143be47c7805e124473344059f7203f428b84931c4903ee017804d212207dc3bd877d20163f147dc8fe30e020d243fe87770fe6201c20287c704e6405407d80db072d1016031864f0bde3dcc68e86531c3a1b6406d84050ec5347670d8e450db2036c28780fc90d734ac68e81f70922349c35d84a510d6193c3298f731a4921ae37386e10dda1a3c4358fe704de382c1428d1b0406010c195867d04691f5e37080c7017e349c3eb8cfc9cf306c41f183cc9ccf424402a8e2908ba38aa729c3e303620cfc05083cc9c8735b46bf8d651af2018c15b81a101ba39062528e369c7f193c3298f731b2538de0278fd282b703640be81a102b640f408c4e319d1e39ac35d828905d5389e02580289c430f3416e85a91c3f1d4c3a24e118eb23e0a707c2ff073e1a0404082ae9c170adc0fa828704dd381614680751fba0baa701c6bb05d9374e0da80e7025d357625b8d5c9ba337442938dd29bf7066c7eb811c9beb0c541d283369be306dc16a83cc9b9b1fd440e4dc3810e06526e0c3fd1b7b225c2f24db982120cda6d4c2270669367e3ad87349b3b14042bd4d8781c205aa417c6f10eae20ba14dc2d70535357e33787349abb104c2234d598cee1b426a9c7f906453536375861e9a7b0dfc19e4d3b845e0ce2679c75f060a1b22677c0cf0bba06cc7ad4ce38eba1cd264bc75d09d617924b0c39d0e69255618a8338928b11fc2bf493b8bf21992496c1e507ed23fe23f8578910b17f401448738ebe0c141fe486791121c72423c6f301351f662fe85fb00510e661cc8753110a25521ccc88512aa25844a285a310e6219c442895512c225142d18399108e203403080630fb2325c3a54873910a25544b089450b46017443948ab8dca15e2422c5431e551f661cc884510be1f622b8c1d30bc50e6649d888512aa15c41cc86e50e8a1a84351874900ba13942f181b10fcb07a40584399927622144aa857100ba24b467188ab0b0a25142bd839902ca33bc3a543998756338c455893b110a25542b8805d00c2018c2bd816511fe33bc3a286db0fca0e62677c6a30d4202c40e984f10bc5338e2c6892c993b1a8c0584c8da0420f5a0e9c1e303a602c2489c1c30bc51f9649d880b10be1f94403881b07561cfc39a86c907420b841ea8912927722144aa857100ba219c4b0887312890a46172829090e711fc2be8c9d0af115c603080650b1e168c2d48945127613f42b8486790e6219c3728579128a25862c2892c90cf2584030806500c61d243a283ab0d061964433880d191921ce4b088730e921d1425d896585ba1aca439c6f70e1e1c1449d8965125a150c38e8889100e21844394c9d8dca1d240db874505ba1aac05884e7082e078c2f1487380ca018c32d86d710e623fa64bc3ab191b0e6447f495b86220e6a442c589125921de17c83f490e70184031839a8fb3019403186830d2e1f623f2c06500c619dc337895b12c217ac32d47d98cb225823eac4bb0d651f36387874c8f93019425488648f8b019c06480b08f77102c23284448f633fe424143e781a20f9a3d1c0c1016a02fc6d8416d897a06b4298816d0aea078c2df477f8366034484343b785760f441db4771806602fc22c80548ed717fc3324039817200e23b4c2d10d86) (ReplayFast.packedGroup 6 0x20ac2ae8842905721ac4158755014a0074097886b1056340c6838cfd11f1341e2d485e099fb32344828cfd1a0b019c0348e7b1b7605e474e4d0390d620ac0f5884299ff1a5c3664cfd8a9a23ca646c7090ac21d6c391486b871221aa5c9cddf02fe364247bc17702f235ca435c0a5014e0f3400e812f0bb6210e2c588f88e4b1c242b08724905723b446b801d014a04bc05383cd00da01a4421882b0b0314042d98580908705d4052801d025e029c1e6809d0bb607ba415c067105621ac1d6884311ed21ae6db81791d31210e415806d0bb623e40e38e9b0ade14dc74f482b80d2392473b81c7075a1f762ed88f88f933efc08b47c78416083437747ad80c60adc3cb47a181ba38da3cfcd9d09051e4603284a710c91e3616281ab0f251e2e085833c8f0f170c2cd45ed836e05aa2adc0cf0aa706c405844c5819e06cc0584493897e112a14bc2cb052e115e0ff827a880f06c46e24405903620743f9888b1e51044e0898bea868b19143208bb0865718ec31f863717550a9e60d858517cd09be2c28c1e8313161460b415b8b0a2e4a0acc5eb0c21044e2c28c1c81f7323479540138e12004a05dc02d051221fa04ac4bf0e8901e606880c91af101ce32983f080e318bc12940138ab63842008c0371c09002637586e70dda06c419f8143027a04dc29d84bd1ca61d0c67e848d022616cc6998071001234d46878d2f1a7200d416186531cf20b641678d2d1a6207dc05c8289204a01d2004c143027a04dc37686e70a76394c19f81b107c61d0c67e81130b661bac25e848d1a6601c4004830d0a36004c01a80111a29004e0d080dd02321e943c4806f036212f4246833f07c61d0c0398d151a8e1f740ad807904d60f3416c801280e7068406e81190f4a3ee43c4882b067e00440ad817d00e601e41e6809101720b641678d451a820a2c135834508e2101c86840118342037402f8d111a2e0b0c2548e37017237146894009836212f42468d251a5234346958d1f1a3200d406d817d0586194c25480091a4e0044039807901720a2c690825b1a3500463c587870f3e20a407e86930a2e188c7a38d22801312a432982c3017601cc3c3900b104611c4239800900221f240ac827280e31b9c3768143026e0cfc0d883e30a761d0c729813d0226163c01680b500e2025407d90a10f0a20e43be8789016a00b4039817502fa07bc6e88dd50b82117425284ca81ff415c26640fb867e394c0898071012a06c41f186ed02861b9c09b853b19fa16cc1e680b5005a06c41f18743097a123409b813d02860c341d582b505b20b3c07d8e3b1c461f1c71640fb81f603fc1f340fb9b9e38cc714817d01f503fe05a802d02ea3a9a04ac6eb0dce1bb40a1813703620f8c29d8743097a123467e85b31a66386c70e8e170ca60f3416c82cf1c2a17b470c4071822602d401681b10dce1bb40a181370a7612f4729848d067e0f8c67e874304de01c404a84a11cf20ad416790a10efa1e0c3c287890ee620e4039817503de1704265845d1c6239ca04ac26f016a00b437581b107c61d0c25e848d19fa16cc6998e8b1d0e117402a878510720f341678ff51cdd01c619f8143027a1bb437381370a76394c089826f0dd606c41f18743097a123467e85b31a660c3428d8405012a025c3d08175079a0b6416780ff00e2378c7458013054e39ba07fce631bb2395473490910efa1e240c44071816a00b422b80ff1bd239d47308289212240bc03840ff816a00b437586e70dc20c34376833f0ca63bd407f8e571c9e1314101832b050a0c7c00b8633046a3d1c20ac67d0c3103fe05a80ff05123d1c20a8623203d115e7468e5d1ce2194c2f64405816a013402f840503121e2c3c38fd5023203646f48dd91bc60b0c3e444059bca3a147348e8d01b20b0c249426f8a3600b405a80dd0342417c08c4189816a00b41f3817500e5044e0d886e70dda050c09b853b097a394c246833f07c633f43a1813d0dd6146c202811300c2068406e81190f4a3f9c7e1826f0f8a0ad44358d0303121e4422b8553017e38dc254846f1bfa384c7058d1d1bed154e0d884bd0f8a0b3c6c08e0088af06c425e87c5056a1e4416781191eca1e043d688430f563edc3d28fb9005e154c8488d810f1a3bfc22b8ef68f2303042508e368f1b102c0d884bd0f8a0b3c15a848d1b023b6402c8fe3089e1e322a9c02f036212f43e282cf05b20ad408c8fd5009e1d0c2a98ec709521e4c0608d811d89154e08c8f650f0233fa22bc02f0a2e115c07e855302ea17040f74493895238da0c4cd030dd61b9c3768143026e0cfc0d883e30a761d0c25e8e53091a044c20281a101ba146c08c87a51f8621ac2b58d33027a33f413787c5059e3d943c08fb90dc2388439d81ef02ea062439a84931a0a00bc3c84d059bfe1dc47044d03867e06c41f186ed02861b9c09b853b0e8612f4729848d0dd6044c20281a101ba146c08c87a51f8621ac2b58d33027a33f41378fb90ada34546ad81b10dce1b84710873b03de05d40c48735092634046aa486b836205740ba886a9a0300f47f747a38ca61a3a246c06b05aa02c2137c51b01ba068408c87ab109a1e947e18fe71faa018402781b10e861e840ba815d0ad60f3415a82d9059e1e8c2468d051a16340468181f71a66341c32984a904de1a3c17387929a673dcc684c6730ccd341606e81a10232))))) (q (q (q (ReplayFast.packedGroup 6 0xef206ec1a101ba047a4edc41b0ddd24f615f82408d9f0b3414c820504f91b2e365872b0d9d244e0758533025d239e0d3811e8b6311dc2d842e780ca194c0fb8893212621c43e982e7102e1a320c2c1851b0d020637c86fd0ea6239c2ed902d0b520b740408b2b12062abc58786af079602c427385e303a616344d146d38ab23cbc2ee408191ce40b42ed83ab0b521d4c37c86fb0dfa1b5437b86d3127a36740a883971016201c42f881b0102276c48983d693b7239c39285a91b3a40b42ea84bb0bb606dc16e89da927b0b743a9893d0b0a161c566893117ca272c1e586af03a6178c4edc4e7016124f616e875315ba30645e6894907961abc2c680b1140a276a473c7530df21bec37e86f715aa24f460288e717ea168c3a4874507920f2c35780b11786163457b4b7182a211b42be48e78df6239a57bc9d3140b139c2b848e78b0a2f0a040c08115aa2d4c49e8c05071a0f0c2d785ad0e8e1a0c35886a50162301c32b82691c1e288c1358b128103176c81685a905ba02041c683c715de239c35780b10cab07b427385e28103176c81682dd0d062db448a8ab30d5e1a941e580b116e22bdc32a865708da09ac50284e701021a0424c4d258d3a348e38687449a431c5c3774d1fa19211aa68dc12b0e2e23e468d4d1d86e237d21c6c71107860e3268dc5011aba15e268cc1b109190a6e2fc80570536199268bc47f093534562fb86189a271a142f786549a230e9c3408087055d343e213842f005134361c1814a9a171c1c48b48579aa6215a682c2270679061e0c380548e47159c39143318662125a4acc9590b1224d2681c3ab10071c34401493f87561d1a46ac8d501ee22c2492c93f0b12249267ec3890e0a245a646c5890b1a229a48bc75b0e4123860f583fc914b245c47088a50b1a249c2c38725124923ce036806b00ae019c010801511e5229645388a5114523ce33988f2914b161439288a48fb719bc3ed49618cee1cd204dc7550135245e2c588e10b12228a486c3050da1242e32088a891c3019c03488e0921308bc30d48f98abe14ea47bcded1bba05e46b847dd8cf21f72479c49b0932137c21948df90aa1fda46ec06700d2064a09cc3a100ce01a409c48d78eaa1cd245ec4a910571a4442687968ff31fd480a47dd80da019c27284988e4b01b403485a30af91c2603588d70e1205e40be8dea8e13235c033806b1ada05dc6cb413983ca064209ac139071204e405287f9026a007409788b3191a22c42c3894c871b1d543a44139871a04d43fc801d014a04bc05383cd0e1204e41c788b08e131c94458858711662532297c3a30a5d04e609b813302710e363ee80a5003a04bc09a870910561fe42c3838c913b0e7c033806b1179226e33d82ae913309ac1cd86570ac3217c405438d913222c41d68561113a226c1c64709803a0294459812e871b0e34384482b929a237c4158561075a1c241c6890a91af019c03580691b16391c0bf8dd88fb701b403587da917b0be4157452f844e0ac209cc06700d223dc4b041358fba2374297813b027204d43fc890d11ad14be00e80a511ba04bc29781350a5214f445987dd0222237c45e8755062624241d5874891bb029400e812f11661fe43ee811111f223cc46f88a5062622f448b83ab17262374484c6fd12112e4e3aa81eb1a0d245e052801d025e22cc48b8067172623dc0f588dd1c0e05f46df48f791ee37bc0be8d9a9727019c0348e7f1bbe364446e817f03d6392a45ec7dd0ff2229446f86fd0626044405380a500ce0f3448583ad117a0d2447b839712d3201c3fe49619726392a48bc01d014a04bc1d5870f0eaa14dc3a4490d82aa019c0348e491b1e05fc6ee490986921c743bb888e920b1bd44b048f9814a007409788b30ff2029c0998131120a0f343aa8d071212161c47c4909914a23746824905803a029409788b30ff2241445285db0b1624fa482c01d014a04bc3fc85871209241e2798498920b176c47cc583114d23ce3fc858711af1614451482b875a20aa459c06d00d2160244dc7551139210e00a810e90571d5448547f98fba044403380691086226c3fc88d711e622cc396882a91e70294053806700d20f34470c3a103ba064246ec9250a9a24fa459c8b3074207741fb48d780ce01a4399882b90560642459c8b311831bd47ce48b3918222cc1d388db11ae335439a48db80ce01a40ef81909167230446d88b3121215342a7890d11e6241a459c6fd0626019c0358069075a22f476e8db70692070c3fe87ff031a1fcc40e80f307aa0c9414488b291b723742a6854f11c2236c479c1df11d3137c2f248d791ae153448483ad11b9235e48683ad11c1230603580691cf63b8c1c88f02917b1bf4189886b875a3e423fcc01d014a226c42187dd025e029c3fc87330e5a0e9c1d083a5079a21aa44dc06700d204dc099818c90d701b4033801500d61c244748917117a0eb476e8db704d60a2c4b490631d691fe603380690ff220ae09881928ff3019c03481908fbb0074052812f00ce01a4415889b108621ac09981310fba2414384872d03211f76415889b10d604c40338069032220ac44d801d014a21ac08488c111ae0c3c079812f11e6029c1d08325079a1fe44478f2b0a9a1f72435c82b113623cc0338069031a077c2c488f88e131c24391484380ce01a409a8139031920ae00e80a5025e) (ReplayFast.packedGroup 6 0x1c343a34eeb870636e2774c37f1b711c86117861c8a07140c377438f871e1c82217c42f0c393b9e2808ec889bb1a8426e86c69dcb19dc3104edf8712053a76cc2310c413af62a88bd295af16142c48ad69d5b3ab475e4eab88561862710c58316ed3876573854b15852ffe18786fd068d2ef65de8b4494df29bc5358a950a9629e2537ca6f1c3a154452d4a6f94c2153c5374bbd8aa22cc25bacac70a9e2aea5aac5890b0a2d52483c06700da0274054890694db3b64755858314d915165de8e2116ea15125ecc58317992ef65de8edf17fd2ef65de8bd90a922de276fc5430a9e2e1a76ec07f01613b667558a6e97ff2e942a08bfe8a8b2f142a28b829daf12e425d8e869dab17bc342865694cb191c5324a679546191c5334ed394c2191c5494e6d9cda126a768c2310c39072e395874681fb03f47dd81ca9a931bcc33b8d489d9f07841fc4ecd8e2a09342fb86329d9318cc68ac4bf0889278e33e8d149393278c2c4858b1391278e5ea858d13c53a1e3a78e86987730ec3208647175130ee61d864517693b1e172821511213b163f088889d831a0c3644a8185ea09724bfc6e7042d25f64be897f0b0e2a024bec5830b1625f275fc30f1f3d2f1e2fe82210c350ca61948158921b1d7c48649c3958a160c56349c19382160c2c389c293832f1c2c589c087b30b841ec4e619cc22d0a75ecbcf0b062f6275dcbc90b062f4275cc58516b53ade27c84f717ed27562c685850b12275275ac04b08653abe187887d10cd3ab62c4858518213aae2c285891501032606480889d5313dc412498f8b12263a753c30f0e022092752c3070da13a8e2a68a8e9d43162c5ec48858c42186c218888491bf0c141fa432991be0ca274fc58b14dd3a7681b86d09d3716245b24c318b1230c24f3c58913cd3a6610a8e739ce63caa4d4c5891351214638e888910a21fcc0ac851906513a5e2c4897e9d2b1d5c1bc4e938e2e04ac29d4e9189ca178a1ecc1c307b13a3e27285dc9d1b13943634e8b860e420a744c4e10d8d0de638583790e413a1e38287449d0b3a0c510471f8ac61c7a741c2151d030c3c19149db8832276a73fc5430a9a2fe273ec72104b21b2273dc68319e537a61878de89ceb0bf473a441b883618226f9c3ab07a937a6108832282f337a46f981791afd39e625784bb0d9939de17e86d09807309c29f8c029ceb08ac1554e73861e3e62738c6410c8a29a2737c6410c8a26f2736c483095e1272735c6410c862eda734c37306c1399e1d680fa9ccb1d3c7114e63900e256e0a8895a9cc3160c5a24e5f89c602c272ec5030051396e81a871c9cb3073c0584e578836120a72ac7531a45394e3aa87449c031a0c7004e4f8a9a153c5d04e4b8a9a153c5d14d1588563452723c4df0bb92dd62a3855116e9391628286ee9b9b37341ec4e43818e4162720c585181538fe3ae85e29c771b6c39a4801900205326cfc6f11b3d38e64ad8209202938d62f790f49c6710ac30f4e3189c610b424e4d979b2e3caa717c63f184137ee0278dfa9c5b08ac3104e2b937e19044de4e298456186a712c20505a60a0a711c7050e91071e0e38b729c43152c2a6853f171d38762a5854d14d534ae0608d2a8b2706f42c94ddb845a43c23d7c0c10f5d01060d18040816f12ec6ed4035816e00d268dc5011a35380e0638e028f1b01443c6478789461e1a0a9c2c502a5148e37d8522806f00dc7fb476780a21d9a14dc73305352bde0d28af6868b18dc1a2455b859e156a5c9c55d1725341e3a98d06910719e485c4881818a220a061c0c3110121fe016887e9b730e946dc407185b601c21f3c1b307cd38163aa8e04927719c449d4575837215d270dc1091a3934963a88d249c331d3c7c34e1785a63c5270ac0430469384e030806312b5383e26082d70161382625e85270f75381e3908f830c6612f429387bb04ae1872464c5a30bc5231e4648585118d38161e18bf49c030eac5fa42a58e1e0a92267c0c9099d37fe2fc86710c3537f67df8054900320040a74df7850e3fc26fac4bb05ae1984359493d83ee24f26f7c5b31b3937b63a987489bd7011c0874de78c8218ec59245238a8613dc2914de58c8618f43238c389bc3032c14f830a974f18d4321864117650cae5d6832b174d15d607785748f531ea408e4d878372361a6efc40b198937763af86cc9bb719843cf4dd9840a3db20c5c18b0799375e3ab8387870e1c826eac6730c0a11f43324dd183fa094a6e7c045011136d62bd8482806b00d46da4dcb8f96424a6e4c33f1be1371e28d88789b870b941ec4dbf834e36323bccfa70aee1262290c6fb0ef214823b3c06303ee1d9a6dbc6790c3536d60bf868890eb0d0c43a4db184d63c9a6d7c6fb0e3936b605f82b910ca38dc3bd80052141369e3bd90a09b4b07dc4494d9b857e3f8a6cbc8890fe63e2a6cac825110d36462fb861a9b1b0b148344d8b88fe19923d0c1a10f4136261bc8d349b0b19dc30c4d8389ee3e6a48bc70b06ea245a6c0c67f0e69224618788909ab7432c1914d55a0a60baa6a9c7050e9e3e0a6a3c2410f52047a6a2c3a71b8534e610882e104c134de382838f1ea534d63828f52876f06741db4d318572224a697c6e90dda083a696c1f3058e424a695c4cb1a533f8441a4d27897e111a10bc751042d2fd638887468aeb15d47d34af78ade0582502c1ab0592)) (q (ReplayFast.packedGroup 6 0x32440bf8c6a82fb05f40bb8c6c9b1f36640bb8d8e9c9305f4724512b87420642894c7c704f5449e0db8416a24b0f3c0295053a0a60ba2891c4631bbd0e5e1898396a24306e40b54767857e1d9a3d3cd731ac635946b587a71ad9447e6108bdb0a9a30e288ec4b708261132696c6271a5a1f4c42d8648a1db19c48764dcb89561a4a3b3c7671b95446e39986d0a233168c2bd5117825605326aac0bf1aaa015288ac1dd07423c32889c4411fc63e92888c4a10999443e025823486970e0c1a5506da0da0f32886cfed0052040c19b510b845e17dc19a87330c3544061b88711062a0e74880875507860d9409883f6869719dc1178bc71e92186c19c84110092040c0144347868e0d2c0d38118a21319cc6cf51078bfe18ca34cce790d321992804c4e9201144161e083f2a1ff0e7487f510384264052880c36d107543fe1b6815ea1fb012c6d950fb8b661d925aecb5d21f316245a3506b818e41aa830c04d20c143de06382eb099a20e43f750f588263dcc69985ff089943ce03582d3016143c623184fe841b09fc13d820d0cc919460178650a1df068408c43e987d20f7c39a50ed8bf2199a875c6970d9143a686f881aa1cf1a5c33350e5817e0152870c78100a9436e1d690daa1bf201c86d50dd81ee3e2a86dc311072d43661c4814ca1ab17e43388eaa9f6b0c444124e238ea22fd270ec313075a0d1a701c7c70505345e15e8e028e4f021c39349d5874a3872439c39d10e527063b08fb48eb327544e04037817200da391c6731a2d1c2e3a78e22844719fc111437b8e161d641bd8722912b013c44a48bd80ca22f23f6c04f0fd9381e3838e06a06b066c81a50d388a600cc02a50d18f9e1e04850800721251e8603087a09b9b373480d42f185fe0bc405848c98ea62322300c6010889388e382874505ba388a708c7051c2136a61d18da8a19f1c343588746a19b1d4c2f050c98ed21d2a863c6771e133c2440150c18c322f1c68750b987461cd285bc12f06320cda433c6fb10cd42ce2d785e2a163034480750af9bda42ae0d890bc993b1a8464e50a988ee15e284fc2d10989426e1e383c5016142660f683f8921317dc4844ed18256157c0a54e4f863a0c6c2fb84371a1e3b447f14bd59c9e2dfc2a88bd4a123019c036849aa10f01a4036857ea10735741da8494a0ff0d9412b836aa0f73f8c722436782460d9a83cc3ad07a941b617a869f0d95419e33b84311db1419638a824d1d910d861b082550c36417e37586e306c917f62fe8221041f0914107505b874207940ca5059828209925b2c129029908961128b64844717f4111861a8a0706c40c642338e2e140a082c233020940de34d90430d990a3e135828e9f77167c6ce4edb850e0f52759ce171f7528b62c48a2c9d631cb40ca4db380da40da6d5c72d0d9136866d08edb1b660a2c7594da19b420a1c1468daa9b4336841448eb09dcf1b947734fbb9f763bca7e6c1671f9934862808d20a0af3eec222504385960b44333503f859609ea81ec26b072940ee0ff8280a07306dc7d35037881a00a2801d00315fa153c58450038a9a400a81ac0d902312dd616a8282844b2dd42a88224a05f13dc43e4105874a0412814c4bd088d40967d3818ea0431414078501f82ca15ea112cab5157615345614105844a3fb4082501d8e2a3f8c3775011859a18ca082c105066d3a6e74d8b4ea00f102c7f645938b260512801c55115f13fe607586ee9c8b1c5c7224ff78c361bac2fd85fd06763fd608280289fdf28342a68a069fdb0c5c18c80289fc70c6c7f14feb9fd205140948fa69fd304940a24fe3863a00a2173c2c705cd36b60288dac82c7058c08081cf03193f8638b8505063a1bba7d2c7171f493f7604384989fb704ac1b04e1d82120cf25dec6ed06c52d9670e8ace8a972ef459f8b4f0a962d925decbbd0a9e153459b4fd782ca15fa7e9c58516353f4607180e50ddd396618e836283b7076c72c4e298bf219d4714404183ee01027e6c5090af52a5653c858915293d2e7a584989f8f16145cc4fc19f82153c2a18b849f832eec2a48b76890f121c39a4fbb8e2618ca7d9cdd3031d3ebe31b8641153d3eae51b821515413e762ee85e50b5a074a7cdc40b089129ae553864314d53e6631c8c4490e70df44394f918b0a29d27c7c58515113e1e78783349f07159464b4f7b8b5234927b6c55d03be341a7b5c58515153d860a0819482af1d4c0ab4f59947208545534f5789be3d4e2b2846a9e9712e43d84f458e0e3cd63ac85631f053ca62b18d529e4316b43a54f1f83be3c6e26f908c9e3313e427e8bc49e2f139c26b80b09e2b151c5df4329842a0ca2789c5891795243633c84e11219237e3af88de90af215c0ac4f118df61bf45684f0f843e08b40144f0d871221ca785c6790939309e613858917c13c263a8869d1a4a1b2444b86c69d5f16ec3a248518dfa3aba194c8510a2614541944f05860e13bc3654ecf8d460bdc76780b09853342c6144f03981e16145eb4d5b861e356a512ca250b0a2862780c08303293bfe7418a1e9a170e2c6854efd883a184250bc5830b12285a77dc5eb0cad3be660a858517bd38862c48e209de316247784bd98b122f6277bc58914e904ce0998137031d3bd62db84770af93bc62c18bc893b712ec4ed84829cbf135472f4385870a34d2777c08f0899381e2fb8e069ddb) (ReplayFast.packedGroup 6 0xbf444141578bb640b40ab8d0705ba0d1c85845ab83ca17822d3c2b92125155637986f10dea2a6c07b89ee88b7030486942f583d63c320bec5bb042d04ce29e8cef0266155417a845b0b4e05f4274855505ea169c29e817d0b5612c407986db0dbe1e9405581290a7616d432887588f4b1ca439788b1016116ae37986dd0e5e01ac00a802100ce01b4459866b086639b20bec0f30e621ca439786d1060e0c1474985ab00d2019c46e889f03de05f22d5c7290e5e1b1c74e90c28b4f1bcc2a786450aa22f4222dccef0266155429e87290e5e13942ee8e9d0bca116c2d385ab0f8a41f2262c58d1375116e394872f0bba3a742f286d10b4e131217ac5550f4a116c230845518c21ebc46a853d01e60bd234fc6f321290bd6394872f1d2631742588f4701621a7c17a86c88f5f13a463047a58de214545c1465183b602c40dc91348aab155428a84ef8de61bc427745558de614542aa86450c8e2f7a2aac6f30a1f2dec3208b8089df2f845f6864317050f9e37986f102690d1e36d86df036606bc29d413597c22fb431a8be6826733bc21e81350de204cc1a3851517cd0d1e1a385151e090d1e394872f09dd04ce0798cef1da204d437883e70266143c1a38515159d143e394872f09de45a21a3c6f1068e14544e643478de21bd41a3851514f10d1e079853d07a61c0409a8cef1da204cc31a85e90de20c3c328834718a6189c63382dd103a316c3f888250a1e2d3c1d68b10868f03cc29e83d3089e00bc02c87811062155428780f5068d194639486f10e5e0b6c16686c90a2a2fb21e9c1dd1dbd0d1e09a86db0e520d1c1e98caf05b60b643a343d3846e189c13282d119bd0d1e09a80f319de3b4409986350bd214f41e9830f0e02113c09a80f319de3b4409986350bd21cc439486f10e5e209443e87f10ffa19441a387a51eca3ee43c08d0100b231746298463059a0b4c12b8e9d18ae31541558c51050e28e2328c2370c4e0d0c4358137191e067440e8c670f5e02f467b865108c633b2647c81d194121ae647881d85a237a413043d3861e1c04856887d0ffa0d24088814703860c3c38087290de21cbc11b882507a62dcc40cc2f50d461b221e9c7f110323a0469c83d2826703cc29e86f30de21bd45f08a9b15da143c07b830f0e0227bc435838916d62ca41d68133028e070c1eb881b103a21f43ff86251c3904ce1d6830f0e620444099834902a21ff440390da90d71bc43798aed0e021bd454d830f0296053c08881c303ba2dac4358b289da30ddc76843e78c6e18ec1f387290e5e3c14277c4e11d390f9e05080a701e614f474986f30e521cbc2a683e709de3094458c2f5193a1b22277c6f30e520ab44f681df028e14dc2f043e78a7a1bcc37a83e701ee0ab454c413599de10e407986f30e621bd409a843d09de237445886371256232c07b88a8916303cc39888dd0dea24bc45680f7119913be21e853d1d2610e437980b122c613bc782854d22ca309431b88b0a2cb1bcc378863b0c82447a782c6f31e0a18ec3208bda9e0b1bcc752cbdf0c6e2f92749c6db0dbe04a429d81b3028d13be394872f09dd22c621e84390db61ca439786df116214ec09480b10da630ac277c4ef1d4922c621e84390e521cbc29b814703661dfc26280b10da2458c61543e78de61bd42a680f7151904d646a853d19de03cc37987310de21bd409a8be1153603dc4f781db032a051c0948edc826b235429e8cef01e61b6c36f83e7026a10f429d8147036622c246ac0f30e621bc437a88dd11aa24d2458c6f10162076c7829166826b10e421e812b025214dc09a88b101623c148b443e799de459429e86db0e521cbc36f84bf07ce14ec7498129116245a427086d1060e04d405848b18db614f436f853b025203cc39886f122d618d445880b122da034406684ef032a27da8b6d16d11631cc437888dd116145b639486f10e5e02c48b6916f03b6033c36889f6a2df1cc4378819501aa0c1c4fb516d8e521bc439780cb0da201fc4fb516b8db614f436f853b025203cc39886f112ce27cc05881db00fe06521f3c4bf01e61ca4378872f0a6e051c0a581b307121f141f3907d098a076c3689167a2ce45a637886f522d218d45f680f7154d45a637886f517ce03dc550507d8e5e41f28b3c9f30c6a27da8b2c43d19dd0f9e39890b111ba0f9a677c6f119de14545e24cef8a2a1bcc3978bbf1246190431b8bc31e122f02156c7290e5e0ab264bd09f0d8d0ab627582ad19de325a8b1c72922c313b48afc1e90bc9457638a836aa2b70c44135839aa2b319d42ff8666a2af17fc3528666a2ab06fc2df5153862238328a8c5271de5106620c85730905453e126914d8d4a17fc386863290ef1d541cf83c310ed361e2bf8d870af109f63e3827c927f1a0c49f514b8d4a38128a4c22b0cfe186a703c74f1c0e3a1a83dd07b0051427e260909ea28f1c3c2de8748a28b19dc36351338e660642829d0532099392632089e881fb03640cd80fc9b1f44cc7248d8ea287129483540378f961e2401b51418cfa188289fc0e101ca15ea89ec36f02bd44ee2728494a2731a543b5513780d60b5c85851358e62063a899c17f1b1d44c6162823e977b1b945de512f8cc209f205ac0b500a944b635984c10e91366616b8282889712c42254c919e4e0eb47c94c6d8eaa426c3a44c6b8bba03442f0417d82fa))) (q (q (ReplayFast.packedGroup 6 0x12946b78d771afa35fc004911c824f04ac09181270661389e8258e269b7731a482690a11ad200ac0fe80330052412c6ba4da58062368606080549b1f0a1c1754d5b86a635c26a8c12706c934a61a78d70991b018c6d24b759ada37c46b24963814a203a4afc4851ae9255e2bb8f72906f02343138d9b0fa6205c4ab864f0ca635dc41b8f7292b307c40fb8b751ad9255e35c862705721a2a4a9c6b90c4e0ae44a48063001a35b47b7909305aa0a143e9827f102e193c3464949857201444498fad03e207dc1428f5f1ad922de3138187116d20de0cb84ff098624ac03c8d670332067c41b492b896e189c2468d6d1b363f143bd84850c5335d43b88cfa89ff189c04b81971af212dc31489471ae613fc2468d6d1256366a4a3c1ab034620de6be85771ac918a620984b70d72120c32784cd0812213441b44ff896e0b8411b84ff1aca06640d08d670c52358a495c92b0fa518a609b826489ff15dc6be81a9033e358c6b380e70bda028405281da830f000c00681868013188c3178d6b05720294358877f1af233ec22f86291aee13fc004462980ca128483944ff9af233ec22f862f1ad6188c0d98c690e8635cc3148d6309fe0d0c6ba91311f7a1dc2314c43d0c46251c19f91311f8a14c63bd904e801333ec3178d6b057231a477985370a62358c49c82a30fa235cc0048d708ae70234285d04f19f513fe6b1862f1ad6029484f8d6f057212146bc80c70e8635cc0d38d730c5e35ac0d98c6909fe24e467d44ff89fe18a4206806d085a10f44a3901d01d615cc2854947825e244c07482a2927341a46b14931924e35c2497c2571ae124ae41c906a924f249c09b8d66924f06640cf8d651afa249629b8dd290df0b242528445088e146c29b852d0c4635f46bd81ab0d221e1c420886e9247029435b86b91af235bc167908a80fb0e9c03e819492370c1c13348d58cf60bf446a48f79b1e23da29ac5310a6a081a48acdd104cd072605e81c89223315c1e88c5a921714e437748fd8e2e14ea46dc751228d23361c8827281ff03fc02a48cb818234a488848c58b5a085a45dc049021d22de1639072895b06847b28fc90f7e0464256815c8d3f011434f48af881a10ca3d1c2c30f4522b63838695220d177e0eb85de9153075c2f048a79c422de244fcb7d0b0a2e52421c5850e1338845c845d38dfa356a2c0c30504cd05fe0ef8f82814b02940bf85850b06229a198c14f09f6051a0bfc17f014a16144954191849a09920bfc17f117602920bfc0a512b2191c03680670b0a241c33e8e77123105e608488dc81770dc44aa40a5814a227c38440a5814a25640338021017624544a48a970cfa191c736842b123502ee4ac80bb0e6619f4495858d0b1205e446d890b115d05e64548958817701a4036857d0dea02a404e80670932424405d85d308c613ca05dc3a50e4a241c646892a814b256405480a7013a01b4033801d002a01ac00f8069014a02ec087913302fe06448958581074e227c185849921221c94456890709e608d445b84691b4102ee052801d002a043c0bc80a5027a04fc0e180f312b201b4034817503be07744928581115a2314483806700d60cc448888fd1b9a36ec6a880bb1dc505e60bc81df113e24920bcc0a5003a210a052c179014a05fa456c8ad0a86153449c48ad9246151c493433192b21914323895e814b25640368067113e0cc405284992122137c215892b0b1222a64ab864112a5029639988dd0e4a029404e88a503dd0cc6034806d0afa019c01080151e720cc244fc06900da15fc2808067004219e424c84e1198905fe0bf87098fba24920bfc959122a2524323863b1236278c4a3417980ce01a40c688a300ce01a40c6895902f224ac0bf8641115105fe0338069119505e60338069031a05e4457858d126105e654b806700d206344ac80a9014e18ec44f86b3115a258c49788cd0e1205fc32980f702f1227e4ac863b0c8e019c034818d113e16347494e4d84d6378e1728c90921319f4484492b92b224c4320892a9b273cac7c28f268a5f019c035852e9147228c2c6858b114f1f7449348a3914616243ee88a682ff01b40338069204e378c726817f1b25378e036806700d2409c6f1489f913e278c45648a98b1a22a2749c9e31231232e0c6858d115d23164ac88d30c82191c31d88cb118a278c466491592b2252432089429223256448886411229240e33e87b691fb256447e8641120522ee2c28930916f256445d8641116d3a263a886791d1125664ac80a900423a4c00984451e8a11327a0c6811e813a4e3928e9292b334dc4ac512184d6324244dc06700d6226a86dc4fd1d4d241e33e890708564242858c6eb0c3942b633e861aa0fb19f46c84fb9814e029445283cc9e1b35a43078d749dbf1d7c4824ed189c210ca749c94d0b0a24d273bc4df0931221633e88849bd31cb43998e769a7310ac24e86212046220a680cd5d076a1262677c027004a0c7a4cec22713a92666677899d0b122662677c58b0b1a2c22657c0250a0e15fc8908578968b2d142c589a493cf279c4e64ca18b1616244e2499b9336161c2c289989337266c2c68b06991f11dc2d08578952f01ac036805691ab0e8c11382aa916315742f2486b8abe053a412c4790cc920767ae84948f8b1ca439786d08f5f3efc08d47a59f5e2a5c31d8a988ca3030405f8cce868f) (ReplayFast.packedGroup 6 0x2dc1618d6b032e06b40d88cfb1aca35cc03082c520e503060608cfa816f33ec3118197015a06bc05b84471aba102c6bb8d7500ca054a0d7c2c31ad60b1411c8d73084645e205bc623035e35ec4af8003016d06be1618d6b032e11946ba8e03006635fc830806300ca01846b68d771aca44746fa81b711b5054e0199060801f33ec1618d6b001e02f46b381af035a06c46b18d651ae60d0c8b781530f563d940038fb70f0245ec311913092571b0c27944239f7e413a007cf0d084635dc03282c31ad63fc46be800f032e24ac6bf8f67208e41348508d751ad2001c7a38623112634c415f8d6f052e35b27b3c065058635ac0288197015a027c3bd878120023f3c84e87910f7e1e3415f82b91ae635bc0d881bb036e45e43618d671ac6359427987d70ade17040b08c910399257e1618d6b1fe235f4230895e9e1b108c6bb8065058635ac7f88d7d001e113c2338d7b12bf413c3bd90011f9e1e346b981bb036e358c6b2851f0fae43ba211c2c31ad6003c0cb895f089e118c6ba904f00661df43c188271096380c6bf80b7057e0ae46b68d6f0cc2108c3b440b7858635ac02881971f9601846b281b5036e02da701c2c7116d108e21e862308c635d42338d7b089e137c4f18e0303fe3c343258e7f0845380e055828292bf104c1618d6b015a02ac6348d5d1de63d9c31184851aea00cc22c80550ef63f146cd8d6d102a3dcc2808e02902b17fc3308632801f02447f88d7d094e35dc007845912bd003e40a8d7f01223fc46be800f0ef6129c6bb80550066257a7f8c2c31ad6065c0de81bf1ac623366c68d72902b024404c82c31ad6065c2558d7d037a06fc05bc9391ae5003e7e28fcf01320b0c6b580b70c46366c849823f1ada07c400788151ac60d0c6b981b1037e359c6be8879094e146c28f8d771de6119c6bd4815815606f46be84a71aee198414140b79f9e402c04882c31ad6065c40a8d73016e35f40de8d8d1ac520560d881bb036e06fc6b38d630fae35f443c84a70a3644746bb40b7812202641618d6b032e02b42c784a71aee104c88e8939036a35943cf80b70c9e35b40fb88cc8b2f117c8b942c39b4e0b0c1d8c0bf19f50b0e8bf8197015635c412b8cfb1ad201348be91510f0635f43b985971ae60aec3c88d770586358c0d78d6707a237dc7f890771ada0a146bf8205225d0b0e6b885971ae60aec67d917d0f061dcc8a88d7d2002013481982571ad245fc84e8fcf058620546bf8d67076245c41744597a2fe3f3c8198197037606dc6b187d7058604646bf916900e10ec60cb81af035a06c48b78d631aca1f5c6b983b1075a046403081610b2e1e4a8bfc77b22fa33ea83bc2bd20ed45f66d39033015a02ac05f8771209e41346ba84611ad235ec6e8862f0f7635fc29682c31ac540ce4979032a2f7428402c80c108b235e48bacf471ae940ce6b490331b4d45be0d781ad22dd40ce67d8031067e02fc850877b1f9e45e46b883531ac640cc8ba5179837606dc8b7d16f1ac545de6948d72a2e7128c8305151837a06fc0d991731ac5412625584a5095235f46bc8d7708ce4542161d04903620b0c6b35049a09201848bacd65035a45ce40a8d66a09333ec6b982c9102a359c0d681b31aca35f42559173006235a412a9049017e35ba8b9c1b31afa12ac164804f032e3f2c05f8da7a26a35ba161c1bf1afa12ac0db8d65032e02b467d80bd0586369a40ad135102945be7bb8d64902b45bc6bf8cfb1ae6065c6b782bb20a60cfc40a505399f635cc1e882bb017a24bc6b4905322e30a1c7998d6ca2df33ec05e8d73226a35bc35c80c30fd624bc800916da09a35a289ac2591ae1205605e83d1102a0eea83bc6b905d9412603081971a3344d482442c3815a027c16182c9057a35b46b98d6f1a3206ec12c81449b4f01843d090490a36147c0198d7b0f7635d2495c04d058e189c41bc89310ca001c6d34409814a02c424682b505b20b3c6b68d6b1ade018c0fb9077212602fc69887d3106e205c22f84091af2194c4958d76a2d70b1c24f8690a2d318bc28d802722cf12fc2265165837604ba89ac0311f0544ce15d82c91ade35fc06984b520e1425e0679096a20f0b6c25f86b29a5b35a47868d2ca18b113c22c8447081635d283bc0a50c4e43146bf482b85a635b403182cd1ade0b6c6bf804f056a031c25286bb105541ae40b8690a0d30e440b0486f9afe1aec25280c70c460ad4057851b087a21bc6b1804f034e412c6b582d31ada1eb44268690a097069c02783431a8e1e4c7ff9005001e09026a3c00b001a351a437c44110dd390e35d8e42a05335fc25584a91afa35dc81485ff1a1140a62d98f7285cf12a417350278336067480ecd6306b635ca777c51b1ddd3e1663484a1094635dc6be853522393d3628d8d670abe35ec0a385cf0a6e35f4251819f0b35175e15b82870bae414a298c461017e14c26fdc5371af9198e2518f4c8aeb113c059850a86bb15d40df82d518d2389470b8675050a0d747b483cc86bb06fc25e848d016631a419f835706ba0d6c04786ef1ac6198c315865f1aee40a47778d7f00ca12a4227851b057a33ec8278dfb0f06359c3b980790d760baa7c1cd7104ae35a27b7c64f05053d1600790929d2705d40b541279d26049c771c1371ae13a4e09d8d709cef0ae415f8d6f20ee35b2198c091012e01e406784a10946)) (q (ReplayFast.packedGroup 6 0x2c40d2862f1afe129403c85751ace11146e38cfa834b094c226833f0a360372075c7b3200a07dc073c3430475010617f80d7004a31a407380e901d635940308041034a09cc6bf82d105ba0b5c16d8d6f1ae635b46b583b1072201441da8dfd1afa0eec6bb8af7094e1db21dac2731afe03ac0748c69054509ce02083b51ade0b2c1668d6d1ad609cc3e584730c46366a239c041076a35bc07382cf01d21a0c0578025089a3dd43e6427381ce359402083b51ade0b3c6b982cb1ada0e441668d6b03ee069405782ff01ae00947f38fc304e6058432786530ad6120c6bb43b5876a35ac02080af004a092c092844c876b0ec41da8d7d095633ec0d2805101ce359403082ff0f26400402080af08e512b62308d7a88e70094092904f089e11121dac3b105fe009400b8023076a12946988d790c4614dc66290f1089e35d467d86b90ee234b43c1877310960bac32482850c1635c41c18234876b0ec467d81a501ce359403082ff008202bc0128537089a1114311844f20e5069602080af0142039c6b2801d012e06940d18d7d1ae6203c6bf82ed99f6003c204404181ce3594012801d001e1e7c6b583b5016202cc1768d7f08e635dc2568d6701a2425c6b78041034a35f429b8445089e13fa020c01d001e0ed405884ad1ace01e41768d7f212e35bc35d84a5016601046b9879f1ad6039c6b280610ada2522256c2ed1afe1ea40738d65033215b41768d7f003a003c1da80b101661e7c6b5805100c20bfc01184ac8adb0bb46bf879f0c4e35aa256c797191a21346b68f6f0d2511ce1768d7f0952003c1da80411ae61e7c6b580eb01d20bfc0128c6908e61134311870d0dde17fc491869110da40144ac909288e70bb46bf84a9003a003c1da80b101661e7c6b5805101ce359403080e905fe146c7ba8d7d034a15bc256879485db007400783b5016202cc0208d730f3e35ac02880e71aca018407580e905fe00940118c690e7e1d0c3778d7d034a11cc6bb84a70f2215bc3ca87970fce21047db859d0a3615b41418d6d191a3de4311833f0d660f3435a83cf05ee0bb46b7456d8bfe459a239c65d1b690ed63cf8d6b0ada11cc6b6849f00a2039c6b2806105fe12f425b84bf1afa35dc6bf81a50ade194c3cc882d076915b6060859488e701046b984731ae20d444934473896e039c6b2879f1ad6008c1418d77093e018417f80510f3220b432783b50ade12f46be43b5893e11ca020c3b5097e0ed407580e918d20a8c6ad8fc9076a257c0738d6503461e7c6b580eb01d2035c0128023121639dc0208d771c8a0a0c7ae8d6d0ad641a2020c025076a39dc4af80e71aca068c3cf8d6b01d203ac4858d5b1f92035c0118041050635b41c8856d02c101060288c690c9e1cf4377865f008139de1da895f01ce35943cf8d6b004a03a4075890b1ab63f2406b802318d235f473b8d7715ee0e446b682830cbe1bbc29c91669cef35946da8e4580a2193c3308041808235b2485cc691bfa35f42538d770777459c1dd890a9bfb14dc8b34d5b804a03a407583b50f02039c6b281a300c20bfc3cf8d6b00a2257c3ca801d001e127c6ad80b09b971cf43774d5b98d20a8c2ba8d2692bf007400780b3018202c425a8d78876b007400783b5122702cc06080b10b2b12c46bc43b59afe039c6b281a30f3e35ac028806105fe257c69887951082165428d80e71aca068c012801d001e14dc2968d7d1af61e1c6bc8e5f076916560738d6500c20bfc0d1879f1ad601446988797109a16546be862705fe372c32789128b2b00942ca4d3181d2039c25584a91afa35dc7ba911c92bf1c344af491381ce35940d1879f1ad60bfc011891292bf188c6bf80e71aca068c3cf8d6b01d603a417f802318d21bbc2ff8913850635b464687a981d2039c012801d001e12ac2528d7d1af2397c7ba8cc48f3f356c07580e9004631a412986318c5618c437742ff856a1e7c3d48d7f00460bfc48986a504a5244e17f91351ade0aec8bb4893804a008c038862f0cba0c7444947a98f520bfa449ce4522cd1e7e17f879f1afe1ea615e8da68f3f12fc17f82b5003a008c00780b1050635b415b8d6f0c5e198e18386b285ff35ac15c8d6f001e007415a8663058a35cc05882bf1ada0b1c6bf8025004631a41418f5f0cbe0bfc1e6831d1c8a1a948b346639ad60b1c6bf82bf1ada0ad401186ab0505180e1638d7f001e12d473b44ad908216721ddc4bb0cba1e7a164c1ab124e0d446b942c3833e198a123c627058e424c3e9881722d507c63018683004e008c0078c6903e2358c097891308861c4c21e820720ad07c631181f1048e35aa0f8c2c3018207c416382c900c635b40ff8d6919f6424c7e2877b20990b2616384a5018207c444942c3803e06a40cd81a71afa359c6b984bd0ab508e625284a91af235dc036908a835f359c0cd833f016602746b7800f01aa35c41a78d7322660f441dd88112002095c8b640538336035c00287d71d26014a0d6c4a505921e4a0cbc2d1201d054e3a18d72816f0d0c3d49130801f33ec05b800f08be35e205bc00f1af2030405b84a31afa3fc467d40b799f6003c6bc80c1058635ac05b80610006002c6b281b5036e358c6b98dfd068102de0a98d67001e35e406080b7058635ac0cb8ff120e635f41628d73037606dc6b18d650fae413c3c0817b0959054e0078d790182) (q (ReplayFast.packedGroup 6 0x3c6b880d71bf235ba06bc0411ac633ec00480eb0c460bfc06b80250762047c25f90d11eca046428d8445089e061c839411f876200240208d6301ba0d0c6b989531afd046e16782d51ade35b41d88c8c801333ec0048091012e127c07586230082358c17f80d7004a413c22784450a3604647b290d11ad618bc6bf90490959002624f80dd0082358c0048d79094212942518d771afe35f41518d6b0686054a004c025093e035c04b80411ac61dec7e781190a36111406e84671af6147c6be811b1ade0024198814680131e0c3b9877b1f8a024424f80eb01ba007400780b1023e35ac31782d921e635fc6b98d6d20ee0eb4004411f81d6188c06e80411ac6003c1a18d9b1ae612346b6411b8082358c00e800f048103ae0208d6301ae0094075844d088e146c08f8d7919f6046c04b809102323efc173411b804a03ac223811f1af233ec2318d7500660104227844d0a36358c06b811b1afa06a408c8f650f02016208dc11f1af203ac06e80411ac60074007811b1ade090644b80d31ae641c41a18d6a823703ac08f8cfb0082358c00e800f0762046c0cd81a71ace35cc03c821b901e0e4a08fc02501d6111c22680411ac6007408f8d7d0a4e086c04b819b034e359c6b9855b048235ba139c0c10999090667d8d7b0182113c82786bd0f0a20e42e484d084370094075844d008233ec0608447089e146c6b180d70846046208fc0c10082358c0d484a319f6046e01280eb088e113c226851b0082358c17f80d7023238dc7b2800321c103ae0208d6305fe035c24f84bd096e12c46be8d771af206a403280c11c6e12c46bc80c10082358c027849f097a35f40d482ff096e35dc03288650ef6009428d851f089235ec2328d7521a633ea06ec0411ac6013c17f80d7004a037424f84bd096e12c425f8d7d1aee35e46bf81a900ca03043cc8fff1072146c0758449089e1adc88840eb81ba12f46be80411ac6127c0d484b11af2030417f84b71aee01940278797109a12fc6bf86230d6e1a4206eccfb01d635bc01280dd088a141428d84470082358c06b811b0a4e35f40d4811f1eca0ec431180411ac60bfc63490d11ad618c431780ed1afe359425587a0823703ac6b783b1004a03742228d7b02363d943c0903081d703ac6bc802501ba111c222801d001e086c069819720ea40a2075c02501ba111c311844505fe03041398d7d0a4e35ec67d83b5023611746b787ab1eca03ac7db87811ad601540038240876b009406e844504e635f42938d7b02363d9422e8781068109ce060802501ba111c31184450a0a146c0208d6305fe035c63481a909463ffc0308d471aca35ac076863081bb113c06e8f650f0233ec1398d6b01d635bc1a0c3b1209d0b9e23190471ae90a8e020802318d212942518d7f1afa01c4449831d12ae106407840eb803a003c634821b059a41c4845823901d635e2139ccfb01ba3d943c087ab1f6e113c17f82a304e635bc048821a84e7113c17f827300a90a8e8728273800e08ea06ec0411ac600940078c6904e635cc1738097033606846b38d6501da03bc67d80dd1ad6046c2268341054601e41c9c4091afd046e0208d6301ae146c08d4341843635bc17f802518d2113431182a3047e35fc3e986bb20d5037604682d901b90b9e0208d6301ae045a139c0411ac6035c0d38116843701046b180d704360b4416682cf059635fc6b58d731ada189c49e8fb70f560d0210dc0411ac60bfc06b801d001e02c484580b3019e35e467d8d670336045c3f68f6500061e0422f805481bb007400780b10082358c06b802518d206a40cd81a11afa359c6b2816d01da33ec318844d088e146c22787af209d00260048d6f01ba058689a8d6a81d712846bf8d770c5e224c33140dd8082358c0d38063009e0bfc1a180eb093e12f425f87951afa35fc4098a04801301046b181a7009e0bfc06b8025001235ac1a180dd093e12f425f87ad1afa086c6bf40098012359407780ed0082358c0d3804f004631a43188161015e127c25e84bf04a61eb46be8d7f067e086e1fd8a0482c331a40048d6501da03bc31881611aee018c0128023089a0e4c28d84a9043635fc19f807082c300246b280ef01da018c012802318d212dc0b08d6b0c6211341c9851b04360cfc0388d711afe095c2558d691afa1ae44ab864f07e1086e0208d63034e0bfc06b904111cd058625b80eb8082358c0d382ff01ae00941a180dd81ba20441de40dd9faa401408f90d7127900260208d63034e0eac13480d702a203ac0b0856b076a09cc0048d771ee6193c3d3400981ae01046b181a701d6058417f80630ad60ed41398d6b068622546be81f7004a0024226851b1ffe0374237821a8013188c173893d1afe1f3c0048813076e359a1dac4bd096e35f42b78d7684e7018c17f80411ac6069c027826902a209cc3ca8f650f5a21340128023076a35fc1c986230c5634cc6bb86b90ca61a321c9c0411ac6069c02782ff0f2640040128447089e35c412b8cfb072635a21dac2db0c5e0692139c041004a008c24f827300e218bc18e9021089909ce24f8d7f095612a46be8d7721ea34cc3758f7481d701046b181a704d2018c02782ff0f663f248008fd50f2a03ac6b5827305b635fc2528d79076a3d1c31443b585b6127c0129029088a33ec227904e84e7127c0208d6301ae009400e8023001e) (ReplayFast.packedGroup 6 0x118445b40eb89620bb402dc05900e635ac15c8cfb0762003c24f805b016e35cc2468d6d01d635e409381ad1afe3d1c6ba803321421dec7e286271b3503ae0758d7d00b201cc6b582b9076233ec02d80b71ae612942508d7f1aee01b440741ad801e049c6bf84a91aee127c02c80731ad60ae41d88cfb00b602dc6b9848d1ada188c8148d9b1de63f143bd82e6824f03ac6be805900e635ac15c83b119f6016c05b89631ae503ae02c80731ad60ae41d88cfb00b602dc6b9800f094612ac2538d791afe35dc16e8fd880b7025c67d8059076200240078127025e14b429b8d7b1afa128c2558d791afe0294230805b023e35cc3de80eb1ae10666093812e81df069c6b1833f126101ce0cc807305b635fc02c81ad1af20b646b982d31ada0ad41d88cfb08be07c41258d691aba03ba0ccc07305b635fc02c81ad1af21aec25282d31ada018c16c8d73056a029c1d88cfb0012003c22781f11ad207f40cc8d7d0236188c21e8251025e358c0d3882a833333ec02680090356165c432802b106606620f8c063009a00c414381f500aa1dec3c1900b0ee6382c13681af05d20ebc3438864835b01cc1698d6d05b635fc02c83b119f61ae44978d6907e206bc32987eb1aee400424287711ae903be0fe805919f601cc05780a7001235dc07787711aea012c0cbc40b005101ce0398d79001e12c405280b082c306b46b8407380b20b8400780a5016201cc67d80590012003c31784bd096e110c6bf8d7d1aee09340978161032d06be15b8d8e835b0b240b0c1a91ac5016602c8d6e81ff1ed427940c188a6232c2008da10d0a1dec411847080b3058402c80a5001e189c0d68d7e80b306bc6bf80a519f6003c0608d6b03f241d40588d6d00b20b3c0318d9b1ae640147e2877b209e33ec22c84611aea35ec70490490f1a35f2060c241035e35fc052800f20e2127c16680a50012003c845843f1af203040158f63049e07c2060ccfb059a0294007908b1af2117c35b80c101fd09060b081af1afe029400781f920ea02c46b680591b363f143bd8cfb218a142a0fcc0a5001e02bc8458d790d6e091c0fb8d6d052e07cc6b441af814a003c0d6c2d1218506966fd8d62833300a420584131aea35dc228911080e735bc35e83b1097e12dc6bf8d77033207f41028d6900e635b20ccc4b71aee12f46be84bf1afe094c0cc8cfb032f117c0cb4199835206ac80e4197809a019415e849f1c85046e89a81991af6117425e804d001e31a46b78197089a14dc29a8d6306821dec8008fcf035a06946b28069023602c20d6c0c105b20b4c16d8d731ada35fc0d380630359065e2058d750066104c6bb81991af611740cb41999c12117c2938d75223a00cc6bb91351ade065e35e88ca80a7409c0e1833f1ade0ec4004800f1a5235cc1e881971ae20d4c1aa834d1ac636ec02987c8832f35cc6b680691aca0e44476837707e5046e0cb8d6f1ae2095c6b487830ee606646b981af1ac60d4c09b811b033a359a0d7c77b033235cc12b8d690f061dcc7e780a318d2069c08d833f06aa0d34777811c823702cc050811b04a63c947c28d6d00f237dc6b341998142095c6b480b3001e0d3c79285d71ad9065e7c180310166015208fc3b1208902de6b181a7127102362fc861e80b333ec05e8d671dc6358c1d88d6f059a35ac1678d7306860b446bf8627059635b46cd8fc50ef61f3c7b280c11af2023405b81170a36001402c844f08b2377c6ba411b809a3c946e88d6d1ad2018c16080311f9503be00790f31ada1dec41480a5016241c416d8d6f1afe1ae425487a281af02942318d7519f6003c6b5860301ae35dc0778d7f009e35bc13287710ef63f1408d8d73023e359c89b8d6d1ef20d0c09b8d62823f0ec40268009001e067408c89391afa14dc27d411b801e029416e8e5e8233067c3c840ef81ae35dc6b5860319f6118c6ba80a5089e12c4261800f095203bc058908b016601e41328e031ace06740cf819b033235cc6be8d631aca0d4449240ef9ad6189c2548cfb0066003c05084091ae604646b682cb1ade09941d887711c061dec0d38fc51ac608fc19f892681af35ac3018cfb08c635d4019844f08da035c6bf862701ba03bc6b782cb1ada04666cd8fc50ef60162077cd6b0c4e33ec17083b10ee21ae4130877b0f0608447e288290ee6366c84982eb03f20a4c3ef885d0cb61a2a06bc413014a003c72f8cfb08c635d400780a5009e35bc3b8877b1f8a40041d882dd05ae35cc6b680631b363de431183431ac637f46be878d012333ec04884631aea00cc22780550f021efc04b8099014a119c6bd800f095635fc0278d6f01ae24bc6b5826501ba0b746b9893901d704dc6b385c507a2073206ec00f014a397a06bc04f04c20b6c72f404f81a6065a020cd8d1ad50076052800f003a0b44844401d9ace33ec6b7801d093e003c05880411ad61d0c0d79052808321d40a9401d85b60b746b588751ae500260208d63009e0bfc63480eb0c46002406b8d6b0c5e35fc06e8d6500c2068400e8797109a44d46b786b90d21007607580d71ad6092c00e800f1225037607680ef0c61035e67d80eb0c46037419f80411ac600941a180d71ae635c404681a9033606846be8d671aca12f41f18df11ada366c7e2877b209e113c22285270959035e0208d6301ba0d0c6b982ff01d6188c004811b067e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5b4318400380b2002c02d8d630342359400680071ad6000c0158d6f0166028467d8009001e01046b685d71f0501062f681e11be1002e00680071ad6000c02c80b31a3233ea001c05b1ac6016405980a119f600240078c6900c601840498003001635b46b290a1040a17b43bd8f5f1c4a3f3c33a811700fa0fa48714007801a016c6b18059016633ec02083cf000e1e0403487bf1ace066c0e4858b0399001e02c80b319f642840398003000d01a61f18d70808301046b7800d00d2001c03987851072016402d8d630336359c03c80710d7a09ca038c05900b6358c0cd8d6700f206a46be8cfb08a601c2039c05900b6358c0cd8d6700f206a46be80b319f6434c82780719aea11747048d7a800f01046b7805b1ac6016405980a319f6013443287931f9636b43bd9005000e146c8279093089e4172034c05b1ac601640598cfb00c601840498d6d1aca37243e84041801a016c6b18059016633ec0678d6703361f446b8833f07c200ac031806116e900ae02d8d6300b2033c6b3819b01a635e405980a319f601344328fcb0ef6001401980711c6e35d46bd851b0f75003602d8d6300b202cc67d8d73034e01046d38059016633ec02d8d631ae6069c020805b1ac635cc0d38cfb009a0164059800d10ca1dec0328d7500d200ac0188d6903fa016404e8009032d01a602d8d631ae6069c67d804d00b202cc0068fca80cb33ec0198068801b35cc02d8d63000600340328d6900d21dec7e280e7125e35aa034c0590166428467d406585c2084413080591ae601940348d6700f233ec0318d6d000602cc79286230d7a117c02a877b105218bc3488d7e80d333ec0308d65000600240078e930be1019602d8d631ae6069c02c80b319f6002419f80691ad601cc0318065001635b46bb8205018235d487e8d6901bb045c7df904c818301cc0058003067e016c6b181a700b202cc67d80c11ade034c6bc84530f920152060c07300c23594005833f00b6358c02c8cfb0012003c06080791ace0f44749902a818301640598cfb08a603043c28839211d030622d8cfa80e70cfc02d8d63034e01640598cfb009a21943c9877b0f723f54060807308b635d2060c05b1ac6069c02c8cfb0012003c6bc807901a6359c6b78f7707a2359474981c880e7016c6b181a719f60164059809d001231a46b8834d06aa01cc6b4803108be4182039c1fd1c4d01a602d8d631ae6069c02c80b31b1a33ea02dc0731092016403480cf1ace034c6bc805b0a3614b429b8d7b1afa067c3c340738ef6016403480d31af2016c0598cfb00e214b46bd407188ba413a034c05b19f635bc2968d7b0a62016c2968d7b19f6118402d85371afa14b46bd8cfb1ade0164059811f106a01a46bc84a30b86132a034c84900b614dc6be852d1af635bc0348d6b057233ec28d80590166028402680d11ace067c2e281191aee166c2cc84ab01ba15ac6bf8d5d0d4a3dca034cd6f00b601640508cfb18d204ac29685330a7214dc6bd82071afa094c03886231afe12ac15e85310d7220a4348405b8012003c0cc405981de016425e81611af9016667d80ef00b2358c0d38d7300b6003c0344059824e03ac6bc805b00b201cc6b582b919f60024007812f067e04dc3bd8fc51ef208ec11f8d6d000e188c035911d0f3a02c46bb8d7505ae03046bf4137824e03ac6bc8cfb00b20ec422d904f1aea113c8284127824e35cc077805b19f6003c09b8d6300d306840d48d651afa01a410d413781d635e402d8059076233ec29685371af635f422e85c3023e20d4265412781de069c0d581a481df03ac6bc805b00b201cc6b582b919f60ec4007819d1ada03bc6ba803308a6116c83081870ef6019400686231f8a21246bb8d5d223a08ec25b848d1ae60d0c6b88d63026e3d32077c19d1ada01ac0758d7900b601640398d6b057233ec1d8804d001e102c077879300ca35dc25b848d016235cc16b8d7f024e188c4378187089e3bca093c0731ad6189c1cc40ef833a35b403580eb1af2016400780ef024e111c24680b1088a35cc16b886e824f03bc25b8d7700ca07c42248623024d07c628d805900e635ac15c83b119f6013402d84b71aee01943cc8817109e03ac6bc84bf1afe1aec7d68285097a35f4057819d1ada31a43c3868f1af6193c292852b04f906760758d7900b601640398d6b057233ec1d8804d00c632343d687930c462134800845b1aea102c0778d5d1a4e35dc6bf86530d761a3a077ccfb00b2113c08f40eb80b601640398d6b057233ec1d8804d001e12c407580a501620b5c6b6806301de1e4c64690010c461dc48ba40ef81d612c400780a501620b746b982d71ada01cc6b5819d01de113c7bc8fbd0ae506b60cd8d66824f016c02c80731ad60ae467d83b1009a20da075c12701d635dc6bf84b100b601640398d6b057233ec1d8804d001e1ae43138409117a06766b981a7035606746b18d7d1ace07ec4018f38824f35fc02d805900e635ac15c8cfb089e047c43686b90c4e1a42075cd7f00b601640398d6b057233ec1d880eb1ae6049c88e8d5d089e02dc45b8537035635f2093c073001e3f6402c82e11afe03ac16f8d7300b635ac15c8cfb076200243118127089e10f405b812f1c061c544a388151ee5049e03980591afe03ac6b9805b1ad60ae467d83b11de6146c8258d630a5a14dc6bd8d7d0356) (ReplayFast.packedGroup 6 0x129e22f8da487d31b741f4432b81a60caa251c7610b550ec634083b0812f170404b41538ea2054a24fc62f220d001e0698006891b0e0c4ce44738cf244ea238c37310ed0f9e78283e6816b00b405a446f8aca458a22ec66f21cd086e3a9821a88a719c46d1417d8e1e05f20dac66f227105ce0da8172889b1d7c76740b9874a3fda008c0b9002111262838ee6888719bc81b442f8ea21372211c67f1ce910663b0865480f701ec71844139de6377c24c4409922a09921fdc0471f290fc66d783111b290fa637186eb03410f8e33e84df07c310ac24a43d18eba3a3a1decd2503ea200a1ddc37303f71d540fd43b78de6258210bc5b7042d0ed63ce846a80e701cc77b8a90869b1d841d08dc100f101ce1a6875300e50ec62158e2c875f093473443938aca391a1b6c5671c210d560ef85e282ef1bcc6c0407380e605dc2b38aa482ef01cc1aa856514cd03ee1d6839702ee03ea039c35506da17742f08c6b119e0dc40398e87154901ce4678c6b0bc217741b88d2306aa01ca1b8c4b500190db673281cd00e62a921aac355069a233c1aec35109ca19e43ae81d703d232743a290a50d9a1c446e2435586aa0d340f2835086af38744388f2686ab26142c68a7486a31d74748434d8b463e44543434581963d2a1a0c5a31d0d0cc6219804509310cae25a892a864f105c2be4325864a02c42dc8c6c864b16dc3558e5285ff16d480f42ed81d20c7a154cd9905510ba62158d8485cf1d8448242df992e1b42164c04908650b1e1888326858b0b6412941f783ee1d9a06bc3c301ad07ee0fd87488583162c4b642b7821221aa15ac1e7049d0236338808c85470c4c43e42938b66346a13ec05b0dd22512139cefb0ff2218a00ec01d0c6509b62a38dae84a30bdc3af800a849f0c0c1fe424796221624591424197da08fe2c48c32847717a437f86d88473426c46d8c9c84371c342d682078d5e1d12102c42b228107ee3aa83f707ea427c3a3417182d605c40dc857883f3023c22241f585b238f20f8c023004e221421941e3808a131a0e6c70d0e91072685e874881cb039472e41ad83ce05320d5c37704920efc7ed41a98cae15841ca41a58c32368c2fd8e6c8343023c224419d8e1e1d443a34005800a37940c386450c7e30da0c3cde5030e30fa0ccc5a5203d065e3398d8a830f182c6f28f9882db009c13d828105ae37520b0c47f10f5057e33c8ce282a71a5c3a341378ea22062093d0c1178e1f646878ed8823f0e8c7f6833a823b42c47d4411b873a34f208bc5f7085d03be18a837102160ce204bc6fb012e40b40778a7b0dfa2b4470d89cf0b1a2eea077c097205a1bec37e8ad10dee1d4c3a386f917e63b345f887450b5e24dc2d683c9016207a41bb80ef01e6053c2b28645170903be37e86fb012e40b456883770dee1d4c3a383c316a21be45f9824d07561b5419287f3103640341ea40eb8c361ccc0af40e785fa19ec83740698d0201a206ec3a3044e44f206bc39d062a43fc1b6901907e903561e185da816f16344d340998bb60f2c2d487530da5025e37d86f90dfa029405b80970d3a1a8c3a886a115b630345f985a90bb62f2c1e580b109e2026205bc6fb0df21bf432380b701aa2e4421e8bee81ab1bdc32386fd01aa16bc6f683cb01ad035635786b10c8e190405286fb0dee037406a85a90e862fc45c28e4f049a420206ec6fd01af3c4421e8ab881ab02c427387530ae203545f889e3170903563a986d3019f2ddc060c58d136902de0528adb181a2fcc5ca85a90ea6176c16e83cb0da502662c685e303c6276204bc081181d024e395873307e9024626f849c80fb0e840ca40798ec20e844964073953a18ec551407189920c8a034c6f5217101967d9814480b711fc765405993ce163475040538e56010624a849b019a0222015c6811fb9007637586e306c5003e33f822b1b21003616e855280170e841fc4009836e140a003c2d10d860c2a002c32b068a2e9c5dc4003800635ac89a8004800735c400182c51ae60b1c6bf86031af233ec0038d67013200246b4803108be1d0c6be85c71a55002600182b904b635ba003c059019e00166b78003057635cc15b8d6d057a35fc15c8d6b1a523cca001c05b00b202cc67d8003000a01e425184a5001235f46bf8d6b016e054a002c003001a016406a80071aee359c02d8d6319f6002c6b580050ef63f3c7e280d71de6357428d86231e8a21e2003c05b1ac612a42538006800b359c0058d6b00b6358c67d800d00b2035405990a100ca0b9c0028d751e8e377c311851b21a23d9443c400b9f0633ec0068d6f0016016405980a1001e41343c18773003a35b46fb85d71ae500763c187730ef620a40068d6f001601640598f251e66188c6bf86b905d60a146ec864f0d150036001809700b6358c02c80b3014233ec00780d3047235e46bf84a3001235f46b587431199002e001833f001635ac04b805b1ac6016405987d119f5002e19f809700b6358c02c80b319f624bc6b480091af201e40698d67209a03747ef80530ef61f5c3b98fcf023a146c0058d7f0c5e007424980911af9002e02c80091af2034c6b780791ace1ae425580c31afa0d746b9400999f6128c2528d7d1afe18bc08d40079afe00746be400380b6358c00581ad001600340038d6b00060d5c02c807900b6358c0d48d7d0342359467d8c690236)) (q (ReplayFast.packedGroup 6 0x1f443d68bb1098617a426b8c6d213603fc372874b1426446447f868302a222645da42a38fd62e0404b82a3101f168c3f642a386821fac5c0809709220a8c3f6c589174513d61ea826905c23442151c2a30a7a150c3d0870f17190a8e3a98b3d123e0a8c56087110f3237b416e83cb1e2e001410d85710f710a8e0408f2b1112201c1cb8f2702a209a488c827d09ea2ed42f582a28fd7190424843bb8e220eea3f3c58b13611ef61d68f2707aa09a417082e51a222832261c1eb1191124604b8b7b098616545bd891d0b461f442c689b9074207944e087bd09461edc2488f608f5b1c3410d8c6c89872dec2ca83410986298c04b8b7b123a168c3a9858d13721eb43ebc7111bda0f241e58f1706a91eb63a985a306222eb448e8abd0dfa0014386821b1caa07343d081c90d6214f40db85711f3e15f407984890011130e5bd84c30b2b16245ce44c38dea2ce45d58b7b06821d4c0348a0f05ca16344dc83a521762ea41358c911c362af21a0c3410fae025c57c87ad0e0a085c3a788ef0b46139438585710f990d063eb8af911de025c1a087ad0e0a168c3858e6508320f1c6368f171dae16544e0841686832bfc58187d715f2025c3d68af50de21d3c38288ef0b460d043858e650d060eac2c689971e82280417284c307963c5c2b8821b0c6a2c02261caf511de072405683d50ae2130c40f47d795f2025c34887d70f5a1f7e2d181eb06a11f5e57c87ad11de168c1ae47d38dea0c540fc46918d222c123e8c6db0dbe168c64787cf8832426c6f647cd8b1a265a3dec419138201e426b909a8f5b162457e4407874220ba04bcd370f5a025c20387bd16ee2be45bd8b83140e229c33c875104a224144d88a5b02aa085431b8ffd1a062df23e5d00316091f2637386eb062e1efe0a98f5f08b91ef606087ad012e210c128c7dd0ea219e41d087350db6139446281e5138216bc17b82510e863772203c7ad02b6101c25440978f5a19e404b8b7b17061ec648c86371e122df2254c9b10b0e2dda04bc0971085101e3d680c102b71d447a086db05fa1a6468881ff02b60ca61418d9905aa1d1a0adc3a70ea23d0417e889b1a221b7436d86790d2e054c25482750d9a40243a240978f5a1ec420387bd02b616145cd8a5f1416025c1948b968f7b19e43a888c10181101e3ee84e50cf21d4434b86cd080e16bc2d68e8a880f1a5c3a885e3214e1d1438884068f631eb406084e50cf21d44043802b05fa39e467f87b08f770e8488447b98b1a26f23d6cd370f591ed61d688908f6719cc29b40c18b0a03021ddc3c307751a4657f86411605133e1898395035220243418869205a1a42022c045099d035e38880d68f5b1eb45c08b7b0c822e0a3d7c681010e0ac23d6c15b0b0a2e643208b9a8f5715cc3d386c68f530c4c37e88688f4f1c445fa88970e891e8e23f91270af919762d186e90dc615e432e87988f43168c39285c50f311e7e0f488c88f33168c70f45738cde15ca3cbc6a51a451e561c483f282d711fc33988ff0afa3cfc284816a8f27168c8664791a03e072236bc70d039a1d141d58683072a1b5c32b478d8bfe1a94333872b1a451e1e0868ff48eeb1d747c4476d81a641c23b3c37f073a1d840f583f685cf19cc173473f8ebe356239cc67312091b663b083a11fc91b5633c8ede8da719f41f046c1842237fa35fc5a303911aee1d68edb1e4d1ad618788568d5f0b8434cc3a7010e1a0415944c38eea130c35f46938ea63bb2348c703171d1a3e84d81fa856b0e2415a468d8cca19ac16b91288d171ffc70e4687885610520cec6a30339198e1e588da847308e484d819c8cbf0c443f9901510fa08442f38db68cb70654399849c8cab308c1358b1c8c6330ec61e8e6b188d18ae39485dc8c53394c1e64627981a16145e9459196b22d8c2c88b528c0f08cc83d45d78bae16fa301c753219d17c637785078a12141c01445ed95e62dcc1d68b2e81231a0404845d78ea61d1a2e4c37f07e5134625286bb09a1171e2f281b30bb917163a98ded0bc203442ee45c39bd622ec30f453f9e5a30cc604853f17d916d62c68bec8b5719d430382770ccd16761d18d048b371424078406b80d6383a29dc5010a7516662528e428b2f28dc51c8635146516562d0857c8aeb1d1c84f8748817b00bc05e90a081971d7427286d10932032c29c45738ea243aa2b7c6e70dd618ca29cc4991b9e12521c9c3a7072601642728de907270e9c4fb8393137e14e42b6c64313dd14e61d38393137e27dc31e853887270e9c4e680590b0a277439685a3072515ae10890148aa71c442d18dec8a73003c4f9453582a214d2154c72d0e660bf41158dff0d921cb4399822b1c5a356411182a884133e2c1048396888f1c3c2058095088d14de352876a8a6b43a41eb453184560bf477286c9044637fc6ac82a9891e0aa2296c70f0b521d248558d068a571cb488d45258b0a277205bc585016d147e2c38b428a1716a485f4503843a08a401444ff8362451a27dc587179d0e5e1d6839689cf39c453544dd8b1a3a5a266ce9f12f5131e28084c689972a3c2c5898289932d142c689a8898f131c2bc41c79866071c4fb44c78a02367439c888c896f06dc36043719cde27b204ac5bb012903a6074916481a303441b8411d845e04720d6c389035912b623d8cae895702fc82744a98cde1a62224c6e90891) (ReplayFast.packedGroup 6 0x151c38a824d06ee0d9c052843704c6140c4bb89e503220074170914f00f627d481d89a3135e0c2c1358e5b01a617347704111877604ac38a824d06ee0d9c052843704c6140c0c8801d05c237847a7914f0c8204440c6cb4d0b122d8a088c7190c8214fc0888daf178616245fe411186ee0d9c05282630a063c3c1088889111e1fcc410818d061a3f8c088832314ed06366f990808223221c7c08889100e041c0a2818d022205442918a2314fe301c8ad8b128133176c1e48098801b07a4006412b889209b438c812b000a13b62ac8717014a15ba095c4ed11521124136837703be04aa2b7c5a90b8913b6276856e8893229c22488a993da16345ef48a78c7613b422488a713d10efe1df82f30f29229e31d858d17b513b613680a50436180c27683c3071a16bc05881ed11370dcc18183f289db191c04b826d0c061d4c27648238aca1d4c41a8f2f104513b62b28715014a093421b837706ce0644131850306163d3c27685e48b4b17942f085a51e5d225e2c6858513ad007638a801c912b16344c04893886e093438a80a506ee15940c8826306ce3c3c2818deb029e3d3c00ec2cf05a200721b3c31d06cd112613687190892001444a88931df117163a985c4912b11242b7c63b04da1c640028893182618ec2b748938e2215943d0456f8b0a2f6a224c0a504da180c10d81d3112630041268e1b15323be413686030e2a02942d187a10ade37b429e844907562c9c6d791191112054486f48938c8e09b4052860301fe025a32dc5851505166e2c28b168adf168c4648ded07963cba07fc7530aca03fc41a8f2e8ad70e840f283730ec20fdc1e083bf07fa0c0c2adc43b016110162248c8e84db09b4612888d0c76308421e826d17a209b443d8c250c76308470d8a8d17f239fc6d788890fe609341bb82630ad62c721fdc1670b3509b6136858917bd09b643d826d074a18ec32380a51a3a44f46ed83af086e025a136c26d10f60eee1d080a5077504ae12680a50256444c083814484db09b431d83af8b122f6a136c26d10f50c6e2c48a7084db191c04b843b049a02941bb819121f209b429e854d0a8e0c6c2ad9117177d0c6e7ed8bbe84db0ddc1268647012e098c108819105c210ec8a780a506360eac1e583c901620bec21e83af149601cc53e89fb04da3b1414743af880a0f5218dc377049a191c04b8263032210dc21d8715014a39648408bbd0a061b8418d856f07f6385488780070d62076c32d407b886e093438a80a50eaa0f0c1c68e050776433c1d7836309821ccc0de8fe300f602c2077c22d01dd22365ce8647184921d643a8bda90f7328443cc9df0b1a2f4243bcca10b1a277a43ac58d13d121c65d1886f8b122e02436ca5b0b0a297a127c1ed049d1f9e3e887e690d30e241a648658712128a431c58d1701217634a8cf2909f0c14426c67920dd1e560f587948a77167c29d48499312163455a4843956a162455d48418cf22302254c76103ca002a251c76111c10d360f28139069a128a060c0c1095120de55a858515711aa62c68b8286830d044d846a78d4e1aa405847c78f8e0a02151c3ad054520d62d788a8906719e4784482d8d2e1b1a415c26b1df520a689687469047457c05845c58b8a1d1240fc2ef05f602c20c5c74b0362062a40cc5bb016115d63aa83e50ae9205e1e18fb9213520562d786b30e95204e81c8fa70b5e37b2103c70f0b76081a3efc3a107751ef67d3912a8f631ec45d146af9ce61bf410886af1cb51ece10880f31042073a301c3c90c051ec62c18b988f5f11fc3d943d9911e2084444880715fa2e8c59b87bd1575073e6a283d90d3104be0a7814b039e04ba3c8c3a70f5d002675881c900121d222caccef03f10c2637681f885ef1d542d782f72132327217bc3090eaa0bdc64e8f2087a30c0c8424341937e150c4d942df8cf213941e882df0bc908e62d188fe81ff1d4c7ce40979a6e025c5bd80ff170619e43d84097812e03fc11c87910fbe1f4211cc79101fe19e404b875107423cfc39a90870db6085c1a090fb047211ec27481e100fe3e8c16481948683025c07f87510f2219e41d087351022056c76f87df068215142b485950b122e845068a6104d60854664903b19551e4604b80ff0f220d743e84791812e0d0407f87510cf2056c460835d02c2165440a88130f2120562d990fb1a4a3572409c5450b122e1c5d08a61102613dc37d8f30902736bc5c341618cf21a5c23f8161032e083437182d502a50d762d1872506b920461d087510d2e19bc3ed8d5f0db61b7410b81531ca6199484d8577061207847f9912a901f22ac3cc47eb870234d23f3c7e716f1124638284908faf05446f747d18b1a16244db40ff9a6e03fa267c47f0af912462b387a0854709ac0d440ff8682025c24882a31706133c07f85a30f2103fe5c180ff0f21130e3408f6881ff0e3456183130eaa248420c87d10f5a2ecc26185e909ae426c63680ff0e961b9450a8683223223fc0a88899176d133e5c184cf0f2316245d244cf9706133c2c689be899f1d4c2d18b8312421f5c59f8ac306260eb43c88a150fd62edc2f5826b099e06a427b8683205a2e3a3f5c5a308fe197447f857d00b61b946f88dec899f17ac13584ce8f231d4c2d18f411e861b6c3c842a3812e1fac5c0880f05461fac5c084910682025c3f6838d15820c4c3aa891f0832))) (q (q (ReplayFast.packedGroup 6 0x9241e18f17075212541aa810107f63d720f7c9490161052600e84dd01a21d4c3d5837706d61c4405290ad0dd21bac0a4824910520f0c1ad84470c2607bc14980b10b5a1d1425a84bb0ea60d5405284ed0b8a178c20b813f01e107be3a987ab0de602943db8f1709da0ea40ef85e302020fec2d68edd1e95034600e80d1085607bc18e871106ee048c1b283cb06ce092400e836b01a20fa404c84150c2a029449b41ef803a0fa411880a503dd0fa644f80d187d203420f7c7d903dd0fa61b5809907d2007438c80990ad20ddc38886f3014a242c0f7c925030b10a420a414986ee098a068c01d06d61c6404c856901a242b437583770e221bcc33e84ed02460d9c82f824907860f2c3d8892d02921cd439d913f0295052605283a9052602c40f78ef5030a0522149c2fb04cd03461bb8711014a19dc3a8829309ba08c42b587d902460d9c82f82551ab203440a6456b89ba08c433b8bc706ee1c44379890b0e7d137633b82930d42248c1bb8711014a36dc48d86eb016213361e58d5086d70074388824d013213344f1836a899b00742fb84148883076c0ca4439904616b42e2436b8bee102c76442938ea2029436387a70d9104b62748d58813310e400e86f3014a11042b58293045e088449e80990c2e3f846874099814a15ac220801d0e2e10e4149822f127a0264110823106d60f241e5812d0cfa105472f81270dd217ec24a862111fa149c119c4dd099904b6379812d06b200a43ec823285270074102829288730a4c00e80a5013210ac00e8293088215ac8a0821106d60f2c1e483ab0e2e029433e84151cbe1ba42fd8621087202c41f08fa31b6a05447fe89988c4316cc40e461d84ce0d3c130436b814a0dac096893886d71c5c388836b20fe1bac20a436b8c3a1884375872b0e220dac1248828888f450400e42938882251c1498753088d252674584f11ab10a4e2b5844105261ec2276c67d09d9251e4a3867d0039251e00e8619088217ec841492387921a8c7114441803a1bcc2fb8fe1088219f4491493d927a18ec532493d94d218fc54f40eb82a2456a05dc0ef06ee029411780bb01d6040c3ec49398cfa049a32cc26b22b62dc432c49379cbe249a498c42b1ead24be091892d82020fea495c7611e79249e88e8494922708bc89e489f840a007238bc7170de602942fc86711bfe114c4899149178e103e49290fd081e1a323d8c7b10c76191c44f47b18f6218fc1864925846208840144923814a36445e382310051248609f85dc8bc30fdc6de85e0923b135c2f143ed87da178a48cc37704cd244e37985f91fc1242e0918fd10295149e7b985271f9924162a78ebc8e7f029401487d908523612276c0a50c4210a444244e989d213640584371860a1cfa00ec0a5003a0dc43ae8711118a1eac27648ef977e16145f84895912a29c243ccbc10b0a2fca3d5c711079616bc3a440e78eba039a3cec58516ad1b66275875d0aca11ac7c6879c87e314f416f43af96ce18fc59c43718db20ebc43c801d0f560dc46108c2317a21be42f788ef17f2386c73f84f7163a0fc454643718db20ebc43c863717a623bc5fd8e1b0df62c7c1b88a8e91df15ac00e48ed8c8a38ba1d7c3af003a029447687110ea23bc410b88831d160f2c2dc874891db007436c83af0c6e1c443a880a51d12220c3508e8b07961d242dc88e78b063c4a1d7c6d9012e191431f83ae91971a0c71147ab8ea2029433787aa90f3232c43c88cb19411eae34b87aa8ad719e409b8751014a198c0be8e8b0ad602c246dcf7f1fc1233e46788da91c3162c4e348db97f6150c5e948cf8a8e15345e048cd951e162453948cb8c6e1b6446589e10b1a2f4a465c6370db2162c2c489c6917b2d7c2c48b48868b1d741a248b79792161c4e248ab875e308217fc50105fd229e3af80930d910836106866883db029405881ed1c7d224e78a8bd090fb0f24058486f8e6636aa300c633097a18020f1c49503c61262431cb890a862dea419c5850b122c521a2c679068a213216fc0a50eba0b7a36cc01d0da3029441946918eba19e4746460d8eba21322b5c4e90da113b6745884c863712c40fc412b86362a3200ec719003a15ac00284ed025615ac224c6370c8211222e6c589185515ae00e812b0c8a10f404b44e78c82139c291cbd70b16272a287c58d130d139e32084058b1216344f243c193e201e62c68be4803b04ac32080790c6e2f9403c812b0c8218dc595812b0c6e190403c8c05003a02041b88faf1c3616344f8437189ee150c6d784e7111101e603c801d025619141e0809680f304ac3208645003a01e40ba889310c501e61b8801d0256191438c83c100f238aa1e0c3bf014a086c4114079803a0efc1b9824d0256190432280a50ad601e436c83c10606143c05884051f8d0dc600e812b0c8219141b889d30a462e32273c7f306224054306887c86e3007409586450e320dc4291850f1c36150c2e684e686e30074095864111260dc22e6c01d0a4636bc44487f3110e04ac32287190df6143c27b8691202a18347da4523814a180c07f430d861a30aa00ec12b0c6e190400e8449889230aa281c38d09823812224c6410c6e0c362c48be484db160c60c401d82561904322801d17461904322886e8223163453b401d803a04ac320858b0b1a2f5a03dca770b122a4a00ec12b0c8204444f289d30df6) (ReplayFast.packedGroup 6 0xa4e5d78a1101fa2cea101c9bb0c7626f2075c1ef003a089406080eb00e624f44fc8a3b148a13743ae884f14a103ae0f7822501820a4c1e0861501820b8c37e80bb01d6080c75f85110c7621442f78bb481d7030417186fd03ca0e8420b863b06ce03ac5da4417975e03ac50843c1844a0a4c0f780970cee04dc1e0429383de0304149861501820fa6262863b0f7102ee05d863b16010b8e00e8abf0c762b02149c1ef044a1d742658293140e2be45bf84dd109e2cc2149c1ef09961bf404b87cd1d7e1c7444485110cbd080e5d78a111602137459d41ef844a0304323863f03de14f42a782df17c907be0f7863f044a030400e8073127a27f45268a410eba13744278a5683df18fc323822501820a4c17186fd03de02ec51a8c4109ba2db40f283a101d507be171820303de0eba1e0c75d014a1a44272884d0d4215c42d78e8a83df19dc09b875d003a02946cb8e7301e608447728db70dc623140e981ef0b5e178c2478008875f18fc32280c1145e30d459284dd075d0b8e31f86470c8a030400e80a515962ba457786770eba04dc2c28adb0d2213942d186a10ae10a4e31f864701820f0406082e30c7e191400e83e917b612dc14943e99b2e131c07b84b713d10b8e31f801d082d0896060801d0e320fa429d871b1fde29bc11287cb17aa1f9c0ba80fd0a96445430a8e4b0a9a18ec5cf40fd84d60c3c79383ad1922202440382e30fea1ffc40d901b22060d241eb85150b9603f229dc3e90a76296c2c48a608a770fa429d8613012e03046cb8e730422175433e861b0bce2144288861596fa18ec5c045d59ce6084404b8db70ea2179c42885d50c2a281c57c8b7f09ba2cc230ac5111b2d184e00e88428a770fa43f344cb803a21221f4c0c10c7e241431f80c1099614ec466863f0c8e0304186801d01821d4431f859f1b2e39cc1088db70bce17541f482928bab36dc33b8f7c8b3f2b2c2c48ae28a7718fc3228bdb0a1f162447644cb8c7e030426580c107f618fc323801d082e0c3425b8293098f1bf46cb8e730e3a03dc444888f12ea26844d6880710421aea149c0c117c62d2414984dd161912de33b8bc7060a39cc108838904be04dc1294417959616344c943fb8c7e191443a43418b460d021ecc07313fe296426e8a4e81d73e8438e80f31112063c40380ea868312dc6f641ef8eba02940f742038ebe213a060c3fb001e0fec484841701820d045c08a0716fe007455a8a5b0c2a084474087f70772080c59882e5051e2be2101c3410182296c00e8ab50c2a084474087f11ff639cc1fd80a504061cec503871916f2151438b87d71c41080e4d887e70b0e080a1a0c3fb1212030420b8647003a2b341fd80a514ee0d0430a82111ce614f42a48bc30e2615ba1a0cbd70aa2184a0c2c6f31205048e40981650d7d030606083fb045e1852060c0c107f6105c30b850f003a02942c28123030a080e29e870d0ade1e847e041858e3208945ea854b1fde0b9489087ca824716142a1853d0bee1bcc7258b8d17321c4c33e8415086214ec28085d51b2204941018db281830fec20b850f018217dc05281230b1221b43d38ed282470fec20b86170a1e030400e85890246184c2fb801d014a1e9c41b412395760f6479540c18e320074091853d0bee1f442c680c1068206142cf84c68247048c2c686131311143e30b841707f60074323850f0c4200741fd84170c8e143c2fb80a50b12161454987a7151118862a78647082e0fec00e85890b0a188430985f7014a2b743d3c67d030a168c6c88fcd124918866178b6315ca28ac26e8b208c271e9c739450f8a1e153c309461787f61d5430b86210742211a310c54f1039185e411841707f61bcc3d886170c411ec641187b107f61bcc00e861720fa0844739884290471ec440ec0a50fa203042d184190f591ec63d883a10eaa211c1fd47b18c8e105c1fd801d0f611ece2ed85a90832426a3d8c50f0c27184c3d3c21120f91cee37986168e2f1c645ea915b0f9518862c48ed28c2f19f44954615a0fa0fea309ce730b1a26522e2cac70b16262a223c2e10d0621ba20bc3fb014a431a207c58d131d032e33b84290906032a1fdc01d0e32103c04b86450c8e1714368863117be2bac1fd8b690c26105c3408a990dea0e8c3db84468c2728c426e8b2687f7025c32386450da22f7c2078c010e3218c42e287550712184c1cf82f907fa07ac0ee83fa8c27191c3228b2714621d543238645003a2bac381826b0b12309438e88890b0a201c4308c150b461b5a2e2c6450ad715242a78bbe89bb09ac6c944478b12223220bc30f0dfa3cac2c68e731f3e223c3d989ec881f025c32386450e2602943688bdf0b1230942ae856e87f7328444643e98a2221421b5cbdf0b1230921b2c645012d048e2c6897881a3161456c40bb965618fc58140998bf6061200ec099003a1c6405280bb0bf219c46ff845322922f1c2fc86f30e22034418e8fd106ee048c1b28f5f0296051487686ab001a10ac2b440d18ce217e4379840e8177007405d80d086cf18fc31d8a1286b70e9c0bb4355874e1eda096c0a51d1604b2149ca070c7e28720a4ca171449034600e80d1029208c411583770e221bcc052867d0f6e0a4c30b84291fc624940918fd106ca05141e181df07510a4e379867d0f6e1d4c3d583770e22029430c86eb0bf61f64091836706ca)) (q (ReplayFast.packedGroup 6 0x3c40c181a487b30674201842700f208141d882111ce60f62213c079084e13762628366899744340118f86898b13142658f6d0171132e26280790996077c08644cb833a020420183e10b1a3a92262c4c5099302e40ef8079098f1d4c78d44c580f2159400e84c50212077c1d2818f1ba63432262c4c500f215940ce801d014a0e0c04084df08d60ed42169007015e028c6d4830b0811131603c8565003a06ea25bc5a304361d4c72a86b10ae1109e3aa90b4884715642b7440380f208bc10243f196d218dc5b64117980218dc6024081817201e408b8080829b053406f91648103007405c836700f215940ce8383087a06ec05280810c82137c235842d200e36a41f8820317ba2d1c50d8e4d16150fc62c6899113d625cc4e889ab133e150c26e4081833a0d9c03c8565003a020405c8383014a06ec26f846b085a401c6d483f11012222c3ff840304062f7c5f48bc3169a2c3c2f58f2b06261ea41d6851d0691100e2c68995108a274a1f8c19d003a0fc42c6820317d22d3450f8db1161d0fc64ca89f512ee26bc6d889a283770e0c0f58767100206ec86c41178bee02941c181170e42442c2138fec823708b4085811a817302e420183f10c76260c2c68a72880701e44f180b907e2190444a43f181720674088c111130d0f86201863b1c9102e61b383f100f200741f084b70c7619042118bdb159610ac1028211017239ca211c58d084627a225bc36707e2067403c84b717ca18dc21188a8896f06741b383f100f21634201842388563d4a1f0c3e10463278c03c41178462045a1f0c3e10c820d9c1f880790aca10f426284b70845131632084c5138a274427b85210b1e1d4c2ee44c58c8212de2c68587081e2f22211c9c50a8627421f0c367033a01e400e8565087a12dc21183e0896f020438e88890846272c4ca89f513da274c18785eb205d108e2c68587081e2f3220bc76103d63c6a207c70d0f41101661286371855100e4f8863713d90fc603c84df06cf067403c83f106aa278c1b343fb803a2bac31b8aee87e30d541f4c63b01d703ac2c4858d13c10f864e5854313a50f0686483f8873f0e7c17c8864875f12cc25a862886cf190443d4355880a148a1a3c5db12ca40b217fcbdf0a863002171ca930a9a29da16cc6fb0dfa2b5206fc14f01be0532112c30f155d080e00e8acd0c822b220f6cf2d0c820c320ecc5bd0805067607280790ea20d1a0bfc5ef11310396072867702fe01e405281270da219dc270842b07c211ac293911c82ff039403c87510cee138469c40e580f207640bf80e481a3034456440e58da206740728354833b0394101801d0da208940ec875100f2029433c8e89110610bc460868305c23a2c38e8889111e201c41081ed16ba0f540ce858905ed07b600e82250e3a223c410888910c2201c31b88bd07aa06742c488e714e62c345f18a1d0b7219620cec2d9075a07b2072c6d103b201e400e820301ca067216fc2ff0b660722072c55f02fa1c3c3a880a50cf213847448883026e11ac79d8e8b04b609640ed842d0b7a04a40a388f91a5e03920ecc07905be0764368801d05c50bde17b8b0a85c713ac3a885650db21c3c2d485df0391076627580a5060a1b2c29586a30d42076216fc6d100f2007410182df05c60e0c0ce8355861a18dc467419d8ea20294387817d06aa3a2c0e4826503ea067448a43558abe13fc5b242df8da201e4171853d05bd0c3673f889285bf1d44052867909c2220c21783b505be3a2a171c2030ea201e400e80cb11063cac17082e285ef2b245ee8a1b1b622d1a171c88f1042032c264907913310b7e387855f09fe16f4094846b11f2051c28288ba83db2c7431b8b1e83b30b7c0f681d91c7d0b7e3a182f6844b1be411242d9803a2b8c31b8ae0856f3a8c539425f860a099c1328dd105b60b6445340fd811608b410f80fc8407243403c410d87060ada045c3a501160cf40868fec81fb0e943c38fed066d032e20785c4818310ec2df40bb900634940df84eb20d902e629e846a80f3030406580bb0e32001411780b9019601e406080fc825b1ba46c340798182032c05d8719000a08bc03c80b9814a19f48a08431017101e632380cb0c7e03044f886470c7e01e2065c0bb0406032c1d2830c81970b7c33b80c10176097c171875d0d221a8c350822f1e9204b46db84ed019605a4374911885c7080c3f342df812e080e05d80c104be080c1d2863f0c8a007433c8d4915d23b7c1d7853d0aa20b7c476425f803a235411382fd1e4a0e0c12f42258df61bf456942038c7e191405d80c1014a19e40f7820320ce2f1c39f83190695080e43b8bda83df02943ae8691109a1a8474585af03ae0d4205dc0c1017607bc11280970c2a1bcc33f858d04060e9c171863b0f6e1fb2171c0c1012e19fc2c68203074e1bcc3db82e2844b07bc05d8225074e0c366a4809685c716245cf42258176039c11242938cf614c2112c7e703df02ec06086450c8e18fc0f78c3717ca1bcc33f830d0b1a0d544f841ef8176039c05d80c103de089431f864505262f6a154c22b0d31089611282938de61d447a042258182143a0f7c0bb018200741fd82a905fa08ac2118f2504c103f61f4861481d723845e940bb818208940f780eb0a7a02ec16f893c81771c6c29e80c107e20b8c05d86150b1a080c43482930c760d9c5da80fd1679) (q (ReplayFast.packedGroup 6 0xdf43b080490aba1782047c76703d9022e5198643147101263f58049011e15a43b080e880930e0436a808f023a0df41a680490852241c0454049873a04741be80492129047608e81bb0ec215140a5808f03761d8436a872b1de612c424d807f09e50b9e08483d2849f2b3c2c48ae6837703a4047414b812e052c22884591ac1053625f8e5281d3077408480e881cb426c1e040dfa046404a047c08f06fa099c04790ff1ee20c5c375837d01ca0be4179903f04c6094c779862f0cd9023e072839d0dea023c3af8d5e811f087c08d837d01ca0e74047826501be05342b688a503ce075407a80250376024c12784091e4a0b6c0f9424f8d4e092c3b58481016106ee1bd82c4829b0e741be821f01be08bc0c8800481bf1d6c48b8d0b0a49023e117811b073a06ec04781d5114a03d4181843f0009023e12782f3044e046c1be80e501be023c39588a506d2115c779866a811f0df412790d9073a0fdc0a6835f043e046c06f808e849f06ec07282e70ad106ee0dd87e701ca06ec1ce811b114a03d4195837d1a163e6c127432b865637521bdc6a71ba90bd616b827a83e7199c334806d06d1052e78e845f1aad03961bf81f30b0207cc0a5837f0ebe0e741978da905ea21cc15a81d5027e18b4072805882970dfc3af839d066e1b9c6eb80e903aa07ac2b4814a81d30dfc1ce80e907ed052e41d814a83e70dec1ce837d0ece07ac25182f303e61d8445283c7102e3c5c2ac437b86f627221c0c3811ea1052e85b814a8adb0dfc1ce84a30b9215a40a645598b5a178a1bdc03b06f510fe179843f0161023e18a86f50fa6023c7b140e9866e03a40a24003805e00b4001452584ca0b141fa424f8ab2117c2288d4a83e71d84127403783e600dc2d3437b8ade0e741bd8185012d0dee1ce876706fe44041bd81bb09460614002821b078e0eac29286830b3216342b6459997c224d45888acf0bd60bc418981a90acf09ac51045258e1a1e6427dc4fb0b1a149227dc4fb13990dee0dd85b513ed06ee1bd8567037515be3f580588ad70b44359455f985e16245f445599a9e116478343878e0e0e1a2a8c7110f31147e28f89a48a9b225c45b454b860a086c3018f170f3e02c22a4d0fb1bde11ec0b380288a770b6c3a34531a02a2aaa293c22f1a9a143a291c55d06cd14762c6897081231074048451196aa398216fc70f05bd13e627c90ca8a1f0e0c69d41278bee049a286c6eb06320c5c30f8429086200a227fcebb1de23902276cbc30a922e0226ec9e3223a0f8a268c56b10c50ece27288c88693291c2c48a48822b0ecc08a834889973a2c36644c9813a029c18544c78b4639521a5c34b045e1bac6db4345868a3d6a262c58914a512de3728dec877b1d7427285db0b520ef427f90be889b1d4442044278bb61d4c2d48347015a42fa211c5bd10310b36166825288071c9425b43d98e1e108a1dec75311610dbe3a9883486cf1c3c2b74105818e134200fc01f02090d6604c888484631b9c118434189ca3c2a04ac70f01290c163a987aa81d30d6407442f7874211320f8c2bd0b31041600c81f08117041404542b796c216245a542b184960bbc12e428385660ac41778282854b06dc2be42318dda0d0488c4219914a0c144398383073a237c34e8d25078a1dfc36540bb8d3a1c3469283bd01761802101cadd0b062b920f6c759073a229408d84ad01e9069678b85e283470c541b7824d1f4901261168049067906760ce858d0b0a26320cecac50b0e262a0aecb070b062c220a3cad7138504963a985a3215e232207ac3831fda132a078c2a50b76426a040c1e520b603848954079965618dc593403b80f2020449880f10c7600ec00e859f0462020205ccae10b122b22040c01d00f203c4320803b0c762ba40ce80a50102080c2c68991028e0342040c01d01e2190401d819d15c21624101403b824a03c431d8641033a01e438c803b034a109c88f403b810202e40ba81250dfa03c431d864100f200740d2803b14e22f6c7398d970e3a0844079843d1112223c403882100ca2d740e782f680cb0e841c481dd00c900ee37e85850b122a344a78951184639cc6cb871d0076144407a888910a2201c2fa85f30ede1d8c7e487c304322c7432a915b0f82068c0ae41a5810213220a7c1df098d051e26f84b6810302040d28079014a051c1b34081834a01e42b2814f0101069609280f10c7619045ed81a50b1230820d2c125033a01e42c683e10aca053e1c181df0212053a093c70d0be1049603c89e300f203c431d81a508060d9c05281ed0856081433e84150a7a0adc10881270bce1bac2fd85d31a3e14340928bd3125a239a0f6c205042239cc46641a5926201e2078c19d003a03c4262818395ca1624566410183da10f4202854d1d4903c603c819d098a03c40808427033a060c2768079098a137407881010dfa1c741ec8889110e070c21e87f3034a162453b8b4d17be1abc77f44ed89ba077403c819d098a03c408083d9084f10f40f643d980f2067426284dd01e2060c08086fd0e3a2224443843d0fe606942c48a7717be3afc74180f31a8a287a0d2cc2f184a2f5c5498bfd0bd60c3c754418381e21374262819d00f202941c180fd086e04020a3c383086e03f2080c4050b123a92078c07909ba13140ce80a507b214f4796842b0cfa105409386e90dd604040928147125a) (ReplayFast.packedGroup 6 0x29c2c28adf075a2c6a053ceb707ae16144108c1b04762fda04ec041091a01041c181f480db1c8c24c84e3059101061c180a70ea219e40208227074636a446a82fd0dce1bac18b832902de0aca022c6790ea21a5c3ed84e9099501060208383008a0c5438880a70cf21d4437a84ed095a085c39a833300da040c08580b7013a3a2c014824504b901b627680a7008204b4036834a816f1c4426640418706011418a820f0e22029c33c86f510762554197821f045a045c0648663016e236c04e8040816f19e43a886970fb602da08bc67902c212b4304809d0be10326022838312aa087c0538711062a1d4437a80c903423a244ed83e4819319e43a88697019101160218023014e0ef4011804500b103be1628b4e819307cc3634045814e19e43a883830dea1b6427287dd02be0d2c02285a3046223240be833903d208b43cd835e808b1f741a586f502be139433c8751008a05f419685af0b5a3a2c36686970e7a276c0f1404589ca1d440218363008a11cc1a080ef004a006c06482cc81df1d447ae848306a202bc350818a808b1f741a586f502be139433c875101de00942068499008a0b32077c433066208b47ae848312fe0ce2074cb6b165230e45f08aed094630f475b8701062638d2053c0a70dea1362020c7330c0e00a40a5841b08220102053c0a701de13b408b84ba814f029c011812901d2163424089f681d32f8431a8bec814f0e0c011822f014e13b402c8103021619f43a981810b461c9409f87d90bc6187c2428d87064e15f437281b71bd9029e117833d0e5a19f411786f50a1e149c37686e70dd60c5c18c8429086203a405344ed804613ea150c21905421d1a26cc3a30d021edc25dc02300b10ef61de8058876b12f41da44b78e161aca21fc7510d2e10fc0a942b5987a30fc61c82b51da910e62b28438856b0ad461e44a395da30f45948db114650d8e2ce87c906c60ce224bc66b0cca1ab422b412d845e04b46db42c5959e2f3c5e28be717c22c441628f190626203411d42c5959e2fac5108db11621047e2d18fcd0dda1b9c08f425384a60b1429d448193e618d44f740a78052029c7dc8828879b16bc1e6433583621d220b7c6970ea21b342448664823f1d4c0919118821b09ec7af80ab015e1ab42eb874c81bb05bc0db81b90e91008e0118227074600ec33a852f01ba1a9408683350b3a37540858fec821b008c01d80dd0d4a16ac2ff870d0cea14bc1d182270dea37548a682590566021408f8fd10051037601180dd0746089c1c18335062e043223ac5b9203d10fe71e87448047008c11784359bfe00ea1f2c67909c2220c183853883b312ec193409d804201b404e90911da214e20a5c369029505f64908e3e816f13a43634023804602dc01d87db0ea21a5c0be81d91d1615ca011c023016e00ec1b1c6970cde1d44363821f02c207ce3a8869709ca13640f9845d0dc6054c8aa874483e7115c7af80ab0b7e429a011c0b700760e0c337869706c6006401181f31c2e098a1b1c66f0d2e0d8c19c810b020607cc70b8a8104f50d8e37386eb0f7d097e27685430a9e2e32107c711079209241b141cb9a42106c87d419d9166152208bc117033902de00e80b6833b154c18285a30aa20f243ea8326822f1c4418a86f5060a168c2a887250cba0c9c2f88df5043e083a05bc25f00761bd405b83a5073902de12f8435008600ec12f817b016e14f43a9852d0c82045c2a18ea4830308c43c987a106721b940c0911882f71c3435285ff039618ca05bc04304be00ec1e9854d1336067405b83ad1e56399c444888f100e20841cb83d502f60f94172863713e1097e1c1803b087e07d61d2817904bd072e2ff86a50e1a385c3c6866703ea072a13ec39704fa3c9a21fc4e710f50fc61f886410c762d9a03ccde700f10dee38686a506f510d63a9803b0ce623041e9854c87cb25b42c2896e87a7168c11c87a3096d0f062c48b1c875f2c842c48b0e873b19cc3db438191ce189a1bfcbd91e0509f6134815104f90df60b3836883330664058437b8bfe342470b863286bf139424e88af0a710d36249844b0d8d0cbe1178db70dd60ce2195c5650e5a45820b4c1690af50b9e821830a8297052c01442cd8b26178a15acb2904d628ca137cbeb0ace2c4212fc0fd02db18140a5c16d02950866168830a83771a543ba40b7816e147a0d9cea517d9046e116878a821b099c166826281eb19cc76582f50cc903a604686711b661a3206bc4df0ce61272029c6530c610126055809f0615010e3aa80d70eaa010c02481dd021a03a2024c1bb02360e7445280f500861d5415a821906fa01241138089084a097c373870d066e06cc057805283671d5484d83f505e606ca12fc1fb0d1e0f141e383af08ea125a024c39d00860df47b886e70091014e056847500a506ce3aa909b016215ac1fb81b30e9508663aa873883db1c3c3558eae80a7109402941bb86fa086412f414b88fa3b2a06fcc170b0a2f82029c0531cbe037c24b412993e616345f3411d80760162047c26f17d9012621a868e8087023c774811d114a023c1be8049073a077408489d505ce05141fe8eb10a52010c0c78fed1fd611ec3b2411d823a3ba4047411d914a04741978319011e0df4024839d05e60c0c0ee8145025202c42d89024823b0df44ea808f83da0df41ce84a3114a023c1f2839d03da))))) (q (q (q (ReplayFast.packedGroup 6 0x916388824484bb44742258f9b092909163d080951191023633e85f9011a11fc24b423f8cae0eac465423d8cee2f1c8338099005106f6281838d0786082c7aa81bd06c2441211dc5f70132419211cc5f9032d08be28882e5029108b621484311fc5089e6188bea825b04b428e8a18820f38141e18107113603ba105c5030b7e0e32083c5b9071904062c28c1a81eb168423b8326810710b40418722803305b41d0867308fe006404180f50e461264374810702023ce447f42099e3e13ea0f1caa70c6a2a820eecef30826126a0edc3c30a060c140d5c3d10f290676023823482c706ac1e185030eaa451c1e8819d016104b62c482c0820713c433c807f1e9502561828711020500860168d54802b00540108094810b077c846402b80560214270860b06c9040621982c91e01021601d802b0ce601f63a8882c80d308d40ff90628057182c1b2802b029e02ea015c60b0c8a025c32081010176078c04382850c1600ec3228097014a05d403e847f010a1c8c015842508d208247a0806906fa04b203ec60b017600ec0038645012e078c32080a5041610f416c871d11121fcc03d81630d3201f412c914c82c708440ee407d810e1e4434c82b104c609dc03e802b0e4e13543b68425085a058a03ec087074e11e423e81db103e01f40b1c1630051082e31b86410c1609b420241e38c16191404b8641020200ec003860b06f6078a0eec20b0645060e00380658c8a182c0328417012d019605d91150c6e1914320860b012e0194796843d0b9a3a92032c389017619043058645012e077403280f30306365c03d406590d60192112c5b7215106e6340889d07421d547be8f43010e351489580e1044a06e41fc4225a072065c3a188fe83e734440f98698837338ec3a4874703720b4484487788413318c43f8c7e820f19e43af8f7c80fb041c780406d88fe19cc03f806d00f9059623f81650af9080e1d0838907ed039610180e50b460822072c13903ca1d841d089c108321eb426b80e484071d841d0867321763cfc36d8239040608262d685af037e12a440b807f0101080e09c89c10832135c636418187420e240c041f383fe0ca20b7c67301de20920aac1bf0f2902ee00380ba825f083c04b40bb825e080c37e86450c16025c32081f3007619cc112815522ae14dc0bd914d087a09a423f80bb046e08240b78f2712d23872104cb5316b216445b184fd0a8e14820aac6370c821c6430583f107c22cac1138c1902aa082407b81b2844f0f4c22442258c8a182c04b821f841e00ea101c6450c16025c32081f30076083c1fd86a50bfe05ec0cb80bb040504be322860b012e18dc32081f30076087c11286fd041e3ebc52c8a4f025e453440482370d15089601d8a4314821a542ff811f032e25f210fc03b041e261a097ca59149e09f4097839683e719140f9860b043e025c20b84e6843f1d7c1808883012d07ce0f9860b0c8200ec3228097041e0d52060c6a50181083e34b8e8883e7182c3228097007618dc32083d303e60dec60c858713e107b63b081ed0f650216042842d0e4507ce33781f284170c4411241f58ea60c1438880ef0e8a2fd42d6887c83e71a5c3ba41e38c6e19043d283fb1d3228d20eac66f10b9072e352902c837f0c0c17988a5016106ee3a990b283471d841f641a191ba1102062c0c5058506760f383f283331a94349418f8272323c0cc418b89ee3ed20c0c1dd07f905f67e885c282f31c547d88dd9050209fc3e3820b015e457429983088103079404087bc82df2c642c18b2082bf1a5c876414b871207ac2b28b9306de2002084c1d503ce0422097c155151104b623f819700b609dc01485070afe23fc0768dca824b16bc0eb85e282470afc11e411f8cde06ea08dc4e90a5504360868280822f1c4405583cb1051042e35290ec82132a5c07741038ba23c5c1e48dec81fb12d4259874a81df1ab435580b081831c34691843d0e8e06fc06040e98eaa0f1486740bb814e00ea05bcc0317c101a623f89450afa1ba439b8196808711fc14d404188a600ea011c755015602b41e38814800f010405d8041000e068c00380690b6622cc2808383004615e423d80fc8047008c0038069008601642ed87531f7606dc285406980d2008c7564069800e1d4c0218041205a1a947bd802300d202da003c041000e02ee3a78386800f001c18a8eeb0175001e1c180bb000e0e940bc80fd0082042421b80250ad204ba05dc4bb000f010400380bb01931c942a540bb800e386c27640078086001c05d811f1dd502ee020875300d20dec02180bb004602da003c0410ea601a401180430e1a0e0c27d81250e4a1e642d184ad000e07340e481b7223214247878266814f1d4c35291590f2e1a4c13a83cc813b03ac34289c880830e14020409588664242020c023013a029c020844d074a1bd40648315122644f410f81cb1d5a1d4c04a83468193008c020844d013a010c05383a5084e0e0c6dc811b062e067475640a7808212340208e1b0082042405340b7816e3ae405b808f1fa6161456f8a271c9a307205bcb11159e2d3c5108bed04de378a053c0230082113404e8043074a237405b8383066e0c640538135019208fc2c48635185903265b584a30ac20ad2053c6e70ea6047c09180ef01d2063c0e180a6816f08bc33e850d0675029e053858515be0c4c58d40a79d72) (ReplayFast.packedGroup 6 0xa603c8019802e026c00c8cfd184d006603280170742024c3aa87351e7e421c00b83a10126367c02382470032089c075814907561b6c1c481fa8033005c0328047050a024c0b680cb00da006405283690052016c13c81310db60c92098c01701070e8446b401981060062036c1e100d903ae00b83a10126367c123831100ca005c1d08d9f008e091c07583ab1022089c2f5826b1cf606a2075c065002e0e843af8f3f210e38ec3af82170e8e11d417b409382b2011c10a86730cf205fc188813104d6024c1d58e0c8127011c135816705c2024c07587f710be3bec3418e188263157c31a813082ff0ebc31a8d0b02d32c342c48b1e82cf0c44023821500e20a3a0acc047042a19cc123822702b2057614787f90fc5056600b872b05c206020a4c5eb04d60c4410a87c10352202440587f510a60ee41638159051e146435c8bec826304c42c48c288263342c5f140eb808e08541ba90151d062aa42c48aac80cb019433986790cfa0dfc27f803b1d5a342c31a838080cb005c1d080651b3e3ab2032c00701d613fc00e806481d7026c00b4047829203ac00b80470262057434081b9098622740f081d10dba03bc0cb4131808e005c075827f02623ab40c184fe82bb03ac3408047002e130c3aa889d0dbe1b6c112847505e207ca0adc3c11615052602383bb002d04c667e8046825b064c134895a808f34dc02380ea80f3001c1a4404780f23a6c0968007002e021c75680a5074e2a5412380470f2204dc13480f3039e064c731881a808f0c4404383a70422087411490150a0e1fc423a82251ff6207c6888269073605440c9804701e61c440a983ab074e0fbc0e181311b9a0b8468881ff0a0e41fc2bf847b1fc504de80d87f11ff60c441d387910d3209a4170839b1b9a05440e183ee825b01e412780171d36091c076811d800e2a52076c3ad02a501e600b803b0cea01e42888129010e11fc5ae84990c8219140c684e1012d01e600e801700f204a401584fe80f300ec00b8129003a056c00387af00f21e940158153075a02e2075cd37029203ac0768a290cfa10d401d847f0bf2125a08dc7111a92085c4918db70dd2421c23a811a81db0ad407540158cf23c2434e8e89002903ae5168a208197059c2848944813b090c129405990660572021c2110869005e09b83550eb2005c128887b0de619f439a874f00b200ec11c86a507d1005e1068017044621ea00bc137120e1d6404c8509041a032c0038233061e1cb408e812d0e662f1c09b8907013205a400b8137120e1cc41aa875902a203b44cc8127013a010c6ff409d81d6272404e817e82d31d6411281370e661cc4003823306aa08346f789450afe27242368169042208f43fb885f1a2603ac38689e3050108f61068e81019505a61aa82051b221f9c31e80ea813302644928358826f1d6433c88a30ea2094443d83b7047a04dc2848225023616e40b4411b9d16046a128c20d044702ec69b8058841b362400e8058830f001c1d4417782ee45243718293071e08ac6ff83b1001e061a05ac5430a9e02d20c3c03b02020e4c0c3863d0b69047611591490dc637fc094838f0239078e2a08d82837b1bcc26141878d520e4a094ce29010e0e9c33f822b04460a0a080cb2d020204a40c38b6f037a2bc41d6800702a62a820dec12904a20eac08080071542061c5b7815382a603cc80d87f10fe63fec40d84f50f81054e04383a71a8a064c0e185348203001c550818716de28dc0808c391f5640543f9881b02a6311417287b507aa2bc41d5825082a7001c550810118723eac80a87f11ff628dc3a881e302a6310c13581bd1c021f020a9c1e312461c443a886970cde054c1068745079612e402241e3800e2a840808c391f5640543f88ffb146e061c5b78af11e4e36c41348c4308ba19bc3718137087d04060f18007030e04046228d4907520a9c4b385a31f9a08f2080c18716de28dc172810107560eb4578825197ce16242c28c2d0aa6306a080c0071542061c5b783d51036201c3e0826904d6310c5f385f900b604020c3c129030e078e616858917cd06f651b826b15423eac1394187837a0e843b08847176609440c341bd8ec2079478d416383c62a6a084c4c514a9041e0b18671152e0a541b98e05037a04240834163952e0dcc0b14295814a076a0d1c70f1ca503f63b080fd0b5a068a04dc3a10de6026a12fcd371772247c43882950a7a0d9c12f42959a6e2ee400e8097007637fc1088ac10dfa1c7444487f31d02001c53440b5816a34dc16240b5852a2e3405a8b8b1a6e18ec5c742958d2e0b0c5c490ed0bf21d448a482c3171209ee13d8dfe836b121422940b5812e08ec0da860b0c46192c0078a0905822e340da8b8f1a162ccc55b85f70c4642b442d878510b23f14172800714ba084474087f7077234d4791829504ae096c6cd80b51a8106d60da86a500750b0634e81b5859a0b045c68ef303690b061608b8f05b219045c442d9859a43b42ff82d91d6624ea16cc00f012d0b3616082c580762e3a161c60b012d0b067038096857f28fc2c48a3c840308041764297852e1b22001c00321410ad600e802a84f707fc13d829720761a6c33786c8856307fc0038234811b11fc393808c855319f4719429b842a3362140c595088905ae0b2816a83f307e418d855884ff0be41544277896e3a1a136c3110351)) (q (ReplayFast.packedGroup 6 0x7c35684228017074400540f5990a1cd2074c111036604d4015863b17b503263a985af066a06ea055cc9d01621d1c16786cc8153028c05486ab003d02563fa80431d010236004801480531a54014407b93c608ea02dc05b154d01ce3818114808f01ec6ff40298e0e1d5c456866f1cf90036415893f207900262d1875300521e5c01d8029098e1ac42d18753039a086c3928009223206dc78b808c8013124403980ab0052131c2d18753039a086c3868725008e002479b8393001a032446481c9036e15f424488f680131b7c004800700e6168c3a98029039a131c10d870d0e4a0ea400680c91192072424382a4808f140436f8009046200a43a9840f0e1a050c2b281f8801302ac014870d0e4a086c0238403081e01cc2d180e9012a122400440e980521c9420185a3098e1ac43a980e9039902ae2d18029098e1ac43a981cd081e1c9409f88c9015603a6093857c815700a420785650e4a148c779408d801a2322014c0e9076600a42d180e9119204b413b87250e16399478b81b7099d00a607a80e9119204b42d180290156023435981650235023607483b2805303d407488c90e4a023407488c90f26168c09580290dca04c42bc40298e4a03a446480291e2d04ae07488c9025a1b8c32e812a826315942428415000904b62d184af096a203a095c0290d661e62093c1b71e2d03a607485530aa2168c182872503be07640064111803a04d2074c07306ba03a42d181111cca049c26f8004824f168c73280050ea6168c2b285dc822306c403990a301eb40b43cc86e50b4644742bc40e980e6077c003875301d20612039c1eb01ea168c3a9807302221d2a039c5a3083201ca08ec63b0c7e097a039c07301ea205c3ca411b8b460f4c1a886b280e701cc46485a30e4a1b0c069804f0f5a0f4c01140739192168c3a9811b095237b43a582d101a601ca08dc0f50b46044620c881681eb03d426b88c881eb02b40f280f4821720ac60e4109849a00aa078c4bd029903ae6a98563002903a60bb83a8819701f400a40b9852a0052049c58d179d02362788c9c80fb023427288c903760d443ee807d0cee1d741a2408d89ca075c0f4875d228a1f7464e407d89ca19dc03e407b8cde0a5c876407989ca0052039c6e5031d01b6074806c80b729dc7c7801500e600ec11c85f900b60b5c469807b14b201e452183d3048a1aac0e9407b80e619f4379892b022101e601d847f00f201cc2fc805b04d2364c527407980e629dc2a782e307c6097a039c2b5153101b62fb86710216115c30d406b874e021c0968790804f009c00d823480cb1e940b14059817e382c0189054808f074c014c5a30f320b746f6401f81e2068a00cc4df0029005e2b2801580da00540358065011a00a40238019002a09ac648801f00b219f41708313002e1d5c3648683054617bc460869d119900a600a802880b30054036801f00b201ae003807a803f007c01d811c80b3001c3ab8679011a0194023801904d632441708db11016217c00a812b1d823bea00cc01500da007c01d80170abe01cc11386790eae230200ac01f0076016400c8079011a01b4023801f00ca00ec6d888090fea3a0c1b58c27002a20bc04988aa803301e4032808d00da006400f803b008e06340358e9b16ba09ac41782151d061fdc1dc885f051e111c77d407980da007c01d80791a6e090203cc019003e00ec03c8d490cfa019419f80b91a6e0234032801f0076011c1138093020102e64018fb91e11024e189826b0bde324422382a2811b007c046406d803e01b4046c03b1a6e091a036c019003e00ec03680799a6e3a6a036c047003e019401d82e5192209ac02ccd37044d00a60038028803f011c1428673002e016423f806d0bf2125c046842b00ae08e400f82f480db01643d780650032011c04980b900f201b431a8b5c8173024c02c87af02d218d40ad4093808e0a1400b805902c219cc032833f00320ebc0c6836b04fa00ac40482410fea1d3c74188c100f501663398065067e006402380170a2201641d6809309fe00ac756874f118229b410a8ec70f6a0dfc17085728127019400c851100b20eb402382850126057c1bf822f07aa206c00387f314da1b0480a409380b200642888065008e0a141348c9105ca0dfc3a8827a80f30b941d68f9304f901960328079028e005c69b824f007600ac06580b9120e026203cc065008e0a140a38161007634dc127406d803222f2035c019056d019600e806b0ea201941bc8eac80cb01ac33c80a51e121d4400e8379002e11340238a95048e040403290150422085408d8c2680d70074052801700d601b46c48241020218d46138099063a24ba036c01d00d901ae00e806b00db3624756406b814a011c14287af00d61bcc33e89e30bee05e430c8431045a17f4093406b803a01e4036806a80f33624120406d80da011c10a801d0032362474d8247044e0b940ae406d803a01b2032c7f11ff61fdc42f8ead048e011c1428161044e17bc135806480db362408e406b9b12309a032c23f0f8100a60848019802e01940238285005200ec00c40298eaa026c0b6867308fe01b40b58f7d1e7e19943358fd700d5006600c811d0716245c01488a5002e101c3dd8019000e01cc03d82bf062601e4014804704d60e54405885f00323b5468588cc80f31d6c00b83a107560fdc1fa87050ae9) (q (ReplayFast.packedGroup 6 0x26c33e8081002a001c06088a50de60e240f58099028a001c1008ff8812b007c005808d0eaa032c08b820a803f002c083800b1bfe002c110800b0cfa17e424b8479152e020400f80150f9e002c2fc867d019e125a00fc00b003e05b454b85051249007e0058a970bf2020437980070dde0c7c05c801f0712079c04a40b9801617e433e84970172033e005808d01020434876874308f22a5c00a85af035502e6040800b0de617e400386ef0cfa3aac100849708f22a5c38c8c6d083215a40d64081802a07ac005867d0dc6186400a88a501021e54005801501721d5442388a5010219f437980fd07d610a449281bf0b5e033a05cc00b0dc642b204fc7550bc616b40aa40818eaa0f141e38741034901fe3a484c10e8d002e00a80b903ca04e41d0875500fe027c05683c7001616bc0dd87ad18da1d2c3b486db073901fe05c81e5011a1d541018139078a3c5c04089c100fe09c205cc08d0172060c2a640d581f2365a067c121038203840a240838dfe062a020c015001221e2014c013005200745a740299b12004e69b8b4f00262d340148647166100a60208b4f0052005479a805f8dc61a1a020c041005303ac5a7802b168d004e00a80e700fa2d1c501800714a6017c5a78029169217a474a8ab100263a0c5a087f121b600245a1405f968e00a431b8b48805300a45a7801500be047c01d405f80522d3c00a807d168e19145984029802a1c1c01480071696294c74a8ab1061e1c7c598807d168e039c30684e51406020c10a805e818b005481686830bb60eac2d480c5126a0f645c180cf03961a5c080863d17d9033e3a98b4f000e29e41428beb019e2f8403e8bed05ca0f5431e881b0202201c4308b1104de1b5a067cbeb0bd62c44137826c818b24d400a81ed000e29e400a80d5159e0c3c81686830bb60eac5888755050a24d45f5826f035217bc08082070f650306379817c812b038c7f4400f801e0312049c00f03e102460079060810f003c7d6408384b63e5a02fc85708b2114469f405d80ba017c0418c1f04be3ca460785891799020e04180cb025d020e33c805d00be032c04b80eb129a10bc3a8801509d63a7427d81d30ae2040c0dd8f5a80bf020c04b821f00bd020e041804104bd020e33e808305d21384369842f041e395a041c07d0e11017e15a8c1480bb017c02e83b1025201845c8858b1369018e740853080c31d4c0bb405d80be0184031805d0c822c5c5ab8bc90b1a275c076801d15b1018e1cf81bd012e1d5401d86410c760304609406180c234dc5cd84170029018669b8b9b00be01740308b5b0106084458d8063026e13ea031c09316b6020c1088b1b01e6024413480950cea0acc043806313b902564a682e105f6324456f81f51822162c4ee806b80d620140e7409380c60e4a048ce29182e19d48ab86350201020e0498e29182e193c5ad82850fe21fec7fd86350202453c21e8adf17ee2c6c381835680c334dc5cd805f00ba30740308c17010617ac5e7858d13ba021c0488093a02a2c6a048c7f710aa18440488014810734dc5cd894d0422020c27d8699059603fc00a40839a6e08443c884fa80c304a427d405f80be0182038c0711e4501b67618bfe80c334dc02e8061010601b45138c1716362d6c10a82e50f6a057431a8adf183a453c08040839a6e0174030806d0c82007401d863b02f6304a036c205042201045138b1b16b60b940ae90d51839018669b805d1736282c59a8afb05ca018410887b5003a2ae2030cd37173610d404b405f80ba34dc02f80cf0136025a02fc05f0136018404989dc80c703dc5e740618082017e02f806112861f7c4eb81db0b16302a030c14b1de2302a02fc05f03062b7c1878a270eaa3a0c31a87f70fe2040442f8ffb0e1a0dec60e800d1635017e70286830c82289c58d8215202a18d43fb810110be452c085405d800e34dc5458a5f000e190431d8a8313c62a12020c42b0081011e023828b051a32fa023cca305123292007c111003a044402e806100be206c041806307aa0eac00789010ea21a5c4018047073218dc47d400f822201740308083079e190431d88fb0732003c0bd40638106017408882e10ae624041728641116a38a447d406180be1ff4041811100ba018c03686fd1c3a324411b82e100c2001c2b9914d11a218ec1cc406180c6044402e806d00c238e4108805f0dfa324417087fd1c3a08dc130406d810604440308063000e22fc71c8211005637fc471405f811a045202ec06d00ba020c337805f1e120e62041c03b0221017e02f811100da18fc097406d80da0844041406d80da001c08d408380da044404a805f12ba060c00388d10e221d54046805d00c20dcc23887df1172037410a8e5080bf01b4041805e8237234403080631c72240202fc00711a2044400e843511ca0844115805f1171020e04a811106e200ec02081d51e8d01b60888095003a060c046803b00da020c4a0405f80be018c093406d822218ec1cc800f012a044401d863b00da0e6208ac007100e231c08d8e130229046e40388f11c26231a08ac58511e9020e2c285870ce624a4379808311410256088801d022a0c8446c81110256243c04a8809023504ae0158110824f1e3c740411b9186384c47541119a6e005408880091295044669b8110822b001c46141118b0a24ca054c679202d007e054870f18da) (ReplayFast.packedGroup 6 0x313c06c819b004e13cc066800b032a13bc20f8554804f00f437986f50b82157468a83ff004e07dc01a8c55053a3122022c02518ba0114024c6f30dba1b6c378800504ae18ca022c0130de61bc4230800519d2095c311813b1916006c6668cb30572004c2308ce9009a02fc82c81431b7e43446438c9b19c23d9405e90350e861dec28d8ceb1de604646724025804a335c020c04b0de6118c84a40398db61ca41294025804a006c37987310e521bc439786f51996316466f82bd006609940fe86b908b2355400982851c2a067463b80f5051212c42338cc119ba0b4c28b80e917be2fb40c881a10175009600d86f30e621ca4378872f0dea099431781fd004a31dc6658c590ee200141f3877d08ce1e2466e851701ea06741428038804b07f437986f51c2a127c36e872f053a1224335401b8de61cbc37a8041009200940228d1503ba006c131829f004d006e02480410036004c01284bf20a2317422a8c630e5e018c36181dd01a601146298d1507fe124c311825b02820e2409d8c5118960864626803f053203640fb8c54808b006c12c8c58804b009402480410de61ca4378872f069a0012012c6dd0db618cc39786dd008201247798665003609546338c5103ba00ec00d804100923bcc62f86f30de21a7c3678c5d18aa183c3298c3c803701240098459009201043978ef303ba1a7c24a8cc5004a1b7c0228727053205c414f803100361bd408783ff04ba188c0298cc3190e325431780db03ee32ca022c04900821cbc77981dd0d3e1254662806f0de61bd4013804480a70124020872f03ba1a7c7798ce5092a01bc37986dd0de21994676806b04aa1b3c0228cc305fa014a035c04900821cbc12e86dd0db618ca022c0490082331400d844b2246004c018845900820124378801308c201ac2b485d90ba2034c63d8c9b19d60224272819f02ea4494022406b88b233a2018c0330062329a031c45900c311446304049814a012202fc30d016d015e21c8014809301040248015015a028c05784db0aca156c1da862a8093012436e872f002a11bc2b282ad00ae017c173803a80bf0054394881f03ae3c6a02bc0150aca0ab423780490e521bc402b82ef103e075c2d2820880af1b6c39482a0809f1bcc3788b29075a2daa024c0490db603c2024c38906061b6c398868e808b012426486dd0db6034c0279011061501060528523002900ae2ae8014804703cc03540139a6e002c00a8b830b0a00245cd400b802a0074015804100261d4c01d800b014e0d6c38c814f0009004e020801d0026002402e844f0076002c323811d02f63062009c01d007601040058585002617e40bd80228027007401d80410016001c00982b51592286c5ef8a7105ca1c6402080e9229a066411b83ab00d9010600f88c500761f6c020404392460c140048045020500ae00e80bb001200ac2a640418ce61d4c34b84e50152032418380aa80571d4c423800b030e007405d800900c2153200fc041003e00540158009000e1c147b5402b802a010400f80090e22001c021802b0cb5010e00387050e1a005400f804100fa016c00485850c762a12020c07f003e00543a980090e221c3438786e30db6015c1ce807300fa020402f8043023a010443387f30b0a018a040c53d016a23a421582a90f36035a039c01500ae0024388870f005623bc02b8711002a002401580d100ae007c2a18711002a01fc37b8009005601cc6d7888f1042221c3fd8889100e193c73980d50b36364c35d81231c3901ce00580090f39015e00a807f012a2a5c3a980730e7a1aac3568057012e178a02bc07f012a02040da80568103005403f8073012a1d4c0bb86710dc6198424b8dfe80e7025403f893b036a005400f80090e1e1c14040809500fe1b8c6848269002a1d4c0bb867100fa1c1400f80090e2201cc82182d50f2a161456f8c1f144e2d6c6f18b1a80e701fc04a893b08f22a5c00a8073012f075c3f2407380fe025449d84790dc6342413480150ea605dc54b807d0e0a00243868101003e170438881bb0bc602c42c787410166027c03981e3011d01ce41e883f0fc21fcc41087770b0a2b7c60f8a2716b60c3c86e8f2300e6370c14882130d11025603f80150ea61b8c04a86970cde199427284790886049402240958e0a1c3404a800480ff1c143868015003e002401d807f0202025404b86390311025600a8009003e113c047c58500b901fe00a807d00121c1403f808e810316145fb407f8e0a1c340808015001201fc31e805c80ff161400fc0150e0a1c34387801f00fa01fc0808bed0c7a13745c1407f802a007c03e870d0dc6008e3438615023a191c5f2401f802a1d4c00487050db6007c0118f4109f5008e382870d003e040400a8009179e1c44567870f178a001c53c8be10bd2436c3f88e84803f002c388803b002a1d4c38786e30db6001c479802b073a007c29e84d106de3c6c195816f03be03bc0588d0904ea0ea200fc711001600ac0038a711592004c37b871d1ce6365c444888f100e208458580fb075a1aec4e281531435002e005875502ee007c00588a5002a1d5442387b30b52176c1ef891c803f00540058095013217dc3aa8847003e0f141ee83db0811007e005807d012a02642fb801f00462294040875500fe06aa04ac01f0102002c3aa83c3019601ec04a83bf1051026600590ad0016)))) (q (q (ReplayFast.packedGroup 6 0x1dcc41c80c3110232c465d8743197a0af425281051a2e07140484011803600141308011002e001465b800f0036000432880190de204f40a1904f190232e43c281331072146c29f85c109a5004600786f10016004437986f1002e000c00c80130002003c0058c3f0dea016c108833f1d0200943fb81430c4a215477e846a80230ddc579400f80360014132400180020044007400180020064009801708d500460a18c58801f0064008801718c20014629805100060ae4627800f18ca0004009801b04ca11ac1bb8389027631340cd809318ce1d0c62d891106862aca008c003002e1af46304001802e318400186bd0e62006c397801d0032005c6308003018e0044624804b0042001462982b905d61fa43c487ef107200ac15790f700ea450c250800118ce317c3118df48057287c2c6807680431bcc14282890562315200ec01d002e31842458c5f0942000c0028c530572006435e90f6803b122c008804b0de61cbc37a828500d20044108841d002e3184001800500361bcc37886f504ca1af401d837700b6311c61f86b515e50066002801b04c2113c3798019003a31742058eb4803b005c0308019802e117c00c806319cd006622f844f0de6005c0028cb700061cbc205869f1d6a340463e8ca90c4600da008c0050069000e00b801b199e315c22f8003002e006c3948ccb028204f42f280148007006c6418019002e004c394802b0016006c00b8ccf18ae1944001878110621bc44e6858b0026006c00a855700210066009801b002a1454008c56519a1000e827801b08b63334379844f08161a7c1648002800b004400b801b0de61bc437a8005199e01940058019003a008410a8287187e331c1728f2506e62daa010c01b0022006412b87310e5e00e401f82aa8033005c66d800580220064010803d050a385c37986db0e521bc40228067000a0ddc04e8056807b0084008803d007f0ddc792403d8032006c00887310e5e0aac01cc6f30de2002c2cb40218032006c13340198032004400b801b04ae00e466582570016117c0fe86bd00820a1401e803f053a335463b82bb00410106379872f0dea443c70a849c807f09a437a86f10de6019410883ab22a62cba01ec2570d7a1bc4005810107ce1bd437980650492084401e83ab0de21bcc61f85e9165e40547fe87f102a2020c6048def011d00f666086dd0db61b8439486f10e5e41fc66a8b2f0722324c414874902e615dc335403983fa004401c40198032095c62c40198022002c37886f30036315c00b8c610d7a30fc4b586f500ca031c398872f04ce31440238f59042a0acc155848b1e4a317c30e83530942316c62682bb034e021a008c0190036004412b8cca8033006400d801118ae005c667845f0026188c65284a70f060934425803c8033006c0088017199e1adc3178cd28023005c00886b90d7a18bc67b40118c46006400b8011049a00962278025007b193432480318e5202ec015c0850029009642d878509550076654825719b50046379801300c6117c67390950c5e1a7c0258cf718fa00446544019802e1bcc63086bd0032004c0318c5d0d3e42543178c490096319c6288011857a004200cc01718c21af400c800b18c6005c63086bd0de61bc461f8c5904ae11940234019814a005c39486f10a7a10f421d853f0b8e11bc12580b0802f006c37986f10032005c0158049003a315c631804704c20094317843d18ce1ae417f8c3e804b006400d802b0092007462b804704c212c422786f30de2002c61f86b918ce00f43a18024803b005c01580490032006c00e8cd1199a00c400a80a502ad00c600d8ca50c1e1bcc378804c803b006400d8261003a00ac2278019009200c405f80550f06212c37986f1007e18bc21e80410d7232b4676860f009b137c02f40418c46113c32681090c9100fe00e802b089e006402480310de61bc437a806507ce002c01f86b9057a30fc6aa8215008100fe00c83e7003a012401f80418a26329a01fc01907ce00740158049089e01042898ced198600fc24f404180362464792401d8056113c00c8049006202fc02a878310961dcc00b8cab19d2183c0268cf10082013c00e86b919f2127c6fa864f00b2332200ec6f30de230fc0d7801d1e4a3322027c44f0c4618bc32486b919f1013600c801719560124674860f0056113c01880bf00aa1df4413840108410126231802b802e006400d86f30dba1bc43978013000a09840268049090a123c015862f0cc9013622a845918c5012662e846119d100ae397801b0e620acc37986f10076376402440178032006c00b802b04c10126022808a80571bcc37880050c5e12c436d87290056033427985d10e8900ae397802b03b9011e628860f18b9011600d804718ea31bc1438c72807b0b6c25a801900361bcc36e86db0e621ca4378872f0d66099c327800b0e920d3c79282ab0cd6165c244804718ea00f4637402585b6006400d86f30dba1cc4378872f0d66099c48c800b1e4a0404155866b0b2e0094244804718f1010600c8034807f193c02c403d98920164639403580360982018c03118ba00fc628401980820062012c38906ee0092013c30f0e021bc42f48635183e13e474040258de61bc42f68635009e2bb200cc019008a12c4012801300361bcc39886f108b2001422a804904ae188c6318c530276313482c81431896) (ReplayFast.packedGroup 4 0x3e0118136800b0054000801f002225343a981df000a307c33c84e5118a0d4449580c9015602840818043087d00164a6852300ba003c56f8643182e01ec002400f80021d4c58d80111e82289c0038a8b00ba003c5ad809b0c86305a007c2e5075a44843da8ec70422003c60b4011801634dc27d400f886a37fc60e40058c7a191c080400380160402000c00100f2000400d87c4800300540058003000a005c00c8001001e004409e81430b821af400d8651209e1e044188c8919ea14542ab4011802e006400980150e524232002c01b000a09941c48003002e001400c8001002200740098021004a163c3628014804b004c1bb802b193e002c00d86510572413c3c1877305d60a141bb86f10dea016c00986f317da30fc7ac8e830fe2009431280271d4e16cc27b8c088043006c00b80010ca2000c00280190022007415c904f0f061dcc175828506ee1bc437a805b00261bcc394872f0056002c0108bed187e10747ac8f1b038e009401382df0c46249a015c6f10de62bcc0188aea8043006c00b80010ca2000c00280190022007415c904f0f061dcc17583770de21bd402d80130de6002c61f8e830fee009442a829a803b006c3288cb7193200740178033005a32046598c710282122c8278cb9196a1e142e784a11a85007602a87830f0a)) (q (ReplayFast.packedGroup 3 0xa007c01b004608440098029001e00840168215001601ec10280038022000a00dc0250035008e01280230037004c00d4023803a005c009802900460eb4076802105ca378c763802b004e002a00ec0130039005e0038005802a005c00240278d822242004c0150012009a006c215202a1fdc3f8885f1ff60c44006402583de005200bc5850049002e0058016805b002c062402b801609ba013c00b09f500960058a788047002c56740218016288200ec00b1621006e0058bec8033005400580090225005e04680de802700540048012800b0024002400180023d02009c585000b34dc00240118c7a004a002c00b0009) (q (ReplayFast.packedGroup 1 0x2400e801f00021cac33986810cfa006400b800b001a004c0104001800e0014007831100360054009875303be3c6c0148001004201c4134802b22ae) (ReplayFast.packedGroup 0 0xa836d0012000407280148003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32502 : (runProg 6 (evenMask 217) (s32502,get4 s32502 0) p32502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h68 h76 h84 h93 h99 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32502 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3577,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z845 65),(R Z5223 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1666 1),Z5804,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z7123,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u102 Z289 102),Z3839,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1074 u93 93),Z5390,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1909,Z6118,Z1909,Z1909⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7371,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4411 u93 93),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1223,(R Z5527 u93 93),Z1223,Z1223⟩,⟨(R u121 Z2121 121),(R Z6718 u68 68),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3033 57),(R Z7735 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z679,Z4946,Z679,Z679⟩,⟨Z1433,(R Z5669 u106 106),Z1433,Z1433⟩,⟨(R Z2347 u125 125),Z6904,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z894 84),(R Z5275 u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1735 u38 38),Z5838,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2612 u116 116),Z7209,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4083 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1116,Z5410,Z1116,Z1116⟩,⟨(R u7 Z1981 7),Z6346,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z2859 127),Z7455,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u76 Z520 76),Z4508,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1288,(R Z5569 u93 93),Z1288,Z1288⟩,⟨(R Z2210 u35 35),(R Z6753 u68 68),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R Z3119 u116 116),Z7839,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4974 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1542 126),Z5689,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2429,Z6955,Z2429,Z2429⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3729,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z943,Z5322,Z943,Z943⟩,⟨(R u99 Z1805 99),Z5863,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u52 Z2677 52),Z7266,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4260 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),Z5451,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),(R Z6454 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2913,Z7572,Z2913,Z2913⟩⟩,⟨⟨(R u76 Z588 76),Z4627,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1355,(R Z5608 u106 106),Z1355,Z1355⟩,⟨Z2244,(R Z6807 u68 68),Z2244,Z2244⟩,(R u127 Z3256 127)⟩,⟨⟨Z754,(R Z5013 u106 106),Z754,Z754⟩,⟨Z1585,(R Z5756 u106 106),Z1585,Z1585⟩,⟨Z2454,Z7010,Z2454,Z2454⟩,Z3473⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3803,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z5356,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨(R u52 Z1838 52),(R Z6010 u68 68),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2761,Z7331,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z418 65),Z4344,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,Z5488,Z1182,Z1182⟩,⟨(R u102 Z2068 102),Z6570,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u121 Z2953 121),(R Z7647 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z625,Z4695,Z625,Z625⟩,⟨Z1388,Z5634,Z1388,Z1388⟩,⟨(R u76 Z2278 76),(R Z6874 u68 68),(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u126 Z3306 126)⟩,⟨⟨Z798,Z5037,Z798,Z798⟩,⟨Z1637,(R Z5777 u106 106),Z1637,Z1637⟩,⟨(R Z2503 u110 110),Z7060,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3593,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z853 65),Z5249,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1680 u35 35),Z5814,(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨Z2556,Z7146,Z2556,Z2556⟩⟩,⟨⟨Z294,Z3859,Z294,Z294⟩,⟨Z1079,Z5394,Z1079,Z1079⟩,⟨(R u102 Z1954 102),Z6150,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2831,Z7385,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z478 76),(R Z4432 u106 106),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1228,(R (R Z5544 u93 93) u106 106),Z1228,Z1228⟩,⟨(R u121 Z2128 121),(R Z6726 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3047 121),(R Z7754 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z692,Z4954,Z692,Z692⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5674,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6919,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3373⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3661,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z902 84),Z5292,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z1744 102),Z5843,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u99 Z2651 99),Z7222,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u71 Z326 71),Z4100,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1123,(R (R Z5421 u93 93) u106 106),Z1123,Z1123⟩,⟨(R u7 Z1993 7),Z6382,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2864,Z7476,Z2864,Z2864⟩⟩,⟨⟨(R u76 Z526 76),(R Z4567 u106 106),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5575 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2222,(R Z6760 u68 68),Z2222,Z2222⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z723 7),Z4984,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1547 u93 93),Z5694,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u127 Z2433 127),Z6976,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3750,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z948 84),(R Z5333 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5954 u68 68),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u52 (R Z2689 u20 20) 52),(R Z7297 u28 28),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨(R u71 Z362 71),Z4283,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1149 7),(R Z5467 u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2038,Z6478,Z2038,Z2038⟩,⟨(R Z2926 u116 116),(R Z7591 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u76 Z595 76),Z4640,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1364 u28 28),(R Z5612 u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2250,(R Z6833 u68 68),Z2250,Z2250⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R Z779 u12 12),(R Z5017 u106 106),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u127 Z1597 127),(R Z5762 u106 106),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u46 Z2465 46),Z7042,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3818,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,Z5360,Z1023,Z1023⟩,⟨Z1855,Z6030,Z1855,Z1855⟩,⟨(R Z2769 u125 125),Z7338,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z4364,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1203 u20 20),Z5494,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u102 Z2072 102),Z6614,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z2961 121),Z7673,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z638,Z4716,Z638,Z638⟩,⟨Z1392,Z5640,Z1392,Z1392⟩,⟨(R Z2289 u106 106),Z6887,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3320⟩,⟨⟨(R u76 Z802 76),Z5042,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1642,(R Z5783 u106 106),Z1642,Z1642⟩,⟨(R u57 Z2509 57),Z7067,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3609,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z864,Z5253,Z864,Z864⟩,⟨(R u65 Z1695 65),Z5821,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7162,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z306 7),Z3866,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5399,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u102 Z1966 102),Z6234,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2850 u63 63),Z7405,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z493,Z4448,Z493,Z493⟩,⟨(R u57 Z1242 57),(R (R Z5549 u93 93) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2143 46),(R Z6736 u68 68),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7770,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R Z702 u110 110),Z4960,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1461,Z5680,Z1461,Z1461⟩,⟨Z2402,Z6923,Z2402,Z2402⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3684,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z906 84),Z5300,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u102 Z1757 102),Z5848,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u99 Z2659 99),Z7232,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4116,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1127,(R Z5433 u106 106),Z1127,Z1127⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6414,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u127 Z2869 127),Z7508,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4580 u106 106),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1328,(R Z5588 u106 106),Z1328,Z1328⟩,⟨(R u99 Z2226 99),(R Z6768 u68 68),(R u99 Z2226 99),(R u99 Z2226 99)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z739 71),(R Z4992 u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1558,Z5699,Z1558,Z1558⟩,⟨Z2438,Z6987,Z2438,Z2438⟩,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3776,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z961,Z5340,Z961,Z961⟩,⟨(R u52 Z1830 52),(R Z5974 u68 68),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2732,(R Z7310 u28 28),Z2732,Z2732⟩⟩,⟨⟨(R u71 Z369 71),Z4303,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1165 71),Z5473,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2055,Z6518,Z2055,Z2055⟩,⟨(R Z2930 u116 116),Z7619,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z599,Z4651,Z599,Z599⟩,⟨Z1373,Z5617,Z1373,Z1373⟩,⟨Z2259,(R (R Z6844 u28 28) u68 68),Z2259,Z2259⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨Z787,Z5023,Z787,Z787⟩,⟨Z1614,(R Z5768 u106 106),Z1614,Z1614⟩,⟨Z2485,Z7049,Z2485,Z2485⟩,Z3505⟩⟩,⟨⟨⟨Z268,Z3823,Z268,Z268⟩,⟨Z1047,(R Z5376 u106 106),Z1047,Z1047⟩,⟨(R Z1894 u38 38),Z6050,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u126 Z2803 126),Z7348,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z436,(R (R Z4383 u93 93) u106 106),Z436,Z436⟩,⟨Z1210,Z5501,Z1210,Z1210⟩,⟨Z2076,Z6658,Z2076,Z2076⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7691 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z650 u93 93),Z4930,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u76 Z1423 76),Z5647,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2321 u61 61),(R Z6891 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3325⟩,⟨⟨Z811,Z5048,Z811,Z811⟩,⟨Z1652,Z5790,Z1652,Z1652⟩,⟨(R u57 Z2521 57),Z7076,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z887 u20 20),(R Z5270 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1703 65),Z5829,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2607 u116 116),Z7177,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4064,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1105,Z5405,Z1105,Z1105⟩,⟨(R (R u102 Z1974 102) u110 110),Z6298,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2854,(R Z7444 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R Z515 u12 12),(R Z4476 u106 106),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1271 121),(R Z5563 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2154 46),(R Z6748 u68 68),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3071,Z7786,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4969 u93 93) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5684,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2424 u63 63),(R Z6936 u28 28),(R Z2424 u63 63),(R Z2424 u63 63)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3696,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z935,Z5310,Z935,Z935⟩,⟨(R u99 Z1796 99),Z5855,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u52 Z2669 52),Z7243,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u7 Z337 7),Z4243,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),Z5446,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),Z6434,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u52 Z2885 52),Z7533,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u76 Z579 76),Z4596,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1338,Z5592,Z1338,Z1338⟩,⟨(R u99 Z2235 99),(R Z6778 u68 68),(R u99 Z2235 99),(R u99 Z2235 99)⟩,(R u127 Z3246 127)⟩,⟨⟨(R u71 Z746 71),Z4996,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1577 u63 63),Z5705,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u127 Z2443 127),(R Z6995 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3469⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3793,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1001 84),Z5349,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u52 Z1834 52),(R (R Z5990 u28 28) u68 68),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7324,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),Z4319,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),Z5482,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u102 Z2059 102),(R Z6546 u28 28),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7638,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z615,Z4668,Z615,Z615⟩,⟨Z1379,Z5629,Z1379,Z1379⟩,⟨Z2273,(R Z6869 u68 68),Z2273,Z2273⟩,(R u126 Z3302 126)⟩,⟨⟨Z794,Z5031,Z794,Z794⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5772 u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2498,Z7056,Z2498,Z2498⟩,Z3521⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3830,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1062,(R Z5380 u106 106),Z1062,Z1062⟩,⟨(R u102 Z1900 102),Z6066,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7356 u28 28),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨Z460,(R Z4396 u93 93),Z460,Z460⟩,⟨(R u84 Z1219 84),(R (R Z5522 u93 93) u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2089 57),Z6698,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3020 57),Z7718,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z654,Z4940,Z654,Z654⟩,⟨(R u84 Z1429 84),(R Z5665 u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6896,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3341⟩,⟨⟨(R u1 Z827 1),Z5196,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1656,Z5796,Z1656,Z1656⟩,⟨(R u121 Z2538 121),Z7101,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3579,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R Z5237 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1668 1),Z5805,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2548 121),(R Z7131 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u102 Z291 102),Z3841,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1075 u93 93),Z5391,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1923,Z6126,Z1923,Z1923⟩,⟨Z2825,Z7376,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z469 76),(R Z4412 u93 93),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 Z1225 84),(R Z5529 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2123 121),(R Z6719 u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3034 57),(R Z7737 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z680,Z4947,Z680,Z680⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5670 u106 106),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6905,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,Z5282,Z897,Z897⟩,⟨(R Z1738 u38 38),Z5839,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2613,Z7216,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z322 71),(R Z4084 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1118,Z5412,Z1118,Z1118⟩,⟨(R u7 Z1986 7),Z6354,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z2860 127),Z7462,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4556 u106 106),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5570 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2213 u35 35),(R Z6756 u68 68),(R Z2213 u35 35),(R Z2213 u35 35)⟩,Z3120⟩,⟨⟨(R u7 Z719 7),(R Z4976 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1544 126),Z5690,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u127 Z2430 127),Z6965,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3732,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z944 84),Z5324,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u99 Z1808 99),Z5864,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u52 Z2678 52),Z7278,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u7 Z342 7),Z4263,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),Z5452,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2030,Z6462,Z2030,Z2030⟩,⟨Z2914,Z7582,Z2914,Z2914⟩⟩,⟨⟨(R u76 Z591 76),Z4628,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1358,(R Z5609 u106 106),Z1358,Z1358⟩,⟨Z2245,(R Z6812 u68 68),Z2245,Z2245⟩,(R u127 Z3257 127)⟩,⟨⟨Z758,(R Z5014 u106 106),Z758,Z758⟩,⟨(R u127 Z1586 127),(R Z5758 u106 106),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2459,Z7023,Z2459,Z2459⟩,Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3805,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z5357,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R u99 Z1845 99),(R Z6014 u68 68),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2764,Z7332,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z421 65),Z4347,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1196,Z5489,Z1196,Z1196⟩,⟨(R u102 Z2069 102),Z6578,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u121 Z2955 121),(R Z7648 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z626,Z4696,Z626,Z626⟩,⟨Z1389,Z5635,Z1389,Z1389⟩,⟨Z2285,Z6884,Z2285,Z2285⟩,Z3317⟩,⟨⟨Z799,Z5038,Z799,Z799⟩,⟨Z1638,(R Z5779 u106 106),Z1638,Z1638⟩,⟨(R Z2504 u110 110),Z7062,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3594,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),Z5250,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5817,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2560,Z7158,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z302 7),Z3860,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1082,Z5395,Z1082,Z1082⟩,⟨(R u102 Z1957 102),Z6202,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2847 u63 63),Z7387,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u76 Z480 76),Z4440,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1232,(R (R Z5545 u93 93) u106 106),Z1232,Z1232⟩,⟨(R Z2131 u106 106),(R Z6730 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z3048 121),(R Z7755 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z695,(R Z4956 u106 106),Z695,Z695⟩,⟨(R u84 Z1438 84),Z5675,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6920,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3375⟩⟩,⟨⟨⟨Z35,Z3663,Z35,Z35⟩,⟨(R u84 Z903 84),Z5295,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u102 Z1750 102),Z5844,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u99 Z2655 99),Z7223,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u71 Z330 71),Z4103,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1124,(R Z5423 u93 93),Z1124,Z1124⟩,⟨(R u7 Z1997 7),Z6386,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 Z2865 127),Z7478,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4568 u106 106),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1316,(R Z5578 u93 93),Z1316,Z1316⟩,⟨(R u99 Z2223 99),(R Z6763 u68 68),(R u99 Z2223 99),(R u99 Z2223 99)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z725 7),Z4985,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1553,Z5695,Z1553,Z1553⟩,⟨Z2434,Z6978,Z2434,Z2434⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3754,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z950 84),(R Z5334 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5958 u68 68),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u52 (R Z2690 u20 20) 52),Z7298,(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩⟩,⟨⟨(R u71 Z363 71),Z4292,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),(R Z5468 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2052 u38 38),(R Z6494 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R Z2927 u116 116),Z7599,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z4643,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R Z1365 u28 28),(R Z5613 u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2253,(R (R Z6840 u28 28) u68 68),Z2253,Z2253⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R Z780 u12 12),(R Z5018 u106 106),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u127 Z1598 127),(R Z5763 u106 106),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u46 Z2467 46),Z7045,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3820,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,Z5361,Z1032,Z1032⟩,⟨(R (R Z1870 u68 68) u116 116),Z6038,(R (R Z1870 u68 68) u116 116),(R (R Z1870 u68 68) u116 116)⟩,⟨(R Z2770 u125 125),Z7339,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4371 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1205 u20 20),Z5496,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2073,Z6618,Z2073,Z2073⟩,⟨(R u121 Z2962 121),Z7674,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z646 u93 93),Z4721,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1393,Z5641,Z1393,Z1393⟩,⟨Z2295,Z6888,Z2295,Z2295⟩,Z3321⟩,⟨⟨(R u76 Z803 76),Z5043,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1643,(R Z5784 u106 106),Z1643,Z1643⟩,⟨(R u57 Z2512 57),Z7070,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3610,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z881,Z5255,Z881,Z881⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5823,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2592,Z7166,Z2592,Z2592⟩⟩,⟨⟨(R u7 Z308 7),Z3868,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5400,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u102 Z1969 102),(R Z6254 u28 28),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2851 u63 63),Z7417,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z505,Z4451,Z505,Z505⟩,⟨(R u57 Z1248 57),(R Z5556 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2147 46),(R Z6737 u68 68),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z3058 121),Z7782,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z703 u110 110),Z4961,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1464,Z5681,Z1464,Z1464⟩,⟨Z2403,Z6926,Z2403,Z2403⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3689,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z910,Z5301,Z910,Z910⟩,⟨(R Z1762 u106 106),Z5850,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2661 u116 116),Z7233,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z334,Z4192,Z334,Z334⟩,⟨Z1128,Z5440,Z1128,Z1128⟩,⟨(R u71 Z2012 71),Z6418,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2874,Z7518,Z2874,Z2874⟩⟩,⟨⟨(R u76 Z575 76),(R Z4583 u106 106),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1331,Z5589,Z1331,Z1331⟩,⟨(R u99 Z2230 99),(R Z6771 u68 68),(R u99 Z2230 99),(R u99 Z2230 99)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 Z740 71),Z4993,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1559,Z5700,Z1559,Z1559⟩,⟨(R u127 Z2439 127),Z6988,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3445⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3778,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z969 u67 67),(R Z5342 u106 106),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1831,(R Z5978 u68 68),Z1831,Z1831⟩,⟨Z2735,Z7314,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z370 71),Z4304,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1167 71),Z5476,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2056 u38 38),Z6530,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u57 Z2939 57),Z7620,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z602,Z4652,Z602,Z602⟩,⟨Z1375,Z5622,Z1375,Z1375⟩,⟨(R Z2264 u12 12),(R Z6850 u68 68),(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z788,Z5026,Z788,Z788⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5769 u106 106),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2488,Z7050,Z2488,Z2488⟩,Z3506⟩⟩,⟨⟨⟨(R Z269 u38 38),Z3824,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1049,(R Z5377 u106 106),Z1049,Z1049⟩,⟨(R Z1895 u38 38),Z6054,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7349,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨Z440,(R (R Z4384 u93 93) u106 106),Z440,Z440⟩,⟨(R u84 Z1213 84),Z5506,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2081,Z6662,Z2081,Z2081⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7699,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z651 u93 93),Z4931,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u84 Z1425 84),Z5650,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2332,Z6892,Z2332,Z2332⟩,Z3326⟩,⟨⟨(R u1 Z814 1),Z5049,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1653,Z5791,Z1653,Z1653⟩,⟨(R u57 Z2524 57),Z7081,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z888 u20 20),(R Z5271 u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1704 65),Z5830,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2608 u116 116),Z7182,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4068 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1107,Z5406,Z1107,Z1107⟩,⟨(R (R u102 Z1975 102) u110 110),Z6318,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2855,(R Z7447 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R Z517 u12 12),Z4484,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1276 121),(R Z5564 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,(R Z6750 u68 68),Z2189,Z2189⟩,⟨(R u52 Z3079 52),Z7804,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4971 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5685,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2426 u63 63),Z6937,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z938 u20 20),Z5315,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u99 Z1797 99),Z5857,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u52 Z2671 52),Z7247,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u7 Z338 7),Z4244,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),Z5447,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),Z6438,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2888,Z7540,Z2888,Z2888⟩⟩,⟨⟨(R u76 Z582 76),Z4603,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1339,Z5593,Z1339,Z1339⟩,⟨Z2238,(R Z6787 u68 68),Z2238,Z2238⟩,(R u127 Z3247 127)⟩,⟨⟨(R u71 Z748 71),Z4997,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1578 u63 63),(R Z5753 u106 106),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u127 Z2444 127),(R Z6997 u28 28),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3470⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3799,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z1007 84),(R Z5353 u106 106),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u52 Z1835 52),(R Z5994 u68 68),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7326,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),Z4324,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),Z5483,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2061,(R Z6550 u28 28),Z2061,Z2061⟩,⟨(R u121 Z2949 121),Z7639,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z620,Z4675,Z620,Z620⟩,⟨Z1384,Z5630,Z1384,Z1384⟩,⟨Z2274,(R Z6870 u68 68),Z2274,Z2274⟩,(R u126 Z3303 126)⟩,⟨⟨(R u76 Z795 76),Z5033,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1633,(R Z5774 u106 106),Z1633,Z1633⟩,⟨Z2500,Z7057,Z2500,Z2500⟩,Z3522⟩⟩,⟨⟨⟨(R u102 Z286 102),Z3833,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1070 u93 93),Z5382,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u102 Z1902 102),Z6070,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u126 Z2813 126),(R Z7358 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4399 u93 93),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1220 84),(R Z5524 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2091 57),(R Z6713 u68 68),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3021 57),Z7720,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4942 u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u76 Z1430 76),(R Z5666 u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6897,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3351⟩,⟨⟨(R u1 Z830 1),Z5202,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1657,Z5797,Z1657,Z1657⟩,⟨(R u121 Z2541 121),Z7112,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),Z5244,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1677 1),Z5808,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2550 121),Z7139,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u102 Z292 102),Z3854,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1076,Z5392,Z1076,Z1076⟩,⟨(R u102 Z1951 102),(R Z6130 u28 28),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2826,Z7383,Z2826,Z2826⟩⟩,⟨⟨Z472,(R Z4416 u93 93),Z472,Z472⟩,⟨(R u84 Z1226 84),(R Z5530 u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2125 121),(R Z6720 u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7742 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z684,Z4948,Z684,Z684⟩,⟨(R u84 Z1435 84),Z5672,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6906,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3627,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z899,Z5285,Z899,Z899⟩,⟨(R u102 Z1739 102),Z5840,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u52 Z2617 52),Z7219,(R u52 Z2617 52),(R u52 Z2617 52)⟩⟩,⟨⟨(R u71 Z324 71),Z4092,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1119,Z5413,Z1119,Z1119⟩,⟨(R u7 Z1987 7),Z6358,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z2862 127),Z7474,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4560 u106 106),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5572 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u99 Z2217 99),(R Z6758 u68 68),(R u99 Z2217 99),(R u99 Z2217 99)⟩,(R Z3121 u116 116)⟩,⟨⟨(R u7 Z720 7),(R Z4981 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1545 126),Z5691,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2431,Z6966,Z2431,Z2431⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3738,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z945 84),(R Z5328 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5866,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u52 Z2680 52),Z7279,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u7 Z343 7),Z4268,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),(R Z5465 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2035,Z6470,Z2035,Z2035⟩,⟨Z2924,Z7583,Z2924,Z2924⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z4631,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1361,(R Z5610 u106 106),Z1361,Z1361⟩,⟨Z2247,(R Z6818 u68 68),Z2247,Z2247⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z768,(R Z5015 u106 106),Z768,Z768⟩,⟨(R u127 Z1588 127),(R Z5759 u106 106),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2461,Z7040,Z2461,Z2461⟩,Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3806,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),Z5358,(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨(R u99 Z1846 99),(R Z6018 u68 68),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R Z2766 u125 125),Z7335,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u65 Z422 65),Z4359,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1197,Z5491,Z1197,Z1197⟩,⟨(R u102 Z2070 102),Z6606,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u121 Z2956 121),Z7654,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z629,Z4703,Z629,Z629⟩,⟨Z1390,Z5636,Z1390,Z1390⟩,⟨(R u76 Z2286 76),Z6885,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3318⟩,⟨⟨Z800,Z5039,Z800,Z800⟩,⟨Z1640,(R Z5780 u106 106),Z1640,Z1640⟩,⟨(R Z2506 u110 110),Z7063,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3596,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),Z5251,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1692 65),Z5818,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2564 52),Z7159,(R u52 Z2564 52),(R u52 Z2564 52)⟩⟩,⟨⟨(R u7 Z304 7),Z3861,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1088,Z5397,Z1088,Z1088⟩,⟨(R u102 Z1960 102),Z6210,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2848,Z7391,Z2848,Z2848⟩⟩,⟨⟨Z483,Z4444,Z483,Z483⟩,⟨Z1235,(R (R Z5546 u93 93) u106 106),Z1235,Z1235⟩,⟨(R u46 Z2137 46),(R Z6731 u68 68),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7756 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R Z700 u110 110),Z4958,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u76 Z1439 76),Z5677,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6921,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3670,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z904 84),Z5296,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u102 Z1751 102),Z5845,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u99 Z2656 99),Z7227,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u71 Z331 71),Z4104,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1125,(R Z5424 u93 93),Z1125,Z1125⟩,⟨(R Z1998 u35 35),Z6398,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R u127 Z2866 127),Z7495,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z535,(R Z4571 u106 106),Z535,Z535⟩,⟨Z1320,(R Z5579 u93 93),Z1320,Z1320⟩,⟨(R u99 Z2224 99),(R Z6766 u68 68),(R u99 Z2224 99),(R u99 Z2224 99)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z733 71),Z4986,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1554,Z5696,Z1554,Z1554⟩,⟨(R u127 Z2435 127),Z6984,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3756,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z952 84),(R Z5335 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5962 u68 68),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u52 (R Z2691 u20 20) 52),Z7301,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨(R u71 Z364 71),Z4296,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1161 71),(R Z5470 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2053 u38 38),Z6502,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2928,Z7606,Z2928,Z2928⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z4644,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1369,(R Z5614 u106 106),Z1369,Z1369⟩,⟨Z2254,(R (R Z6842 u28 28) u68 68),Z2254,Z2254⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R Z783 u12 12),(R Z5019 u106 106),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1600 u93 93),(R Z5765 u106 106),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u46 Z2469 46),Z7047,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3821,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,(R Z5374 u106 106),Z1044,Z1044⟩,⟨Z1871,Z6042,Z1871,Z1871⟩,⟨(R Z2771 u125 125),Z7345,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4372 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1207 u20 20),Z5497,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2074,Z6626,Z2074,Z2074⟩,⟨(R u121 Z2963 121),Z7675,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z647,(R Z4927 u106 106),Z647,Z647⟩,⟨Z1421,Z5644,Z1421,Z1421⟩,⟨(R u46 Z2304 46),Z6889,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3322⟩,⟨⟨Z804,Z5044,Z804,Z804⟩,⟨Z1646,(R Z5786 u106 106),Z1646,Z1646⟩,⟨(R u57 Z2515 57),(R Z7072 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3611,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z882,Z5256,Z882,Z882⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5825,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2593,Z7175,Z2593,Z2593⟩⟩,⟨⟨(R u7 Z314 7),Z3875,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5401,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6262,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2852,Z7428,Z2852,Z2852⟩⟩,⟨⟨Z512,Z4460,Z512,Z512⟩,⟨(R u121 Z1265 121),(R Z5559 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 Z2149 46),(R Z6742 u68 68),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z3059 121),Z7783,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z704 u110 110),Z4963,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5682,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2406,Z6931,Z2406,Z2406⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3691,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z915,Z5304,Z915,Z915⟩,⟨(R u99 Z1792 99),Z5853,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R u52 Z2667 52),Z7234,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4199 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1129,(R Z5444 u106 106),Z1129,Z1129⟩,⟨(R u71 Z2013 71),Z6426,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2878,(R Z7522 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z576 76),(R Z4584 u106 106),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1336,Z5590,Z1336,Z1336⟩,⟨(R u99 Z2232 99),(R Z6773 u68 68),(R u99 Z2232 99),(R u99 Z2232 99)⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨(R u71 Z742 71),Z4994,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1565,Z5702,Z1565,Z1565⟩,⟨Z2440,Z6991,Z2440,Z2440⟩,Z3446⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3780,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z997 84),Z5345,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u52 Z1832 52),(R Z5982 u68 68),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7320,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z386 u68 68),Z4308,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u71 Z1169 71),Z5478,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u102 Z2057 102),(R Z6534 u28 28),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u57 Z2941 57),Z7622,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z609,Z4655,Z609,Z609⟩,⟨Z1376,Z5625,Z1376,Z1376⟩,⟨(R Z2266 u12 12),(R Z6857 u68 68),(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u76 Z790 76),Z5029,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5770 u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2489,Z7052,Z2489,Z2489⟩,Z3517⟩⟩,⟨⟨⟨(R Z270 u38 38),Z3825,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1053,(R Z5378 u106 106),Z1053,Z1053⟩,⟨(R u102 Z1898 102),Z6058,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u126 Z2807 126),Z7352,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z450,(R Z4391 u93 93),Z450,Z450⟩,⟨(R u84 Z1215 84),(R Z5509 u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2083,Z6674,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7706,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z652,Z4932,Z652,Z652⟩,⟨Z1427,(R Z5663 u106 106),Z1427,Z1427⟩,⟨Z2334,Z6893,Z2334,Z2334⟩,Z3335⟩,⟨⟨(R u1 Z817 1),Z5051,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1654,Z5793,Z1654,Z1654⟩,⟨(R u57 Z2525 57),Z7089,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3616,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z891 84),(R Z5272 u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1712,Z5833,Z1712,Z1712⟩,⟨(R Z2610 u116 116),Z7187,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4072,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1108,Z5408,Z1108,Z1108⟩,⟨(R (R u102 Z1976 102) u110 110),Z6326,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u127 Z2856 127),(R Z7449 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R Z518 u12 12),Z4492,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1277 121),(R Z5566 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2193,(R Z6751 u68 68),Z2193,Z2193⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7808,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4972 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1539 126),Z5687,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2427 u63 63),Z6940,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z940 u20 20),(R Z5317 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u99 Z1799 99),Z5858,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u52 Z2672 52),(R Z7251 u28 28),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u7 Z339 7),Z4248,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),Z5448,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6446,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u52 Z2897 52),Z7552,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u76 Z584 76),Z4612,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1340,Z5595,Z1340,Z1340⟩,⟨Z2242,(R Z6800 u68 68),Z2242,Z2242⟩,(R u127 Z3254 127)⟩,⟨⟨(R u71 Z749 71),Z4999,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1579 u63 63),(R Z5754 u106 106),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u127 Z2446 127),Z7003,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3471⟩⟩,⟨⟨⟨Z194,Z3800,Z194,Z194⟩,⟨(R u84 (R Z1017 u68 68) 84),Z5354,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1836,(R Z5998 u68 68),Z1836,Z1836⟩,⟨Z2757,Z7327,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z398 1),(R Z4332 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),Z5485,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2062,(R Z6554 u28 28),Z2062,Z2062⟩,⟨(R u121 Z2951 121),(R Z7643 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z621,Z4683,Z621,Z621⟩,⟨Z1385,Z5632,Z1385,Z1385⟩,⟨(R u76 Z2275 76),(R Z6871 u68 68),(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u76 Z796 76),Z5034,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1634,(R Z5775 u106 106),Z1634,Z1634⟩,⟨(R Z2501 u110 110),(R Z7058 u28 28),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3524⟩⟩,⟨⟨⟨Z287,Z3835,Z287,Z287⟩,⟨Z1072,Z5384,Z1072,Z1072⟩,⟨(R u102 Z1903 102),Z6082,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7364,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4400 u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u84 Z1221 84),(R Z5525 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2095 57),(R Z6714 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3022 57),Z7722,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z657,Z4944,Z657,Z657⟩,⟨(R u84 Z1431 84),(R Z5667 u106 106),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6898,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3352⟩,⟨⟨(R u65 Z840 65),Z5203,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1658,Z5799,Z1658,Z1658⟩,⟨(R u121 Z2542 121),Z7117,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R Z5248 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1678 1),Z5811,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2551 121),Z7141,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u102 Z293 102),Z3858,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1077,Z5393,Z1077,Z1077⟩,⟨(R u102 Z1953 102),Z6138,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2828,Z7384,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z477 76),Z4424,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u84 Z1227 84),(R (R Z5543 u93 93) u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 Z2126 121),(R Z6725 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3046 121),(R Z7743 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z689,Z4949,Z689,Z689⟩,⟨(R u76 Z1436 76),Z5673,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6911,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3633,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z901 84),Z5290,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1741,Z5841,Z1741,Z1741⟩,⟨(R u52 Z2620 52),Z7221,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u71 Z325 71),Z4096,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1121,Z5415,Z1121,Z1121⟩,⟨(R u7 Z1992 7),Z6370,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2863,Z7475,Z2863,Z2863⟩⟩,⟨⟨(R u76 Z525 76),(R Z4564 u106 106),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5574 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u99 Z2220 99),(R Z6759 u68 68),(R u99 Z2220 99),(R u99 Z2220 99)⟩,(R Z3123 u116 116)⟩,⟨⟨(R u7 Z722 7),Z4983,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1546 126),Z5693,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2432,Z6967,Z2432,Z2432⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3741,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z947 84),(R (R Z5330 u93 93) u106 106),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5869,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u52 Z2683 52),Z7295,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4275 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),(R Z5466 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2036,Z6474,Z2036,Z2036⟩,⟨(R Z2925 u116 116),Z7587,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z4632,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R Z1363 u28 28),(R Z5611 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2248,(R Z6823 u68 68),Z2248,Z2248⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z774,(R Z5016 u106 106),Z774,Z774⟩,⟨(R u127 Z1589 127),(R Z5761 u106 106),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2463,Z7041,Z2463,Z2463⟩,Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3809,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),Z5359,(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨(R u99 Z1849 99),(R Z6026 u68 68),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R Z2767 u125 125),Z7337,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4360,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1198,Z5492,Z1198,Z1198⟩,⟨(R u102 Z2071 102),Z6610,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z2957 121),Z7661,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z632,Z4704,Z632,Z632⟩,⟨Z1391,Z5638,Z1391,Z1391⟩,⟨(R u76 Z2287 76),Z6886,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3319⟩,⟨⟨(R u76 Z801 76),Z5040,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1641,(R Z5781 u106 106),Z1641,Z1641⟩,⟨Z2507,Z7064,Z2507,Z2507⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3608,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,Z5252,Z859,Z859⟩,⟨(R u65 Z1694 65),Z5820,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2576 52),Z7160,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u7 Z305 7),Z3864,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5398,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u102 Z1963 102),Z6230,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z2849 u63 63),Z7394,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R Z491 u106 106),Z4447,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u57 Z1239 57),(R (R Z5548 u93 93) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2140,(R Z6732 u68 68),Z2140,Z2140⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7758 u28 28),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R Z701 u110 110),Z4959,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5678,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2401,(R Z6922 u28 28),Z2401,Z2401⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3683,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z905 84),Z5298,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1754,Z5847,Z1754,Z1754⟩,⟨(R u99 Z2658 99),Z7230,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u71 Z332 71),Z4112,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1126,(R Z5428 u93 93),Z1126,Z1126⟩,⟨(R u71 Z2007 71),(R Z6410 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 Z2868 127),Z7506,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R Z545 u67 67),(R Z4572 u106 106),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1322,(R Z5584 u93 93),Z1322,Z1322⟩,⟨Z2225,(R Z6767 u68 68),Z2225,Z2225⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z736 71),Z4988,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1556,Z5698,Z1556,Z1556⟩,⟨(R u127 Z2437 127),Z6986,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3757,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,(R Z5337 u93 93),Z958,Z958⟩,⟨Z1818,(R Z5970 u68 68),Z1818,Z1818⟩,⟨Z2719,Z7309,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z368 71),Z4300,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1163 71),(R Z5471 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2054 u38 38),Z6514,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R Z2929 u116 116),Z7618,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z4649,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1372,(R Z5615 u106 106),Z1372,Z1372⟩,⟨Z2256,(R (R Z6843 u28 28) u68 68),Z2256,Z2256⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u76 Z785 76),Z5021,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1606,(R Z5766 u106 106),Z1606,Z1606⟩,⟨Z2472,Z7048,Z2472,Z2472⟩,Z3503⟩⟩,⟨⟨⟨Z247,Z3822,Z247,Z247⟩,⟨Z1046,(R Z5375 u106 106),Z1046,Z1046⟩,⟨Z1885,Z6046,Z1885,Z1885⟩,⟨(R u126 Z2800 126),Z7347,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4376 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1209 84),Z5500,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2075,Z6654,Z2075,Z2075⟩,⟨(R (R u121 Z2964 121) u125 125),Z7677,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z649 u93 93),Z4929,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u84 Z1422 84),Z5645,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2310,Z6890,Z2310,Z2310⟩,Z3323⟩,⟨⟨Z808,Z5045,Z808,Z808⟩,⟨Z1649,Z5789,Z1649,Z1649⟩,⟨(R u57 Z2518 57),Z7073,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z885 u20 20),(R Z5269 u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5826,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2596,Z7176,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z315 7),Z3881,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1103,Z5403,Z1103,Z1103⟩,⟨(R (R u102 Z1972 102) u110 110),Z6270,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u127 Z2853 127),Z7438,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R Z514 u12 12),Z4464,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1270 121),(R Z5560 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2151,(R Z6747 u68 68),Z2151,Z2151⟩,⟨(R u121 Z3060 121),Z7784,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z705,(R Z4967 u93 93),Z705,Z705⟩,⟨(R (R Z1470 u30 30) u61 61),Z5683,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2412,Z6934,Z2412,Z2412⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3694,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,Z5305,Z917,Z917⟩,⟨(R u99 Z1794 99),Z5854,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u52 Z2668 52),Z7242,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u7 Z336 7),Z4232,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),Z5445,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6430,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u52 Z2884 52),(R Z7525 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u76 Z578 76),Z4592,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1337,Z5591,Z1337,Z1337⟩,⟨(R u99 Z2233 99),(R Z6775 u68 68),(R u99 Z2233 99),(R u99 Z2233 99)⟩,(R u127 Z3245 127)⟩,⟨⟨(R u71 Z745 71),Z4995,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1574,Z5703,Z1574,Z1574⟩,⟨(R u127 Z2441 127),(R Z6992 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3447⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3783,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z998 84),Z5347,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1833,(R Z5986 u68 68),Z1833,Z1833⟩,⟨(R (R Z2741 u54 54) u61 61),Z7321,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z387,(R Z4316 u93 93),Z387,Z387⟩,⟨(R u71 Z1171 71),Z5481,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u102 Z2058 102),(R Z6538 u28 28),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u57 Z2946 57),Z7637,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z611,Z4664,Z611,Z611⟩,⟨Z1378,Z5626,Z1378,Z1378⟩,⟨(R Z2268 u12 12),(R Z6859 u68 68),(R Z2268 u12 12),(R Z2268 u12 12)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u76 Z791 76),Z5030,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5771 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2490,Z7055,Z2490,Z2490⟩,Z3519⟩⟩,⟨⟨⟨(R Z271 u38 38),Z3829,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1056,(R Z5379 u106 106),Z1056,Z1056⟩,⟨(R u102 Z1899 102),(R Z6062 u28 28),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u126 Z2809 126),(R Z7353 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z459,(R Z4392 u93 93),Z459,Z459⟩,⟨Z1217,(R Z5518 u93 93),Z1217,Z1217⟩,⟨(R u57 Z2086 57),Z6686,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3018,Z7707,Z3018,Z3018⟩⟩,⟨⟨Z653,Z4934,Z653,Z653⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5664 u106 106),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2336,Z6895,Z2336,Z2336⟩,Z3339⟩,⟨⟨(R u1 Z823 1),Z5054,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1655,Z5794,Z1655,Z1655⟩,⟨(R u121 Z2535 121),Z7094,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3617,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z892 84),(R Z5274 u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1726,Z5835,Z1726,Z1726⟩,⟨Z2611,Z7196,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z320 71),Z4076,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1114,Z5409,Z1114,Z1114⟩,⟨Z1977,Z6338,Z1977,Z1977⟩,⟨Z2858,(R Z7450 u28 28),Z2858,Z2858⟩⟩,⟨⟨Z519,Z4504,Z519,Z519⟩,⟨(R Z1282 u93 93),(R Z5567 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2196,(R Z6752 u68 68),Z2196,Z2196⟩,⟨(R Z3118 u116 116),Z7833,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4973 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1541 126),Z5688,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2428,Z6953,Z2428,Z2428⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3724,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z942 u20 20),Z5320,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u99 Z1803 99),Z5860,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u52 Z2674 52),Z7259,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u7 Z340 7),Z4255,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),Z5449,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6450,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7554,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z585 76),Z4624,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1341,Z5596,Z1341,Z1341⟩,⟨Z2243,(R Z6801 u68 68),Z2243,Z2243⟩,(R u127 Z3255 127)⟩,⟨⟨(R u71 Z751 71),Z5000,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1584,(R Z5755 u106 106),Z1584,Z1584⟩,⟨Z2449,Z7005,Z2449,Z2449⟩,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3801,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5355,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u52 Z1837 52),(R Z6006 u68 68),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2758,Z7328,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z415 65),Z4340,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1177,Z5486,Z1177,Z1177⟩,⟨(R u102 Z2067 102),(R Z6566 u28 28),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u121 Z2952 121),(R Z7646 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z623,Z4684,Z623,Z623⟩,⟨Z1386,Z5633,Z1386,Z1386⟩,⟨(R u76 Z2277 76),(R Z6873 u68 68),(R u76 Z2277 76),(R u76 Z2277 76)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u76 Z797 76),Z5036,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1635,(R Z5776 u106 106),Z1635,Z1635⟩,⟨(R Z2502 u110 110),Z7059,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3527⟩⟩,⟨⟨⟨(R u102 Z288 102),Z3837,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1073 u93 93),Z5387,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u102 Z1905 102),Z6086,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u126 Z2816 126),Z7366,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4403 u93 93),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1222,(R Z5526 u93 93),Z1222,Z1222⟩,⟨(R u57 Z2097 57),(R Z6715 u68 68),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3032 57),Z7723,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z663,Z4945,Z663,Z663⟩,⟨(R u76 Z1432 76),(R Z5668 u106 106),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6900,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3353⟩,⟨⟨(R u65 Z843 65),Z5205,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,Z5800,Z1659,Z1659⟩,⟨(R u121 Z2544 121),Z7122,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32502 ok32502)
