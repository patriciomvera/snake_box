import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s31055 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260721) (lf 90117) (lf 90117)) (node (lf 87046201075363972919787536) (lf 128651921014870) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 855787295844221082) (lf 1080963973643943990) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101313232) (lf 1044916486805815308) (lf 15101313232) (lf 15101313232))) (node (node (lf 7379382255801213173892) (lf 3539307) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12416508069) (lf 810731501582188568) (lf 12416508069) (lf 12416508069)) (node (lf 15235342531) (lf 9150566950839874437184) (lf 15235342531) (lf 15235342531)) (node (lf 15638257865) (lf 6125039690877872898070) (lf 15638257865) (lf 15638257865))) (node (node (lf 14026940553) (lf 837764092583575563) (lf 14026940553) (lf 14026940553)) (node (lf 1433647) (lf 8633886968994110799916) (lf 1433647) (lf 1433647)) (node (lf 14698504387) (lf 9150666044325327929434) (lf 14698504387) (lf 14698504387)) (node (lf 202317723713584) (lf 855785095276511268) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 101715094462601) (lf 1026920777309929483) (lf 101715094462601) (lf 101715094462601)) (node (lf 1387137825643986964) (lf 8264979113515059462196) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5839151123) (lf 7305631303900850290696) (lf 5839151123) (lf 5839151123)) (lf 3318163))) (node (node (node (lf 1204359) (lf 3506491) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 1026943869403299936) (lf 1335331) (lf 1335331)) (node (lf 35738356211759) (lf 8043645209526441345082) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504007331) (lf 7010501415318493364236) (lf 15504007331) (lf 15504007331))) (node (node (lf 1187981) (lf 3408249) (lf 1187981) (lf 1187981)) (node (lf 15637815433) (lf 837753099346460696) (lf 15637815433) (lf 15637815433)) (node (lf 1876165) (lf 1117002666804428872) (lf 1876165) (lf 1876165)) (node (lf 1630363545428901930) (lf 891813891356016662) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14161207443) (lf 1026915282369413164) (lf 14161207443) (lf 14161207443)) (node (lf 12819226795) (lf 8633913990591875072044) (lf 12819226795) (lf 12819226795)) (node (lf 129756332376204) (lf 9150666050922397696102) (lf 129756332376204) (lf 129756332376204)) (node (lf 974899) (lf 1044931881982099498) (lf 974899) (lf 974899))) (node (node (lf 14698143899) (lf 1035930175722176523) (lf 14698143899) (lf 14698143899)) (node (lf 11437512780695877238806) (lf 8855337974269622157364) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232641372183) (lf 1044926382142177288) (lf 52232641372183) (lf 52232641372183)) (lf 3293453))) (node (node (node (lf 2483200005) (lf 3227975) (lf 2483200005) (lf 2483200005)) (node (lf 29140078338053) (lf 1080989264223535204) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819292319) (lf 8412697184591615311930) (lf 12819292319) (lf 12819292319)) (node (lf 56631493189671) (lf 1044931879968833548) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1187979) (lf 774702708119928856) (lf 1187979) (lf 1187979)) (node (lf 129204227498147) (lf 8486403077401597247512) (lf 129204227498147) (lf 129204227498147)) (node (lf 1035941177349128326) (lf 9150639012831959007304) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177957) (lf 6494019610548032061466) (lf 16175177957) (lf 16175177957))) (node (node (lf 1237015) (lf 900818890580885556) (lf 1237015) (lf 1237015)) (node (lf 12953460911) (lf 9150485875051465343020) (lf 12953460911) (lf 12953460911)) (node (lf 14966989007) (lf 5903624711100845686792) (lf 14966989007) (lf 14966989007)) (node (lf 7986798647) (lf 891820490707484740) (lf 7986798647) (lf 7986798647))) (node (node (lf 87971266199692) (lf 1026926277485690944) (lf 87971266199692) (lf 87971266199692)) (node (lf 9076653868811560468630) (lf 8486511179185817124916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909840411) (lf 891813890416492552) (lf 52232909840411) (lf 52232909840411)) (lf 3326231))) (node (node (node (lf 581639) (lf 3318163) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 6641602569237720039448) (lf 1368103) (lf 1368103)) (node (lf 869299194305118384) (lf 8265042170506912530496) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 135805726941351) (lf 7305658332095684329492) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1140957193) (lf 1008889888743620632) (lf 1140957193) (lf 1140957193)) (node (lf 1351106279510458404) (lf 8634085116382599184408) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 128107132035269) (lf 1117019159478976598) (lf 128107132035269) (lf 128107132035269)) (node (lf 132507192090855) (lf 127555698163744) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 819742003734659206) (lf 1053941275965161483) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3959857203) (lf 8634085127377715462188) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573321) (lf 7010438362724686807048) (lf 123709085573321) (lf 123709085573321)) (node (lf 1941693) (lf 1044949475913236548) (lf 1941693) (lf 1941693))) (node (node (lf 10805829787) (lf 1008916277022687304) (lf 10805829787) (lf 10805829787)) (node (lf 16711688377) (lf 7379562420672666271798) (lf 16711688377) (lf 16711688377)) (node (lf 15101321435) (lf 8191291192222633558024) (lf 15101321435) (lf 15101321435)) (lf 3227943)))) (node (node (node (node (lf 155659) (lf 3424565) (lf 155659) (lf 155659)) (node (lf 123705863954585) (lf 136348502523990) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953559227) (lf 8855419040162426601526) (lf 12953559227) (lf 12953559227)) (node (lf 15101198496) (lf 6493929530858903093260) (lf 15101198496) (lf 15101198496))) (node (node (lf 352267) (lf 3375473) (lf 352267) (lf 352267)) (node (lf 11879637129) (lf 8486313005409049673752) (lf 11879637129) (lf 11879637129)) (node (lf 1459205866317692932) (lf 8486529200181396406336) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 136904835899593) (lf 7305631311597431685142) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7674638256168252833928) (lf 900814488306286603) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449485359) (lf 7379517379178834346028) (lf 7449485359) (lf 7449485359)) (node (lf 14027415749) (lf 9150612004428334268512) (lf 14027415749) (lf 14027415749)) (node (lf 132507192074449) (lf 1044943976207532068) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6789122479188201341064) (lf 1116992772206690358) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103915996881045) (lf 8043645206227906461748) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698569875) (lf 6493992579054663139336) (lf 14698569875) (lf 14698569875)) (lf 3514795))) (node (node (node (lf 1335435) (lf 3326271) (lf 1335435) (lf 1335435)) (node (lf 11476967587) (lf 1053965467167572064) (lf 11476967587) (lf 11476967587)) (node (lf 11732412989545260630046) (lf 900822185827434554) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 195719848542276) (lf 8781388846397831544844) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 11610988677) (lf 3539321) (lf 11610988677) (lf 11610988677)) (node (lf 1044931881714614408) (lf 8486340027006813945880) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 56630151028807) (lf 8855419050058031251528) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407411962059) (lf 7305793441184017317910) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1243006692703223812) (lf 1053936877918584843) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16040583343) (lf 8043645201829859950636) (lf 16040583343) (lf 16040583343)) (node (lf 5436465227) (lf 5682227753418909384712) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 1044943976610185258) (lf 2023651) (lf 2023651))) (node (node (lf 120409073868947) (lf 1116994970222805003) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015777091751) (lf 1026919677798563892) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120885321) (lf 7231889363602151653384) (lf 8120885321) (lf 8120885321)) (lf 3260687))) (node (node (node (lf 10000343173) (lf 3162443) (lf 10000343173) (lf 10000343173)) (node (lf 11611185315) (lf 1053968763756265483) (lf 11611185315) (lf 11611185315)) (node (lf 175926223028272) (lf 8486511182484352008250) (lf 175926223028272) (lf 175926223028272)) (node (lf 13208400238163494748198) (lf 7305766414088694906892) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1695889) (lf 819738704125280280) (lf 1695889) (lf 1695889)) (node (lf 129205167055019) (lf 981868287690981400) (lf 129205167055019) (lf 129205167055019)) (node (lf 40136939708425) (lf 1035947767908483158) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676909) (lf 7674611231267590848538) (lf 15906676909) (lf 15906676909))) (node (node (lf 47832447000599) (lf 98961818288139) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879686289) (lf 1035922479141011500) (lf 11879686289) (lf 11879686289)) (node (lf 16040714443) (lf 828743704423596040) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 999907981276201030) (lf 16712130743) (lf 16712130743))) (node (node (lf 103364831641740) (lf 1053947873035026443) (lf 103364831641740) (lf 103364831641740)) (node (lf 136901614297269) (lf 8634103146174271488052) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610245001371) (lf 127555697967112) (lf 122610245001371) (lf 122610245001371)) (lf 3244315))) (node (node (node (lf 1630343) (lf 3391845) (lf 1630343) (lf 1630343)) (node (lf 10846928735012479320070) (lf 7379472332187444281368) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 869298094524989600) (lf 9150485886046581620800) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 9076870068535266394278) (lf 127555698065428) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2214731785) (lf 1035911486239457304) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292645) (lf 8855464059666025971736) (lf 97318390292645) (lf 97318390292645)) (node (lf 936859236700815496) (lf 8412724223781565628506) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175194343) (lf 6272640672762163413028) (lf 16175194343) (lf 16175194343))) (node (node (lf 1677910037) (lf 1116991671687872523) (lf 1677910037) (lf 1677910037)) (node (lf 12148170915) (lf 8855464070661142249516) (lf 12148170915) (lf 12148170915)) (node (lf 14027399313) (lf 8191029983444245594120) (lf 14027399313) (lf 14027399313)) (node (lf 16577716415) (lf 1071984267951456326) (lf 16577716415) (lf 16577716415))) (node (node (lf 10671579287) (lf 1053952273028038728) (lf 10671579287) (lf 10671579287)) (node (lf 34638576050203) (lf 900819986804178998) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070879) (lf 5903624713299868942348) (lf 14967070879) (lf 14967070879)) (lf 3162411)))) (node (node (node (node (lf 548883) (lf 3359031) (lf 548883) (lf 548883)) (node (lf 15100813465) (lf 1026940568519524363) (lf 15100813465) (lf 15100813465)) (node (lf 12953559221) (lf 8855446061760190873654) (lf 12953559221) (lf 12953559221)) (node (lf 7181492323) (lf 6493947545257412608012) (lf 7181492323) (lf 7181492323))) (node (node (lf 1400971) (lf 3482023) (lf 1400971) (lf 1400971)) (node (lf 12416589989) (lf 6863008534118911098904) (lf 12416589989) (lf 12416589989)) (node (lf 1614019) (lf 9150620994035402981440) (lf 1614019) (lf 1614019)) (node (lf 16712081641) (lf 828752501456273430) (lf 16712081641) (lf 16712081641))) (node (node (lf 5570207763) (lf 94567328825388) (lf 5570207763) (lf 5570207763)) (node (lf 4228243495) (lf 8486322023603420708908) (lf 4228243495) (lf 4228243495)) (node (lf 13624713357) (lf 9150639026026098540640) (lf 13624713357) (lf 13624713357)) (node (lf 132507057660081) (lf 891813892429758502) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 828750302635278472) (lf 900822189384204346) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 846776247694688404) (lf 8633941016587685855284) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14094467220) (lf 7453223270889304653832) (lf 14094467220) (lf 14094467220)) (lf 3211529))) (node (node (node (lf 1597603) (lf 3440961) (lf 1597603) (lf 1597603)) (node (lf 12013854883) (lf 1117015861950873696) (lf 12013854883) (lf 12013854883)) (node (lf 12953575599) (lf 8486403096093294919738) (lf 12953575599) (lf 12953575599)) (node (lf 195719848296484) (lf 7010528436916257636364) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 385041) (lf 3383707) (lf 385041) (lf 385041)) (node (lf 1400875) (lf 7379562404179991855128) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 8634085142770878251080) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1071986469458690218) (lf 6272613645666841002010) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 12147925139) (lf 1116987274648551468) (lf 12147925139) (lf 12147925139)) (node (lf 62126769446957) (lf 8633941012189639344172) (lf 62126769446957) (lf 62126769446957)) (node (lf 5302214727) (lf 6493884492663606050824) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 891813893100847152) (lf 1859763) (lf 1859763))) (node (node (lf 12684894363) (lf 105562176667712) (lf 12684894363) (lf 12684894363)) (node (lf 105015642841255) (lf 1116991671688151092) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510157849) (lf 7010555456314998652936) (lf 6510157849) (lf 6510157849)) (lf 3195157))) (node (node (node (lf 11074117765) (lf 3178833) (lf 11074117765) (lf 11074117765)) (node (lf 12148121765) (lf 1117019160485757030) (lf 12148121765) (lf 12148121765)) (node (lf 106115691421881) (lf 8855464078357723643962) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407277777095) (lf 8191246158425383026700) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1302663) (lf 864774700399067160) (lf 1302663) (lf 1302663)) (node (lf 8633913991695816810634) (lf 1053925882802651160) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436416069) (lf 1026943867054456918) (lf 5436416069) (lf 5436416069)) (node (lf 62129856929839) (lf 127555698114586) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 84023517546408279848181766) (lf 1008905279020367879) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 132503030833297) (lf 8265123224305089069100) (lf 132503030833297) (lf 132503030833297)) (node (lf 1712209) (lf 8191020976244990836744) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 130857454469230) (lf 2039929) (lf 2039929))) (node (node (lf 4228128799) (lf 1116998268757737479) (lf 4228128799) (lf 4228128799)) (node (lf 12416639129) (lf 9150639001836842729524) (lf 12416639129) (lf 12416639129)) (node (lf 122060489179290) (lf 7674728314962298044424) (lf 122060489179290) (lf 122060489179290)) (lf 3178785))) (node (node (node (lf 9740205138888510980100) (lf 3359079) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282290339) (lf 8412490000317058220056) (lf 12282290339) (lf 12282290339)) (node (lf 5570601027) (lf 1035933474257289280) (lf 5570601027) (lf 5570601027)) (node (lf 9076870067985174806694) (lf 1044943975133790228) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436088337) (lf 1080947480969019403) (lf 5436088337) (lf 5436088337)) (node (lf 103915460010125) (lf 9150638986443679940632) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044949476249731208) (lf 8486529214475047567450) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040943823) (lf 7010528450110397169700) (lf 16040943823) (lf 16040943823))) (node (node (lf 18143619751945) (lf 864791193073483830) (lf 18143619751945) (lf 18143619751945)) (node (lf 12282388627) (lf 9150638997438796218412) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353737) (lf 828747002958528520) (lf 132506252353737) (lf 132506252353737)) (lf 16510599358)) (node (node (lf 14966579351) (lf 1117002668079775816) (lf 14966579351) (lf 14966579351)) (node (lf 1414162721943142426) (lf 8486403093894271664182) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510338129) (lf 6493920523659648335884) (lf 6510338129) (lf 6510338129)) (lf 3375405)))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 1138821) (lf 1138821)) (node (lf 123705863905425) (lf 1117012562409111559) (lf 123705863905425) (lf 123705863905425)) (node (lf 1548469) (lf 9150620988537844842550) (lf 1548469) (lf 1548469)) (node (lf 15369789635) (lf 6272613637970259607564) (lf 15369789635) (lf 15369789635))) (node (node (lf 1206973497100812292) (lf 3424627) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 15637880997) (lf 8633895965198249279512) (lf 15637880997) (lf 15637880997)) (node (lf 15369576645) (lf 1008916274136924232) (lf 15369576645) (lf 15369576645)) (node (lf 1925227) (lf 6494019608349008805910) (lf 1925227) (lf 1925227))) (node (node (lf 10403094675) (lf 1008900880973791243) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 8043618180232095678508) (lf 11879702695) (lf 11879702695)) (node (lf 15906513037) (lf 8855491123045232099428) (lf 15906513037) (lf 15906513037)) (node (lf 1085498367919390896) (lf 7674737338654227218470) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10404224882845061103626) (lf 1008908580441292858) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 34638307581975) (lf 8265042163909842763828) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839151127) (lf 828753600028393480) (lf 5839151127) (lf 5839151127)) (lf 3326217))) (node (node (node (lf 2483101701) (lf 3227973) (lf 2483101701) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 1053967666190827620) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819325111) (lf 1026922976333447226) (lf 12819325111) (lf 12819325111)) (node (lf 1062977070778040484) (lf 1044928581433901068) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 385031) (lf 109960223064075) (lf 385031) (lf 385031)) (node (lf 90068884478223274941366282) (lf 900803494129762328) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 927851487757353094) (lf 9150611991234194735176) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16175177963) (lf 6493992588950267789338) (lf 16175177963) (lf 16175177963))) (node (node (lf 12147957909) (lf 837768490630152203) (lf 12147957909) (lf 12147957909)) (node (lf 11216124835161333678096) (lf 8265042159511796252716) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7449731143) (lf 7453115184498247565320) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 7674737344151785357360) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805747853) (lf 1008911878707740736) (lf 10805747853) (lf 10805747853)) (node (lf 9076653869361651925158) (lf 8634058110177997701172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 7674638242969750470664) (lf 1794139) (lf 1794139)) (lf 3211543))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 15369412773) (lf 1117021358502264843) (lf 15369412773) (lf 15369412773)) (node (lf 106115691323553) (lf 9150639005135377612858) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143526599) (lf 7305586274501646270484) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695903) (lf 83571944112152) (lf 1695903) (lf 1695903)) (node (lf 26941055131685) (lf 8855419023669752184856) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614661) (lf 1117015860944044118) (lf 114912455614661) (lf 114912455614661)) (node (lf 110620845065368920025317422) (lf 7305658338692754096160) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 6715326495144419672198) (lf 1026919677798285323) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132504104607889) (lf 8855419034664868462636) (lf 132504104607889) (lf 132504104607889)) (node (lf 12396716465226540187664) (lf 6051207670890045292552) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 136905708339384) (lf 7674737355146901635140) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 6375596059) (lf 109960223178824) (lf 6375596059) (lf 6375596059)) (node (lf 12416622745) (lf 8264979114614571089974) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 7674737322161552801800) (lf 1826911) (lf 1826911)) (lf 3178789))) (node (node (node (lf 10268844169) (lf 3359083) (lf 10268844169) (lf 10268844169)) (node (lf 15503646887) (lf 6715425574329711493144) (lf 15503646887) (lf 15503646887)) (node (lf 14161584323) (lf 8412697187890150195264) (lf 14161584323) (lf 14161584323)) (node (lf 136905372803303) (lf 7010456384819777716246) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11879456909) (lf 810742499986800684) (lf 11879456909) (lf 11879456909)) (node (lf 8707655931444491223180) (lf 8043591158634331406380) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12175328519692063694858) (lf 8855473103149164445786) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 8855513644349823500462) (lf 828759099465662500) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10330320810210796666888) (lf 100061329932299) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1482805) (lf 8264961099116549947444) (lf 1482805) (lf 1482805)) (node (lf 8855446076609906933904) (lf 6493974564656153624584) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3187075)) (node (node (lf 53330676293657) (lf 125353386082390) (lf 53330676293657) (lf 53330676293657)) (node (lf 105015911276715) (lf 981884780365398070) (lf 105015911276715) (lf 105015911276715)) (node (lf 794657) (lf 7305577262904345001996) (lf 794657) (lf 794657)) (lf 3522861))))) (node (node (node (node (node (lf 155653) (lf 3309873) (lf 155653) (lf 155653)) (node (lf 10805829785) (lf 128652189450326) (lf 10805829785) (lf 10805829785)) (node (lf 855787295844155546) (lf 1116992771199778870) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123709957996704) (lf 8781316788803793485836) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 11208532105) (lf 8043591147639215128600) (lf 11208532105) (lf 11208532105)) (node (lf 14161633475) (lf 8412724209487914467392) (lf 14161633475) (lf 14161633475)) (node (lf 136905372803301) (lf 6493974572352735019030) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11879587985) (lf 864785690750451723) (lf 11879587985) (lf 11879587985)) (node (lf 3288719403) (lf 8855247897879028072492) (lf 3288719403) (lf 3288719403)) (node (lf 15772246211) (lf 8486529217773582450784) (lf 15772246211) (lf 15772246211)) (node (lf 1657386792661942320) (lf 127555698196516) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 88520954912905) (lf 1053942375476805643) (lf 88520954912905) (lf 88520954912905)) (node (lf 169328347742228) (lf 9150422829054728552500) (lf 169328347742228) (lf 169328347742228)) (node (lf 1794259) (lf 7674566185375712411656) (lf 1794259) (lf 1794259)) (lf 3326211))) (node (node (node (lf 1335431) (lf 3522875) (lf 1335431) (lf 1335431)) (node (lf 2617548835) (lf 1026943867054456843) (lf 2617548835) (lf 2617548835)) (node (lf 35738356211743) (lf 8265006138411358617658) (lf 35738356211743) (lf 35738356211743)) (node (lf 15772442819) (lf 7305649320498383061004) (lf 15772442819) (lf 15772442819))) (node (node (lf 11611021453) (lf 3424633) (lf 11611021453) (lf 11611021453)) (node (lf 15637880969) (lf 8043618169236979400728) (lf 15637880969) (lf 15637880969)) (node (lf 1613957) (lf 8412697192288196706376) (lf 1613957) (lf 1613957)) (node (lf 1630361895557480490) (lf 909828289865531414) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 12013756563) (lf 1035922479140667403) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 9150422824656682041388) (lf 16040452267) (lf 16040452267)) (node (lf 129755929673868) (lf 9150666053121420951658) (lf 129755929673868) (lf 129755929673868)) (node (lf 811059) (lf 127555698245674) (lf 811059) (lf 811059))) (node (node (lf 12550627475) (lf 1053944574500093963) (lf 12550627475) (lf 12550627475)) (node (lf 105015777091763) (lf 9150485879449511854132) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510272585) (lf 8781397851398063046664) (lf 6510272585) (lf 6510272585)) (lf 3162383))) (node (node (node (lf 4630683653) (lf 3260743) (lf 4630683653) (lf 4630683653)) (node (lf 55528894341157) (lf 1117018060974129252) (lf 55528894341157) (lf 55528894341157)) (node (lf 7084410014100092207262) (lf 8855419042361449857082) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 61029808136231) (lf 855785093665898508) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187975) (lf 810731499300257799) (lf 1187975) (lf 1187975)) (node (lf 129205167038635) (lf 8633977029991542095896) (lf 129205167038635) (lf 129205167038635)) (node (lf 1646665) (lf 9150666034429723279432) (lf 1646665) (lf 1646665)) (node (lf 1974509) (lf 828755800259641370) (lf 1974509) (lf 1974509))) (node (node (lf 30238247673875) (lf 900818886352863243) (lf 30238247673875) (lf 30238247673875)) (node (lf 16174686383) (lf 981879282807259180) (lf 16174686383) (lf 16174686383)) (node (lf 16040730831) (lf 6051198663690790535176) (lf 16040730831) (lf 16040730831)) (node (lf 7986667575) (lf 936856486981271620) (lf 7986667575) (lf 7986667575))) (node (node (lf 103364831690900) (lf 1035933476472012864) (lf 103364831690900) (lf 103364831690900)) (node (lf 106115288719541) (lf 8634085131775761973300) (lf 106115288719541) (lf 106115288719541)) (node (lf 12765570287405265141786) (lf 909828288926007304) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3490073))) (node (node (node (lf 1122439) (lf 3342687) (lf 1122439) (lf 1122439)) (node (lf 30239724199971) (lf 6715389545532692463640) (lf 30239724199971) (lf 30239724199971)) (node (lf 869299194305118368) (lf 8412616123096857378880) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 131407143297191) (lf 7453250299084138692628) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214731789) (lf 1026904286984699928) (lf 2214731789) (lf 2214731789)) (node (lf 1351106279510458380) (lf 9150593950447406153752) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 128106595131529) (lf 1080992560946430038) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175194347) (lf 7305793446681575456800) (lf 16175194347) (lf 16175194347))) (node (node (lf 1253401) (lf 1053941278180196404) (lf 1253401) (lf 1253401)) (node (lf 3959873587) (lf 9150593961442522431532) (lf 3959873587) (lf 3959873587)) (node (lf 132505178595529) (lf 7231799291609604079624) (lf 132505178595529) (lf 132505178595529)) (node (lf 1933500) (lf 1044946177512521798) (lf 1933500) (lf 1933500))) (node (node (lf 10805829783) (lf 1026930675263766600) (lf 10805829783) (lf 10805829783)) (node (lf 16711622809) (lf 864791189785149494) (lf 16711622809) (lf 16711622809)) (node (lf 15101321423) (lf 1044949471886704648) (lf 15101321423) (lf 15101321423)) (lf 3260711)))) (node (node (node (node (lf 286731) (lf 3473717) (lf 286731) (lf 286731)) (node (lf 123708011454623) (lf 1008926169741606919) (lf 123708011454623) (lf 123708011454623)) (node (lf 12685107381) (lf 9150566945342316298294) (lf 12685107381) (lf 12685107381)) (node (lf 1859683) (lf 7305586270103599759372) (lf 1859683) (lf 1859683))) (node (node (lf 614411) (lf 3408241) (lf 614411) (lf 614411)) (node (lf 12416508041) (lf 8633886957998994522136) (lf 12416508041) (lf 12416508041)) (node (lf 13490495683) (lf 8634103152771341254720) (lf 13490495683) (lf 13490495683)) (node (lf 16712016101) (lf 6125057705276382412822) (lf 16712016101) (lf 16712016101))) (node (node (lf 1204243) (lf 900814492802809900) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 819749695953223724) (lf 3154468903) (lf 3154468903)) (node (lf 15906513099) (lf 8634112177562782056544) (lf 15906513099) (lf 15906513099)) (node (lf 132507192074417) (lf 6494019617145101828134) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 720660063086346376) (lf 864793387331960843) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 846777897163571364) (lf 8265006135112823734324) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14161584277) (lf 828752500516749320) (lf 14161584277) (lf 14161584277)) (lf 3547567))) (node (node (node (lf 1597579) (lf 3350935) (lf 1597579) (lf 1597579)) (node (lf 12013838499) (lf 1053965467436007520) (lf 12013838499) (lf 12013838499)) (node (lf 106115691405495) (lf 8043681238323460374586) (lf 106115691405495) (lf 106115691405495)) (node (lf 195719848542244) (lf 6272640659568023879692) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1417357) (lf 3187075) (lf 1417357) (lf 1417357)) (node (lf 1044936279761125512) (lf 8633913979596758794264) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 56630687899719) (lf 9150566955237920948296) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411962027) (lf 7674737329858134196246) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10268876947) (lf 1053936880133685292) (lf 10268876947) (lf 10268876947)) (node (lf 8781505959783715651750) (lf 8265006130714777223212) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465223) (lf 5903588682303826657288) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 8781541985277836836906) (lf 2023635) (lf 2023635))) (node (node (lf 8043618172539877081226) (lf 1116994971498381370) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015777091735) (lf 1035926877187522612) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839069209) (lf 7305676339897124077576) (lf 5839069209) (lf 5839069209)) (lf 3293455))) (node (node (node (lf 11074084997) (lf 3195211) (lf 11074084997) (lf 11074084997)) (node (lf 12148056227) (lf 1053968765970890854) (lf 12148056227) (lf 12148056227)) (node (lf 175926223028256) (lf 8855446063959214129210) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407277777123) (lf 7305793435686459179020) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1302667) (lf 837753102634795032) (lf 1302667) (lf 1302667)) (node (lf 129205167022243) (lf 1008889885857857560) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436416071) (lf 1053962166686400598) (lf 5436416071) (lf 5436416071)) (node (lf 1941677) (lf 8191120065332397817882) (lf 1941677) (lf 1941677))) (node (node (lf 47832446984211) (lf 98965375336500) (lf 47832446984211) (lf 47832446984211)) (node (lf 16174686381) (lf 1053936877918928940) (lf 16174686381) (lf 16174686381)) (node (lf 14966972615) (lf 7231790284410349322248) (lf 14966972615) (lf 14966972615)) (node (lf 2023655) (lf 127556637884486) (lf 2023655) (lf 2023655))) (node (node (lf 1302559) (lf 1053947875249963072) (lf 1302559) (lf 1302559)) (node (lf 12953526455) (lf 9150611980239078457396) (lf 12953526455) (lf 12953526455)) (node (lf 120410684874907) (lf 7305766411889671651336) (lf 120410684874907) (lf 120410684874907)) (lf 3277083))) (node (node (node (lf 1122313) (lf 3424613) (lf 1122313) (lf 1122313)) (node (lf 10847144907794593103878) (lf 774702704563159064) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1597507) (lf 981890277923536960) (lf 1597507) (lf 1597507)) (node (lf 8781695141208057757862) (lf 7305793440084505690132) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3288473609) (lf 1053925884748972056) (lf 3288473609) (lf 3288473609)) (node (lf 103915460059301) (lf 9150611964845915668504) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560226109437932765320) (lf 8634085152666482901082) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175194319) (lf 828753601907441700) (lf 16175194319) (lf 16175194319))) (node (node (lf 18143619768329) (lf 1116991672963498036) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170899) (lf 9150611975841031946284) (lf 12148170899) (lf 12148170899)) (node (lf 16175079633) (lf 1044917586049024008) (lf 16175079633) (lf 16175079633)) (lf 16040845503)) (node (node (lf 12819095707) (lf 1080973870792310856) (lf 12819095707) (lf 12819095707)) (node (lf 1414164371814629418) (lf 8043681236124437119030) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1008928926708908190) (lf 6051198665889813790732) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3195179)))) (node (node (node (node (lf 548899) (lf 3408183) (lf 548899) (lf 548899)) (node (lf 12953329809) (lf 1026940571136852058) (lf 12953329809) (lf 12953329809)) (node (lf 12953559213) (lf 9150593966940080570422) (lf 12953559213) (lf 12953559213)) (node (lf 7181459523) (lf 7305604284502109274124) (lf 7181459523) (lf 7181459523))) (node (node (lf 1663115) (lf 3539313) (lf 1663115) (lf 1663115)) (node (lf 11879620745) (lf 7379517368183718068248) (lf 11879620745) (lf 11879620745)) (node (lf 15369543875) (lf 9150639008433912496192) (lf 15369543875) (lf 15369543875)) (node (lf 16175145161) (lf 7305649325995941199894) (lf 16175145161) (lf 16175145161))) (node (node (lf 1812127763) (lf 981879282806915083) (lf 1812127763) (lf 1812127763)) (node (lf 7449468967) (lf 9150404810258172526636) (lf 7449468967) (lf 7449468967)) (node (lf 15906463885) (lf 9150666047623862812768) (lf 15906463885) (lf 15906463885)) (node (lf 132506789224625) (lf 127555698212902) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 828750302635262088) (lf 102260353220619) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 846777897163456660) (lf 9150449850652492824628) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14094467220) (lf 7674584199774221926408) (lf 14094467220) (lf 14094467220)) (lf 3227913))) (node (node (node (lf 7158066364012550996100) (lf 3473729) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235080355) (lf 1117015862219309152) (lf 15235080355) (lf 15235080355)) (node (lf 12953575583) (lf 8855337977568157040698) (lf 12953575583) (lf 12953575583)) (node (lf 128108474425509) (lf 7305676342096147333132) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 647185) (lf 94567060045835) (lf 647185) (lf 647185)) (node (lf 58826892337187) (lf 8043645190834743672856) (lf 58826892337187) (lf 58826892337187)) (node (lf 98531217821735768159698950) (lf 8855446071655795523656) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071986469458493610) (lf 7010483408616565243930) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 12147957909) (lf 1116987273641295883) (lf 12147957909) (lf 12147957909)) (node (lf 62126769446929) (lf 9150449846254446313516) (lf 62126769446929) (lf 62126769446929)) (node (lf 6375989323) (lf 828739306377019400) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 127555698294832) (lf 1728691) (lf 1728691))) (node (node (lf 10403094669) (lf 105558888153099) (lf 10403094669) (lf 10403094669)) (node (lf 105015642742935) (lf 8265123228703135580212) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120967193) (lf 7231916385199915925512) (lf 8120967193) (lf 8120967193)) (lf 3227925))) (node (node (node (lf 13221601413) (lf 3244369) (lf 13221601413) (lf 13221601413)) (node (lf 11611185285) (lf 1117019160754192486) (lf 11611185285) (lf 11611185285)) (node (lf 106115691421857) (lf 9150611983537613340730) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407277777063) (lf 1044943974596919308) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1433735) (lf 864774695634010123) (lf 1433735) (lf 1433735)) (node (lf 8633913990596238000266) (lf 1080947480969527320) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535120437257) (lf 1035951066443415638) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856897103) (lf 7453340374375221149722) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 84023517546408279781031942) (lf 1008905281637974068) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953460881) (lf 8412697176895033917484) (lf 12953460881) (lf 12953460881)) (node (lf 62128917192777) (lf 1044916486537379848) (lf 62128917192777) (lf 62128917192777)) (node (lf 25233924214) (lf 7305793463174249873470) (lf 25233924214) (lf 25233924214))) (node (node (lf 6375612447) (lf 1116998269764829248) (lf 6375612447) (lf 6375612447)) (node (lf 16711622839) (lf 9150666023434607001652) (lf 16711622839) (lf 16711622839)) (node (lf 120410617757850) (lf 8191237149027105013768) (lf 120410617757850) (lf 120410617757850)) (lf 3211553))) (node (node (node (lf 9740205143287027277830) (lf 3408231) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15503515811) (lf 8486276976612030644248) (lf 15503515811) (lf 15503515811)) (node (lf 5033746499) (lf 1053947873035206720) (lf 5033746499) (lf 5033746499)) (node (lf 132506789404901) (lf 5903651740395191353366) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5436219409) (lf 1116976278524854279) (lf 5436219409) (lf 5436219409)) (node (lf 130303739076749) (lf 9150666008041444212760) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 8634103167064992415834) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 7305676355290286866468) (lf 16040943791) (lf 16040943791))) (node (node (lf 2214797333) (lf 864791188308672523) (lf 2214797333) (lf 2214797333)) (node (lf 12550824099) (lf 9150666019036560490540) (lf 12550824099) (lf 12550824099)) (node (lf 123709085524113) (lf 7305604282303086018568) (lf 123709085524113) (lf 123709085524113)) (lf 15973728446)) (node (node (lf 14966841503) (lf 119855827861590) (lf 14966841503) (lf 14966841503)) (node (lf 11584834533905444192282) (lf 8633977046484216512566) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6510338081) (lf 828743704692031500) (lf 6510338081) (lf 6510338081)) (lf 3391789)))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 1204357) (lf 1204357)) (node (lf 123708011454617) (lf 1117012563415990362) (lf 123708011454617) (lf 123708011454617)) (node (lf 1548461) (lf 9150639002936354357302) (lf 1548461) (lf 1548461)) (node (lf 15369789603) (lf 7305631306099873546252) (lf 15369789603) (lf 15369789603))) (node (node (lf 9887652990688889487364) (lf 3539315) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15637717129) (lf 9150404799263056248856) (lf 15637717129) (lf 15637717129)) (node (lf 13490495621) (lf 1026930672914841672) (lf 13490495621) (lf 13490495621)) (node (lf 61030076604459) (lf 7453250300183650320406) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14161191059) (lf 1008900883859898412) (lf 14161191059) (lf 14161191059)) (node (lf 12819243183) (lf 8264979109117012951084) (lf 12819243183) (lf 12819243183)) (node (lf 15906414733) (lf 9150639028225121796196) (lf 15906414733) (lf 15906414733)) (node (lf 1085498367650955440) (lf 1044943976341749798) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10404368998033136959498) (lf 1026922976333217799) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 65424633159703) (lf 8412616116499787612212) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376054855) (lf 7231871349203642138632) (lf 6376054855) (lf 6376054855)) (lf 3178765))) (node (node (node (lf 4630585349) (lf 3342661) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 1053967664244621323) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 1035930175722405946) (lf 12819325103) (lf 12819325103)) (node (lf 1062975421309026468) (lf 7010555458514021908492) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 647199) (lf 123154362793995) (lf 647199) (lf 647199)) (node (lf 90068884532267569981440010) (lf 8043681219631762702360) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8486430125394151096454) (lf 8855473093253559795784) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726117) (lf 7305649328194964455450) (lf 15906726117) (lf 15906726117))) (node (node (lf 12147925125) (lf 864790093561856052) (lf 12147925125) (lf 12147925125)) (node (lf 11879702701) (lf 8412616112101741101100) (lf 11879702701) (lf 11879702701)) (node (lf 7449862223) (lf 7674476113383164837896) (lf 7449862223) (lf 7449862223)) (node (lf 8121147479) (lf 1044943977012838448) (lf 8121147479) (lf 8121147479))) (node (node (lf 12684894357) (lf 1008911876090232843) (lf 12684894357) (lf 12684894357)) (node (lf 9076653869361651925142) (lf 8855419039062914973748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6107586635) (lf 1044931879700398088) (lf 6107586635) (lf 6107586635)) (lf 3227927))) (node (node (node (lf 73735) (lf 3391835) (lf 73735) (lf 73735)) (node (lf 15369281669) (lf 1117021359777448042) (lf 15369281669) (lf 15369281669)) (node (lf 106115557171377) (lf 9150666026733141884986) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143526567) (lf 7453178241490100633620) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695919) (lf 83572212547608) (lf 1695919) (lf 1695919)) (node (lf 26941055131661) (lf 9150566928849641881624) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595147973) (lf 1035953265466703958) (lf 128106595147973) (lf 128106595147973)) (node (lf 13503521126143666798638) (lf 7453250305681208459296) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 711652314142883974) (lf 1026919680415924276) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8855301943827497320592) (lf 9150566939844758159404) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14027448521) (lf 6124994647185017716744) (lf 14027448521) (lf 14027448521)) (node (lf 16712122552) (lf 8191246189211708604484) (lf 16712122552) (lf 16712122552))) (node (node (lf 4228112407) (lf 109960491614280) (lf 4228112407) (lf 4228112407)) (node (lf 16711622837) (lf 8412553067204515938358) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034775) (lf 8191246156226359771144) (lf 53332690034775) (lf 53332690034775)) (lf 3326245))) (node (node (node (lf 110511187435657) (lf 3391851) (lf 110511187435657) (lf 110511187435657)) (node (lf 100617059360931) (lf 6862999526919656341528) (lf 100617059360931) (lf 100617059360931)) (node (lf 15235326147) (lf 8486484164185122619456) (lf 15235326147) (lf 15235326147)) (node (lf 132506789404873) (lf 7305604289999667413014) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14026940557) (lf 810742494416699403) (lf 14026940557) (lf 14026940557)) (node (lf 8707709976289488486540) (lf 8264952087519248678956) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 99740291233317385788735498) (lf 9150621008329054142554) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 7010555471708161441828) (lf 1974385) (lf 1974385))) (node (node (lf 101715094462613) (lf 981884783653765174) (lf 101715094462613) (lf 101715094462613)) (node (lf 29140480991253) (lf 9150404814656219037748) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 828750301493461000) (lf 1728595) (lf 1728595)) (lf 3195139)) (node (node (lf 10625612834976808763408) (lf 125351037157387) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 105015911276699) (lf 1008906378532274230) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510223393) (lf 7453151215494289850380) (lf 6510223393) (lf 6510223393)) (lf 3178801))))) (node (node (node (node (node (lf 286725) (lf 3375413) (lf 286725) (lf 286725)) (node (lf 12953329823) (lf 131950455947350) (lf 12953329823) (lf 12953329823)) (node (lf 846779546229620890) (lf 8412697182392592056374) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101313184) (lf 6051207673089068548108) (lf 15101313184) (lf 15101313184))) (node (node (lf 106507) (lf 3309935) (lf 106507) (lf 106507)) (node (lf 15637733541) (lf 8264952076524132401176) (lf 15637733541) (lf 15637733541)) (node (lf 15235375299) (lf 8634085138372831739968) (lf 15235375299) (lf 15235375299)) (node (lf 132506789388489) (lf 828750302432985110) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14027071633) (lf 900814488306286599) (lf 14027071633) (lf 14027071633)) (node (lf 3288719399) (lf 9150395803058917769260) (lf 3288719399) (lf 3288719399)) (node (lf 15772377291) (lf 8634103170363527299168) (lf 15772377291) (lf 15772377291)) (node (lf 1657386792661942320) (lf 7305793448880598712356) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 101715631349909) (lf 1053942377691824182) (lf 101715631349909) (lf 101715631349909)) (node (lf 103916265447573) (lf 7379562419573154644020) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728707) (lf 1044923083607244808) (lf 1728707) (lf 1728707)) (lf 3449251))) (node (node (node (lf 1597575) (lf 3244351) (lf 1597575) (lf 1597575)) (node (lf 2885984291) (lf 1026943869671735392) (lf 2885984291) (lf 2885984291)) (node (lf 34638576148527) (lf 8412580091001303466042) (lf 34638576148527) (lf 34638576148527)) (node (lf 15772442787) (lf 7453223273088327909388) (lf 15772442787) (lf 15772442787))) (node (node (lf 11610988677) (lf 3449251) (lf 11610988677) (lf 11610988677)) (node (lf 828759099600830600) (lf 8264979098121896673304) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15369543813) (lf 8486484168583169130568) (lf 15369543813) (lf 15369543813)) (node (lf 131407546245323) (lf 999900282413105174) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14161240211) (lf 1035922481624170540) (lf 14161240211) (lf 14161240211)) (node (lf 12819226791) (lf 7379562415175108132908) (lf 12819226791) (lf 12819226791)) (node (lf 129756332327052) (lf 5460866824533992112136) (lf 129756332327052) (lf 129756332327052)) (node (lf 679987) (lf 7305766430581369323562) (lf 679987) (lf 679987))) (node (node (lf 14698111123) (lf 1080966172666970123) (lf 14698111123) (lf 14698111123)) (node (lf 101717107957927) (lf 981883680853770292) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120967255) (lf 6494019600652427411464) (lf 8120967255) (lf 8120967255)) (lf 3211535))) (node (node (node (lf 4630814725) (lf 3293511) (lf 4630814725) (lf 4630814725)) (node (lf 55528894275589) (lf 1117018059967332363) (lf 55528894275589) (lf 55528894275589)) (node (lf 1581121) (lf 9150566947541339553850) (lf 1581121) (lf 1581121)) (node (lf 13208400242012121219142) (lf 909828289194442764) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1302673) (lf 810731499300257803) (lf 1302673) (lf 1302673)) (node (lf 102816082649251) (lf 8855337958876459368472) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535120453701) (lf 1008926169741606998) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175177901) (lf 7010528444612839030810) (lf 16175177901) (lf 16175177901))) (node (node (lf 30238650343447) (lf 900818890849321012) (lf 30238650343447) (lf 30238650343447)) (node (lf 132504104607919) (lf 1008900880974135340) (lf 132504104607919) (lf 132504104607919)) (node (lf 13893198023) (lf 6124985639985762959368) (lf 13893198023) (lf 13893198023)) (node (lf 2040055) (lf 127556503666756) (lf 2040055) (lf 2040055))) (node (node (lf 103364831690892) (lf 1035933474257109003) (lf 103364831690892) (lf 103364831690892)) (node (lf 12416639157) (lf 8855446060660679245876) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066955) (lf 936849886690279432) (lf 122610245066955) (lf 122610245066955)) (lf 3162395))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (node (lf 56628540137507) (lf 6862963498122637312024) (lf 56628540137507) (lf 56628540137507)) (node (lf 869299194305052832) (lf 8486403099391829803072) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 135805189808295) (lf 7305703368091958116372) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288473613) (lf 1026904284635267083) (lf 3288473613) (lf 3288473613)) (node (lf 1351104630041640972) (lf 8486529178191163850776) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 128107132035209) (lf 1117021358502264918) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507192090831) (lf 7674737335355692335136) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 18143619768341) (lf 1080962874132037643) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282405043) (lf 8486529189186280128556) (lf 12282405043) (lf 12282405043)) (node (lf 15101206729) (lf 7305586267904576503816) (lf 15101206729) (lf 15101206729)) (node (lf 16577847519) (lf 8191291226307494019142) (lf 16577847519) (lf 16577847519))) (node (node (lf 12819112095) (lf 1026930675532202056) (lf 12819112095) (lf 12819112095)) (node (lf 9150449853405433594008) (lf 8043645207327418089526) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15101321375) (lf 5534689831825006821388) (lf 15101321375) (lf 15101321375)) (lf 3309863)))) (node (node (node (node (lf 548875) (lf 3506485) (lf 548875) (lf 548875)) (node (lf 10805780625) (lf 1008926172358901850) (lf 10805780625) (lf 10805780625)) (node (lf 12685107373) (lf 8412724203990356328502) (lf 12685107373) (lf 12685107373)) (node (lf 6913040483) (lf 6051225687487578062860) (lf 6913040483) (lf 6913040483))) (node (node (lf 1155211) (lf 3441009) (lf 1155211) (lf 1155211)) (node (lf 15637880999) (lf 8855247886883911794712) (lf 15637880999) (lf 15637880999)) (node (lf 13490495683) (lf 8855464081656258527296) (lf 13490495683) (lf 13490495683)) (node (lf 15638241481) (lf 6272631657866327261206) (lf 15638241481) (lf 15638241481))) (node (node (lf 1543675923) (lf 94567060389932) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 8043600165833586163756) (lf 4228243499) (lf 4228243499)) (node (lf 14027415693) (lf 9150621011627589025888) (lf 14027415693) (lf 14027415693)) (node (lf 132507191877809) (lf 7305676356389798494246) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 828750302635278484) (lf 900822189115768890) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 846777897163571348) (lf 8412580087702768582708) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1720516) (lf 7231862342004387381256) (lf 1720516) (lf 1720516)) (lf 3383707))) (node (node (node (lf 1335443) (lf 3375425) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 1080987064931844192) (lf 15235063971) (lf 15235063971)) (node (lf 12953575611) (lf 8265042167208377647162) (lf 12953575611) (lf 12953575611)) (node (lf 1603336999258325028) (lf 7305658327697637818380) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 139275) (lf 3219847) (lf 139275) (lf 139275)) (node (lf 1044936280432230536) (lf 8855274908481676066840) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 98530627489893313900199942) (lf 8412724213885960978504) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411765419) (lf 8191246163922941165590) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12147925139) (lf 1080958476085461003) (lf 12147925139) (lf 12147925139)) (node (lf 1450033) (lf 8412580083304722071596) (lf 1450033) (lf 1450033)) (node (lf 6376005711) (lf 6051162634893771505672) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 7674755355251759988778) (lf 2023603) (lf 2023603))) (node (node (lf 10805797013) (lf 900825487650652224) (lf 10805797013) (lf 10805797013)) (node (lf 101717107859607) (lf 1053941275965440052) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120885273) (lf 7674611221371986198536) (lf 8120885273) (lf 8120885273)) (lf 3326223))) (node (node (node (lf 13221568645) (lf 3244363) (lf 13221568645) (lf 13221568645)) (node (lf 15369281699) (lf 1080990363466727526) (lf 15369281699) (lf 15369281699)) (node (lf 1441187619047604256) (lf 9150593969139103825978) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 128108608643271) (lf 7453376395475658784780) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1433739) (lf 837753097467133963) (lf 1433739) (lf 1433739)) (node (lf 6862972516324592599178) (lf 1026904284635775000) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535120453641) (lf 1080983764853276758) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 7453277323980437848090) (lf 1957999) (lf 1957999))) (node (node (lf 84022336846697872777953286) (lf 981883680853491719) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106114751766673) (lf 1080958476085805100) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714439) (lf 7305577260705321746440) (lf 16040714439) (lf 16040714439)) (node (lf 2023607) (lf 127557308973136) (lf 2023607) (lf 2023607))) (node (node (lf 2214846491) (lf 1080969472745799744) (lf 2214846491) (lf 2214846491)) (node (lf 106115288719513) (lf 9150620987438333214772) (lf 106115288719513) (lf 106115288719513)) (node (lf 122060489244874) (lf 7305793433487435923464) (lf 122060489244874) (lf 122060489244874)) (lf 3293467))) (node (node (node (lf 9739988966106397196292) (lf 3457381) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144912193109417990) (lf 8043555118842196099096) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 4765294659) (lf 1008911876090413120) (lf 4765294659) (lf 4765294659)) (node (lf 9076843046387410583718) (lf 7674737328758622568468) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5435957257) (lf 1053925885017407512) (lf 5435957257) (lf 5435957257)) (node (lf 95119232770189) (lf 8634112137980363456536) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044945627757707400) (lf 8855446081551400173658) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175194287) (lf 7305658340891777351716) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214797335) (lf 837769595309211702) (lf 2214797335) (lf 2214797335)) (node (lf 12550856883) (lf 8634112148975479734316) (lf 12550856883) (lf 12550856883)) (node (lf 15101206673) (lf 6272586614173472079880) (lf 15101206673) (lf 15101206673)) (lf 16510730462)) (node (node (lf 14966579355) (lf 1080973871060746312) (lf 14966579355) (lf 14966579355)) (node (lf 1414164371814629402) (lf 8265042165009354391606) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1843297) (lf 6124985642184786214924) (lf 1843297) (lf 1843297)) (lf 3244331)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 1053962168901124186) (lf 15100813457) (lf 15100813457)) (node (lf 1581245) (lf 8855464076158700388406) (lf 1581245) (lf 1581245)) (node (lf 15504023779) (lf 7453178237092054122508) (lf 15504023779) (lf 15504023779))) (node (node (lf 1155085) (lf 3359091) (lf 1155085) (lf 1155085)) (node (lf 15637815461) (lf 819738700836945944) (lf 15637815461) (lf 15637815461)) (node (lf 15369543875) (lf 9150666030031676768320) (lf 15369543875) (lf 15369543875)) (node (lf 16712016073) (lf 828753600967917590) (lf 16712016073) (lf 16712016073))) (node (node (lf 5570224147) (lf 981879286095626284) (lf 5570224147) (lf 5570224147)) (node (lf 7449600047) (lf 7379535393577343860780) (lf 7449600047) (lf 7449600047)) (node (lf 15906513093) (lf 8855473108646722584676) (lf 15906513093) (lf 15906513093)) (node (lf 1085498367919587536) (lf 7305793449980110340134) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1269787) (lf 981886982677020730) (lf 1269787) (lf 1269787)) (node (lf 1499191) (lf 900818887292551220) (lf 1499191) (lf 1499191)) (node (lf 1605780) (lf 6272640657369000624136) (lf 1605780) (lf 1605780)) (lf 3260681))) (node (node (node (lf 872488965) (lf 3522881) (lf 872488965) (lf 872488965)) (node (lf 12013887651) (lf 1035953267681312868) (lf 12013887651) (lf 12013887651)) (node (lf 105015911309487) (lf 9150485882748046737466) (lf 105015911309487) (lf 105015911309487)) (node (lf 128108474179749) (lf 7453250294686092181516) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 253963) (lf 98965106622475) (lf 253963) (lf 253963)) (node (lf 58827831877675) (lf 8412580072309605793816) (lf 58827831877675) (lf 58827831877675)) (node (lf 127007083520195) (lf 9150593976835685220424) (lf 127007083520195) (lf 127007083520195)) (node (lf 1062978719843958954) (lf 7453205266386399789082) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1253525) (lf 1116987274916986924) (lf 1253525) (lf 1253525)) (node (lf 11215908654132681342992) (lf 900814489246040108) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449731147) (lf 7231754255613330292744) (lf 7449731147) (lf 7449731147)) (node (lf 135255098540210) (lf 7305793455477668479024) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 12684845205) (lf 105562445103168) (lf 12684845205) (lf 12684845205)) (node (lf 135801968320663) (lf 8412697181293080428596) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120770585) (lf 7305703361494888349704) (lf 8120770585) (lf 8120770585)) (lf 3277077))) (node (node (node (lf 11074183301) (lf 3342673) (lf 11074183301) (lf 11074183301)) (node (lf 15369347237) (lf 1080992560946429963) (lf 15369347237) (lf 15369347237)) (node (lf 106115691389105) (lf 8634112156672061128762) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805324288199) (lf 5903633724897170210836) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1695879) (lf 900803497418096664) (lf 1695879) (lf 1695879)) (node (lf 8633913991695749628042) (lf 1116976278525362200) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 4899512329) (lf 1053965465221333078) (lf 4899512329) (lf 4899512329)) (node (lf 62129856897071) (lf 1044943975536443418) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 100615582834835) (lf 1008905279020367883) (lf 100615582834835) (lf 100615582834835)) (node (lf 16174817457) (lf 8486484153190006341676) (lf 16174817457) (lf 16174817457)) (node (lf 62127843385361) (lf 8781316786604770230280) (lf 62127843385361) (lf 62127843385361)) (node (lf 136905775456441) (lf 1044943977952362558) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2080595991) (lf 1116998268757737483) (lf 2080595991) (lf 2080595991)) (node (lf 136901614297241) (lf 7084387493895012302902) (lf 136901614297241) (lf 136901614297241)) (node (lf 999919527894007962) (lf 1044942874816839688) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244321))) (node (node (node (lf 110511187370117) (lf 3424615) (lf 110511187370117) (lf 110511187370117)) (node (lf 12282355879) (lf 8855211858086892765208) (lf 12282355879) (lf 12282355879)) (node (lf 13356277955) (lf 1116998268757917760) (lf 13356277955) (lf 13356277955)) (node (lf 128108608659657) (lf 6272586621870053474326) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 9731940489) (lf 1116976279532273688) (lf 9731940489) (lf 9731940489)) (node (lf 6936768500368374268044) (lf 7379508371979579588652) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12175256455500754599946) (lf 8855464095949909688410) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911055) (lf 7453250307880231714852) (lf 16040911055) (lf 16040911055))) (node (node (lf 1677893641) (lf 900819990092513334) (lf 1677893641) (lf 1677893641)) (node (lf 12550824083) (lf 7379517383576880857140) (lf 12550824083) (lf 12550824083)) (node (lf 132505178546321) (lf 6051252706886319079432) (lf 132505178546321) (lf 132505178546321)) (lf 135255903944894)) (node (node (lf 1318945) (lf 119856096297046) (lf 1318945) (lf 1318945)) (node (lf 105016045559979) (lf 8855337975369133785142) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332689952801) (lf 7010429357724455305228) (lf 53332689952801) (lf 53332689952801)) (lf 3440941)))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 1335429) (lf 1335429)) (node (lf 123708011454609) (lf 1117012563684425818) (lf 123708011454609) (lf 123708011454609)) (node (lf 1564735) (lf 9150666024534118629430) (lf 1564735) (lf 1564735)) (node (lf 15772475619) (lf 6272631652368769122316) (lf 15772475619) (lf 15772475619))) (node (node (lf 9731940485) (lf 3252619) (lf 9731940485) (lf 9731940485)) (node (lf 12416589961) (lf 7084387477402337886232) (lf 12416589961) (lf 12416589961)) (node (lf 15369576645) (lf 1053952271081717832) (lf 15369576645) (lf 15369576645)) (node (lf 1630363545429098570) (lf 828759098526138390) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10403111059) (lf 1026915282100977708) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 8412553061706957799468) (lf 16040468655) (lf 16040468655)) (node (lf 129756332376260) (lf 9150666049822886068324) (lf 129756332376260) (lf 129756332376260)) (node (lf 1085497268139327664) (lf 8781541983078813581350) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 85232590957989897410068490) (lf 1026922976333217803) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11437512784544503578662) (lf 8486403092794760036404) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376054807) (lf 7305658325498614562824) (lf 6376054807) (lf 6376054807)) (lf 3195149))) (node (node (node (lf 1409392645) (lf 3162439) (lf 1409392645) (lf 1409392645)) (node (lf 29140078338083) (lf 1080989263955099748) (lf 29140078338083) (lf 29140078338083)) (node (lf 12819325087) (lf 1080966172667199546) (lf 12819325087) (lf 12819325087)) (node (lf 1062977070777794724) (lf 7305703363693911605260) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 647215) (lf 774702707851493400) (lf 647215) (lf 647215)) (node (lf 102816082665643) (lf 8265042148516679974936) (lf 102816082665643) (lf 102816082665643)) (node (lf 1035937878814244998) (lf 9150620998433449492552) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941739) (lf 7453223280784909303834) (lf 1941739) (lf 1941739))) (node (node (lf 1220741) (lf 864790088797028363) (lf 1220741) (lf 1220741)) (node (lf 106114751783085) (lf 8486403088396713525292) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027448523) (lf 8781280757807751200776) (lf 14027448523) (lf 14027448523)) (node (lf 8121147447) (lf 891817192172601406) (lf 8121147447) (lf 8121147447))) (node (node (lf 12684894349) (lf 1026926277217255488) (lf 12684894349) (lf 12684894349)) (node (lf 9076626847213796245654) (lf 9150566944242804670516) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6107586587) (lf 855785093397463048) (lf 6107586587) (lf 6107586587)) (lf 3277079))) (node (node (node (lf 188423) (lf 3490139) (lf 188423) (lf 188423)) (node (lf 125905692565637) (lf 1117024658043895920) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115557171361) (lf 900825484362317888) (lf 106115557171361) (lf 106115557171361)) (node (lf 127008828350631) (lf 828750302298767380) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7600842271574581133446) (lf 981868290979348504) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 24741897609229) (lf 8412724187497681911832) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035271) (lf 1117018059967332438) (lf 128107132035271) (lf 128107132035271)) (node (lf 13503521126143398363182) (lf 7305703374689027883040) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 819738705199775878) (lf 1035926877187244043) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1466419) (lf 8412724198492798189612) (lf 1466419) (lf 1466419)) (node (lf 15101206735) (lf 6493929528659879837704) (lf 15101206735) (lf 15101206735)) (node (lf 136905708339384) (lf 1044943978355015748) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 6375596055) (lf 981894679258415176) (lf 6375596055) (lf 6375596055)) (node (lf 136901614280857) (lf 8855274924974350483510) (lf 136901614280857) (lf 136901614280857)) (node (lf 12913153249393488019486) (lf 1044943974328483848) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3162407))) (node (node (node (lf 13490069641) (lf 3441003) (lf 13490069641) (lf 13490069641)) (node (lf 127005875298467) (lf 7084360455804573614104) (lf 127005875298467) (lf 127005875298467)) (node (lf 13624729795) (lf 8634058116775067467840) (lf 13624729795) (lf 13624729795)) (node (lf 16175145191) (lf 7453178242589612261398) (lf 16175145191) (lf 16175145191))) (node (node (lf 10805715081) (lf 819749699241558060) (lf 10805715081) (lf 10805715081)) (node (lf 8707709974640019669132) (lf 8412526040109193527340) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698537163) (lf 8855491117547673960538) (lf 14698537163) (lf 14698537163)) (node (lf 62129856716849) (lf 7305703376888051138596) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88520954929289) (lf 1008906381149601846) (lf 88520954929289) (lf 88520954929289)) (node (lf 169328347856932) (lf 7084387492795500675124) (lf 169328347856932) (lf 169328347856932)) (node (lf 6107619411) (lf 7010483398720960593928) (lf 6107619411) (lf 6107619411)) (lf 3227907)) (node (node (lf 10625756950164884619280) (lf 126452897726550) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 105015911211163) (lf 1035927976699150390) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510223393) (lf 7674512144379207122956) (lf 6510223393) (lf 6510223393)) (lf 3211569))))) (node (node (node (node (node (lf 548869) (lf 3391797) (lf 548869) (lf 548869)) (node (lf 15100813471) (lf 131950724382806) (lf 15100813471) (lf 15100813471)) (node (lf 855786745484361882) (lf 8634058111277509328950) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709957996704) (lf 6272568601973985820684) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 221195) (lf 3342703) (lf 221195) (lf 221195)) (node (lf 12416589991) (lf 8412526029114077249560) (lf 12416589991) (lf 12416589991)) (node (lf 1613893) (lf 9150593972437638709312) (lf 1613893) (lf 1613893)) (node (lf 16175145189) (lf 7010483406417541988374) (lf 16175145189) (lf 16175145189))) (node (node (lf 14027202705) (lf 900814492534374444) (lf 14027202705) (lf 14027202705)) (node (lf 4228259887) (lf 6863008545114027376684) (lf 4228259887) (lf 4228259887)) (node (lf 8634058124478159274122) (lf 8855464099248444571744) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 202317723467824) (lf 7674737337554715590692) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 101715094446217) (lf 1080963973643681803) (lf 101715094446217) (lf 101715094446217)) (node (lf 101716973625493) (lf 864790090273521716) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728659) (lf 6272631650169745866760) (lf 1728659) (lf 1728659)) (lf 3482023))) (node (node (node (lf 1204363) (lf 3309887) (lf 1204363) (lf 1204363)) (node (lf 2886000675) (lf 1035951068658057312) (lf 2886000675) (lf 2886000675)) (node (lf 11732417495893667069982) (lf 9150449853951027707962) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1876069) (lf 1044925282898968588) (lf 1876069) (lf 1876069))) (node (node (lf 1155205) (lf 3473785) (lf 1155205) (lf 1155205)) (node (lf 1044936280432230564) (lf 8412553050711841521688) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1630279) (lf 8634058121173113978952) (lf 1630279) (lf 1630279)) (node (lf 131407546245291) (lf 127555698081814) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1220629) (lf 1053936879865249836) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 864785692227010604) (lf 16040452263) (lf 16040452263)) (node (lf 1695823) (lf 5534653800828964536328) (lf 1695823) (lf 1695823)) (node (lf 1666396739890462770) (lf 7305793452179133595690) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14698373275) (lf 1116994971229945914) (lf 14698373275) (lf 14698373275)) (node (lf 101717107957911) (lf 1008905279020646452) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510272537) (lf 828755799051681800) (lf 6510272537) (lf 6510272537)) (lf 3244303))) (node (node (node (lf 9463472261) (lf 3342663) (lf 9463472261) (lf 9463472261)) (node (lf 10773132750418740527108) (lf 1117018061242564708) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 35738356162593) (lf 8412724206189379584058) (lf 35738356162593) (lf 35738356162593)) (node (lf 13208400242012121219110) (lf 127555697999884) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1433745) (lf 810731505138958360) (lf 1433745) (lf 1433745)) (node (lf 129204361715875) (lf 9150485864056349065240) (lf 129204361715875) (lf 129204361715875)) (node (lf 4899528773) (lf 1026940568519524438) (lf 4899528773) (lf 4899528773)) (node (lf 1941733) (lf 7453250302382673575962) (lf 1941733) (lf 1941733))) (node (node (lf 47830836387863) (lf 98965106901044) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953460909) (lf 1026915279752052780) (lf 12953460909) (lf 12953460909)) (node (lf 14966972619) (lf 6493920521460625080328) (lf 14966972619) (lf 14966972619)) (node (lf 16712130791) (lf 936857586492899398) (lf 16712130791) (lf 16712130791))) (node (node (lf 103364428988556) (lf 1053947874981527616) (lf 103364428988556) (lf 103364428988556)) (node (lf 101717107974297) (lf 9150593965840568942644) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610245066907) (lf 999900281473581064) (lf 122610245066907) (lf 122610245066907)) (lf 3195163))) (node (node (node (lf 1368199) (lf 3375461) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 7084324427007554584600) (lf 56628540203047) (lf 56628540203047)) (node (lf 869299194036617376) (lf 8633977051981774651456) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9076870068535266394310) (lf 891813891221798932) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5435957261) (lf 1026904287253135384) (lf 5435957261) (lf 5435957261)) (node (lf 1351106279510409228) (lf 8634103130781108699160) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1044949476249747652) (lf 1117024657037197398) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132507192090799) (lf 1044943975939096608) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 13745439023113) (lf 1116991672695062580) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550840499) (lf 8634103141776224976940) (lf 12550840499) (lf 12550840499)) (node (lf 16174948553) (lf 7674521149379438624776) (lf 16174948553) (lf 16174948553)) (node (lf 16577847487) (lf 1044949476047454278) (lf 16577847487) (lf 16577847487))) (node (node (lf 14966595743) (lf 1035937874518523976) (lf 14966595743) (lf 14966595743)) (node (lf 1531963) (lf 8265006136212335362102) (lf 1531963) (lf 1531963)) (node (lf 14967070927) (lf 5682263784414951669772) (lf 14967070927) (lf 14967070927)) (lf 3326247)))) (node (node (node (node (lf 286739) (lf 3522869) (lf 286739) (lf 286739)) (node (lf 12953329817) (lf 1026940568519524359) (lf 12953329817) (lf 12953329817)) (node (lf 1548475) (lf 8634085132875273601078) (lf 1548475) (lf 1548475)) (node (lf 7181475939) (lf 6272586616372495335436) (lf 7181475939) (lf 7181475939))) (node (node (lf 1269899) (lf 3457393) (lf 1269899) (lf 1269899)) (node (lf 15637733513) (lf 9150395792063801491480) (lf 15637733513) (lf 15637733513)) (node (lf 125907571876035) (lf 9150611986836148224064) (lf 125907571876035) (lf 125907571876035)) (node (lf 136905372803273) (lf 6493992586751244533782) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1812111379) (lf 94563771711499) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 8264961094718503436332) (lf 7449468971) (lf 7449468971)) (node (lf 15906463941) (lf 8855491120846208843872) (lf 15906463941) (lf 15906463941)) (node (lf 132507057856721) (lf 7305703377987562766374) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 828746454143238280) (lf 900822184887795723) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 828761849185206420) (lf 8486367063997741006900) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1720468) (lf 7305649318299359805448) (lf 1720468) (lf 1720468)) (lf 3178761))) (node (node (node (lf 1597587) (lf 3408193) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 1080987063388209163) (lf 11476983971) (lf 11476983971)) (node (lf 12953575607) (lf 8412616119798322495546) (lf 12953575607) (lf 12953575607)) (node (lf 1603336999258325028) (lf 828755799320117260) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 253969) (lf 3416479) (lf 253969) (lf 253969)) (node (lf 1044936280432214152) (lf 9150422813661565763608) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 98531217785703672605851654) (lf 8486511190180933402696) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071986469458690250) (lf 1044943975268007958) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1220755) (lf 1116987273641295879) (lf 1220755) (lf 1220755)) (node (lf 62126769446959) (lf 8486367059599694495788) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449747535) (lf 6272523563778688778248) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 1044946175633473578) (lf 1859795) (lf 1859795))) (node (node (lf 10805797005) (lf 900825487919087680) (lf 10805797005) (lf 10805797005)) (node (lf 135802102669463) (lf 1080962874132316212) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120967241) (lf 828759097586614280) (lf 8120967241) (lf 8120967241)) (lf 3178773))) (node (node (node (lf 10000375941) (lf 3342667) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565667) (lf 1080990361923141643) (lf 125905692565667) (lf 125905692565667)) (node (lf 175926222913568) (lf 8634103149472806371386) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805726957799) (lf 7674737324360576057356) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1695883) (lf 837753102903230488) (lf 1695883) (lf 1695883)) (node (lf 8633859947400709554314) (lf 1035911484024733720) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 4899528713) (lf 1117012562409111638) (lf 4899528713) (lf 4899528713)) (node (lf 62129856929895) (lf 909828290133966874) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 84023517438318590189256710) (lf 981883684142137396) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132504104607917) (lf 1116987273641639980) (lf 132504104607917) (lf 132504104607917)) (node (lf 16040845519) (lf 7674512142180183867400) (lf 16040845519) (lf 16040845519)) (node (lf 16577781943) (lf 127558248497246) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214846487) (lf 1080969471201902603) (lf 2214846487) (lf 2214846487)) (node (lf 136902151184567) (lf 8855491096656953032756) (lf 136902151184567) (lf 136902151184567)) (node (lf 122060489244826) (lf 7453367386077380771848) (lf 122060489244826) (lf 122060489244826)) (lf 3326235))) (node (node (node (lf 79791760533807327459983364) (lf 3539301) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811120685952352403462) (lf 8264916047727113371672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5033730115) (lf 1026926274868330560) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266164902) (lf 8191246162823429537812) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3288604689) (lf 1080947482513244184) (lf 3288604689) (lf 3288604689)) (node (lf 103915728511117) (lf 8855473066865280729112) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044949476249747592) (lf 9150593986731289870426) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943847) (lf 828755800930730020) (lf 16040943847) (lf 16040943847))) (node (node (lf 1677910025) (lf 837769590141796363) (lf 1677910025) (lf 1677910025)) (node (lf 12282388643) (lf 9150620983040286703660) (lf 12282388643) (lf 12282388643)) (node (lf 16174948497) (lf 6493947543058389352456) (lf 16174948497) (lf 16174948497)) (lf 16510730430)) (node (node (lf 12819095703) (lf 1117002667811340360) (lf 12819095703) (lf 12819095703)) (node (lf 1414164371814563866) (lf 8412616117599299239990) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510338081) (lf 6272559594774731063308) (lf 6510338081) (lf 6510338081)) (lf 3309867)))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 1106053) (lf 1106053)) (node (lf 15101075617) (lf 1080983766665396314) (lf 15101075617) (lf 15101075617)) (node (lf 12685058221) (lf 9150611981338590085174) (lf 12685058221) (lf 12685058221)) (node (lf 15772459235) (lf 7674539165976971395084) (lf 15772459235) (lf 15772459235))) (node (node (lf 9887652990688889487364) (lf 3391859) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12416491657) (lf 8264961083723387158552) (lf 12416491657) (lf 12416491657)) (node (lf 1646789) (lf 981894675970048072) (lf 1646789) (lf 1646789)) (node (lf 9150666052579048063176) (lf 7305658333195195957270) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10134659219) (lf 1008900883591462956) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 837764094462738476) (lf 11879702699) (lf 11879702699)) (node (lf 14027366541) (lf 9150621013826612281444) (lf 14027366541) (lf 14027366541)) (node (lf 1085498367919587504) (lf 7453376409769309945894) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 50031738740763) (lf 1008908580172857402) (lf 50031738740763) (lf 50031738740763)) (node (lf 30239992635415) (lf 8043681235024925491252) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839151175) (lf 6494001586253917896712) (lf 5839151175) (lf 5839151175)) (lf 3293449))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1409359877) (lf 1409359877)) (node (lf 15235113123) (lf 1035953265466703883) (lf 15235113123) (lf 15235113123)) (node (lf 105015911309471) (lf 1008908577555529786) (lf 105015911309471) (lf 105015911309471)) (node (lf 1062977070778040516) (lf 8191120057635816423436) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 385035) (lf 105562176487435) (lf 385035) (lf 385035)) (node (lf 90067113590792198824411146) (lf 9150449835259330035736) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 127007486189767) (lf 8855464086054305038408) (lf 127007486189767) (lf 127007486189767)) (node (lf 1071985919098699946) (lf 6272631660065350516762) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10268876933) (lf 819754091852234763) (lf 10268876933) (lf 10268876933)) (node (lf 11216124826914795126800) (lf 8043681230626878980140) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6375989319) (lf 7305541231908302716936) (lf 6375989319) (lf 6375989319)) (node (lf 2023543) (lf 7453376415266868084784) (lf 2023543) (lf 2023543))) (node (node (lf 12684845197) (lf 981890280943468608) (lf 12684845197) (lf 12684845197)) (node (lf 7010591510958326464662) (lf 8486484157588052852788) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549291054145536024) (lf 7453277314084833198088) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 3162391))) (node (node (node (lf 13221798021) (lf 3342681) (lf 13221798021) (lf 13221798021)) (node (lf 12148056197) (lf 1117021359509012586) (lf 12148056197) (lf 12148056197)) (node (lf 106115691389089) (lf 9150620990736868098106) (lf 106115691389089) (lf 106115691389089)) (node (lf 128108608413863) (lf 828744804740546580) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1433759) (lf 900803497686532120) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 8412697165899917639704) (lf 1417261) (lf 1417261)) (node (lf 5436416009) (lf 1080987063388209238) (lf 5436416009) (lf 5436416009)) (node (lf 13503521126143666995246) (lf 8191264180520473935898) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 100615985504407) (lf 1008905281906409524) (lf 100615985504407) (lf 100615985504407)) (node (lf 16174686353) (lf 8634058105779951190060) (lf 16174686353) (lf 16174686353)) (node (lf 12396644407632502259728) (lf 5903633718300100444168) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712122600) (lf 7453376426261984362564) (lf 16712122600) (lf 16712122600))) (node (node (lf 4228112411) (lf 1116998270033264704) (lf 4228112411) (lf 4228112411)) (node (lf 12953526453) (lf 7379535399074901999670) (lf 12953526453) (lf 12953526453)) (node (lf 794715) (lf 7453376393276635529224) (lf 794715) (lf 794715)) (lf 3277089))) (node (node (node (lf 13490004101) (lf 3457383) (lf 13490004101) (lf 13490004101)) (node (lf 15503581351) (lf 9150359763266782461976) (lf 15503581351) (lf 15503581351)) (node (lf 13624713411) (lf 8265123235300205346880) (lf 13624713411) (lf 13624713411)) (node (lf 15638257893) (lf 828747003898052630) (lf 15638257893) (lf 15638257893))) (node (node (lf 10805715085) (lf 1116976279800709144) (lf 10805715085) (lf 10805715085)) (node (lf 8707709976289488486564) (lf 810742496698466348) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12175328513094792527882) (lf 9150612001129799385178) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911023) (lf 1044928583044513828) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214797321) (lf 100064618528822) (lf 2214797321) (lf 2214797321)) (node (lf 6863008549520194945170) (lf 8043600170231632674868) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 132506252353681) (lf 6125039683181291503624) (lf 132506252353681) (lf 132506252353681)) (lf 3162371)) (node (node (lf 35736342700049) (lf 123154362794070) (lf 35736342700049) (lf 35736342700049)) (node (lf 105016045559963) (lf 9150485880549023481910) (lf 105016045559963) (lf 105016045559963)) (node (lf 794705) (lf 7231790286609372577804) (lf 794705) (lf 794705)) (lf 3457325)))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624741008) (lf 1026943867054456839) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738356244535) (lf 7379562422871689527354) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007363) (lf 828752500785184780) (lf 15504007363) (lf 15504007363))) (node (node (lf 11611021453) (lf 3375481) (lf 11611021453) (lf 11611021453)) (node (lf 15637881009) (lf 7379535382582227583000) (lf 15637881009) (lf 15637881009)) (node (lf 125907571875973) (lf 1080973869248593992) (lf 125907571875973) (lf 125907571875973)) (node (lf 1630363545429098538) (lf 7305703369191469744150) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 12013723795) (lf 1026915279751708683) (lf 12013723795) (lf 12013723795)) (node (lf 11745452199) (lf 8486340038001930223660) (lf 11745452199) (lf 11745452199)) (node (lf 114362766885004) (lf 9150639029324633423974) (lf 114362766885004) (lf 114362766885004)) (node (lf 974947) (lf 7010555475006696325162) (lf 974947) (lf 974947))) (node (node (lf 12550660251) (lf 1026922978950807610) (lf 12550660251) (lf 12550660251)) (node (lf 11437512784544503578646) (lf 8633977045384704884788) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5839052823) (lf 7674593206973476683784) (lf 5839052823) (lf 5839052823)) (lf 3244301))) (node (node (node (lf 2483134469) (lf 3211591) (lf 2483134469) (lf 2483134469)) (node (lf 55528894275619) (lf 1080989262411497483) (lf 55528894275619) (lf 55528894275619)) (node (lf 12819292335) (lf 1116994970223034426) (lf 12819292335) (lf 12819292335)) (node (lf 1892455) (lf 7674638245168773726220) (lf 1892455) (lf 1892455))) (node (node (lf 81605370723245044590002182) (lf 774702701744422923) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102815948431523) (lf 8412616101106624823320) (lf 102815948431523) (lf 102815948431523)) (node (lf 1035941177416278150) (lf 8855491107652069310536) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15906726061) (lf 6272640667264605274138) (lf 15906726061) (lf 15906726061))) (node (node (lf 1482901) (lf 864790093830291508) (lf 1482901) (lf 1482901)) (node (lf 132503030849709) (lf 8855337969871575646252) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027448519) (lf 5534689829625983565832) (lf 14027448519) (lf 14027448519)) (node (lf 7986798679) (lf 127556101013566) (lf 7986798679) (lf 7986798679))) (node (node (lf 12684796045) (lf 1026926274868150283) (lf 12684796045) (lf 12684796045)) (node (lf 9076653869361651826838) (lf 8412724202890844700724) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6107521051) (lf 882806691161735176) (lf 6107521051) (lf 6107521051)) (lf 3293463))) (node (node (node (lf 319495) (lf 3277151) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 1117024657037197323) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115288670369) (lf 8043681241621995257920) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805726941383) (lf 7305631310497920057364) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187857) (lf 1008889888475185176) (lf 1187857) (lf 1187857)) (node (lf 26941055082509) (lf 8486511163792654336024) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147913) (lf 1080990361923141718) (lf 128106595147913) (lf 128106595147913)) (node (lf 13503516619794991923246) (lf 891813892027105312) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 819742003801809030) (lf 1053941277911760948) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 3691421747) (lf 8486511174787770613804) (lf 3691421747) (lf 3691421747)) (node (lf 16174948559) (lf 828744803935240200) (lf 16174948559) (lf 16174948559)) (node (lf 16712007864) (lf 8781541999571487998020) (lf 16712007864) (lf 16712007864))) (node (node (lf 6375858207) (lf 1008916276754251848) (lf 6375858207) (lf 6375858207)) (node (lf 12953526425) (lf 9150422830154240180278) (lf 12953526425) (lf 12953526425)) (node (lf 12913148743045081579550) (lf 8781541966586139164680) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3211559))) (node (node (node (lf 13490135177) (lf 3457387) (lf 13490135177) (lf 13490135177)) (node (lf 8486322024707295297670) (lf 7379508360984463310872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14161600707) (lf 8855419045659984740416) (lf 14161600707) (lf 14161600707)) (node (lf 16712016103) (lf 6051252714582900473878) (lf 16712016103) (lf 16712016103))) (node (node (lf 11879456905) (lf 819749693805658123) (lf 11879456905) (lf 11879456905)) (node (lf 8707709976289488437388) (lf 8486313016404165951532) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15772278987) (lf 9150639022727563657306) (lf 15772278987) (lf 15772278987)) (node (lf 202317723713616) (lf 1044931881579446308) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 101715631349911) (lf 1008906381418037302) (lf 101715631349911) (lf 101715631349911)) (node (lf 169328347856916) (lf 7379535397975390371892) (lf 169328347856916) (lf 169328347856916)) (node (lf 5839151171) (lf 7231844327605877866504) (lf 5839151171) (lf 5839151171)) (lf 3260675)) (node (node (lf 10625756967207516225552) (lf 126453166162006) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 855787295844221098) (lf 1053942375477067830) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123710025113761) (lf 8191020978444014092300) (lf 123710025113761) (lf 123710025113761)) (lf 3244337))))))
set_option maxRecDepth 524288 in
private def p31055 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d8c36383d704bd42be03281e302fa0562856c6cb05ed1ff618380ef088e0cd23f5c7fd0fd542ae20985729f2317fc7c844c180d21302413c6e30ee51f9643088268f9b1f343f2484f9056213a854c5670a391f1645587c4a14f04340b2814ca14b023c0f6909ca147078c06e504d8cfa1c5a7bed04d05751ea60488f7c84d7017c13540bf8f5202fa831c05f20c5428602f8399203d41e600a9079012d427e083853f01b94276083909b8a82037283cd0790f3d42661a080dca12f0d0c06e47b591061ed284ac44703f5424e0449046a12320f43c7508f912620dc41a844e907f1f1c41f508d87a20ee2810c645112e21ca3d2c473017e40843d2508b811a024c2905089a0c2080280fd01f017d3fd61858ff4a10f041c843484b915a212a843c091062e03723d1c05b017e1e8c455878f00e200147fc435186a20372810c8ad109613d2420c0bf2042053a3d3c0bf0f461e9c455889d0f1e210403780070959420605f87a30f4e22ac44e878f1082420425645078126141a842c0670632037283ec1d7010e41f2841c6fd0ab142060038070a0ff0e64804507d82260e64823409b806a026a83dc52900b611cc26684ae8f031e0404b4fff9ffe02fa3d6c7ad017d41e644e877ca0ef02fc3d188ab0f1e01c283ac05b02d6053a839c7a3017d3fe67fc826a912f22bc44b8726a0df016c83750718f261ffa039c05b00e541be01c806ca0db05ac0748305201140a62238338a013016c81488610fca09a40078005201140a602d87970f7e40a280fd01f04d9418e08981d501120fa41cc819920c61eec3e4500f802a02fc807877a8fdf21843f7506b81b615e241cc89d1071211e41588468f9b21843e647818f0202fa834c7a5017d40461f480bf202206627c4c0bf0aae3e243d15067863a1c52832c7930f3d418e089814c856f022415b481b915e206a830c7bb0fa91e863f788610f41417e10d86089f9f228c418485b915e216a40ccfcf1031228e45288a28f571eac05f505d86c20dfa82dc4490f1b1e3440c5059842e119282bc56b0e3141561b0837ca0a70d841f688191162227c3a950518a860372827c06503de0eac0ac504d817e403c3f547e991561fa23f0c89d0fc1412e3ea8793913a1e4a81cc05f207141260b581faa08f017405f902102a541163fd8338a08722c440c504188ee149281fc37d207b3f943a9503b8fd61ff419b41838092060a81cc03700d93f9e7f387528f3b22b43ce4fef9fde0cda800c7272002219a81bc4870b1940b6044805f044e40b415c87df206b22b43f5501fa03e1f8280dc05f20591f7605f80990f031e8c455879a8ef31f743f287790f021e3c422901aa0671e9c05f501ba03601c2818c89d108140be3f28861108940b6113826aa05711cc2d084b2a05301b4001814ca04f025c19a879d0ffb22b43fe50258126408e29e80dca03b407405f47bb913a1eea810c7bb203f22743d3501d8f523e6c0a648038f02200a80dc007095d406624986368f6f22ac3db501780ba00e4074816b1fdb01b405f8fed0f1d1f2e44187caa00b40143ee501583aa0532809c8ab0fb91f1e45687c6907b22ac41e50118f8e403e45687a4a01b1f440fe4fff9ffe1eaa805c0bf1fda1f423dec7bd11061f8a804c14d00da401e3db900591561e3a801c8ad0f61400645888949fef02447fb4f9581263e527ffc2691ffb1e043f24ffb842e181a43dc8af10f53fe63f280bf0f021eaa7fbc32105a106ae04781aa9feb089c13441ab823a06aa7f9c68d0c6d3fc619a8fef817e1fec7f6c8ab0f45223e1e987588f0f1e1c4474feb894218da7e3c08f0355205e374876e8f171e2c40b42339f8e2062118c23104661cd27d9c4151f653fa605085249f7b3ef440c4fe786fe3f964508807915e201a7f1c5831fb51e164518785106211227f0c32d08913f7e20c87629fbb160c2c74fdb892e16327ecc12706fd3f5e093858e9fab1a543ae4fd3845600ca3c6c78d10593f2e20781331f953f460fc844a9f9f1e34416844a9f9b112c1cf882d102322c44084fcb86ce0f741c64fc9826a163a7e1c40b1f853f1e45888049f870f647e14fc586be0dfa7e1c3671f8304e41c64fbf82920e7a44cc8990e4d1f0e3a2876e8f131e243e14859916221627dec8b1113d3eee34787569f73085c30448098802100c1b982ce86b32294404434586b20d1406e4fb7814208540e24fb5846e0c8c1674fb3842602840e24fb186420b320fbc33303ee113a7d7c31f059d3eb635e85050a393eae2008405012208a419082ce85d708a417582cc9f5310b42004fa78126151423e85069f4b1f7445587fa9f4710342024fa188261d8a7cfc4cb1bb912e603484b88307018c07e818301013e764218f9b91061ef232ac4bb0c9a195439a4f99819e0354019422b845608b439a4f9780d2151425c4f958a8e141a7c9c54f01b93e462a08f8f83ce17aa7c6c7450eb53e2e2ff85410af13e2645588509f0f1d143a5869689b314fc03484d908ea12ea7c2c6cb1f07106c3b14f81882a1d8a7bfc6a71efb0c8c1684f7b845e0b327bcc7530c563dde4508869915e21a22b9c6cb0ec515862b0857301b93dd62c2858700653dce19887069ee30d8c20f83ea9edf08bc18f827e9edb3db42d285a918c13db662e85af18d92fb65f68be90b5e2fea5f6c5a50b522fb27b5c33105c1) (ReplayFast.packedGroup 6 0x21c443351a187b60e323afc3e10ebd467e2c6872f0c6d467635c8762a33711f425d51998e5616328cbc62910ca21f28cac6c10e39464e345863ca323203c1be518f892e16528c6c7230c51462e1b38404a313160c2c951878942164a8c2c4a10b29460e24c8594a30310443b1517f834e45f628285d2a2f708443015179894218ea8bbc81d06b241727d1c2c31f4545d628285cca2e7069c2e75171893214928b7c5830b1945b62438628a2d704f42c951698c36186401951678b0617321a8c08b01121a8219fc33f06a145968ae8606a2c71bb437580dd22ba15dc30351618dda03728afcfcf0895457610a820701b9456e2b58600a2b304fc1c8515786620b8a8aac57d0b85454e3659151881a1d8a89fc40f0ec5293e3fc82e49493037451bc56d042a181a4e2c4a10b19268620e844a92bb0b0c35849239492021c04280890ec6105420c841b081e27144ae892313420d841f8881f0fee21fc17282e304860cb41988a37149e1a1c89f8716a29f0b0c1ff514d86c20fc28a5c229059d45260458089228129263b0808b010a022436186cb0d7a1b1c5278923149228dc30786a311021fe417282e30476090c198895d138a04fc1eb8392a28f228c43e5145868e11828a1c5410aee037289fc08b01121b34371913ea283183c351513f8d42292289ec05f108a40c47fe9033001609aa89dc08b0a6a212289cc08d01ee03727d9cfb3082a037404681c4a08341042834e3f81da03840758e3ea26f12bc8488070a26b152c0f085c7042a17aa899c1e7020a426a898c05d0b42226c7ce8152a25f1874357512da12201ba895c4cf09aa3cd2894c31d0e1a150c37c50af823a42ba893c6cb0a451f4e04b87d303f944961e88160a247076c1cc814ca1d71aec875503b85b2089481d4fff810e017c18881d71ffd42ee05581c48cbf189485d46598cb2197c39a51218b06174a88fc56706b5447618d835aa2371d343b651198ec21482240c48108fe1cd2808c089061a404288bc41907153df6044830d07d23df288ad00504d5444e375876c8bb7176c0fe5111844641bc8028268a16b42d4170510f8a961302886c4db0975442e03281ef01b944262ff821ea20f1c9c3c5839ea20b1af435a510388aa110a880c6170c6d43fe35c90fd8dc61aca867c30b044e022402f90330f561f843f790cea147019485147118e221d8a87dc03500d943e60f98442a1ef0c6c0f9909ca1eb1b0c3b14f9383e63e4a879c61d0d6943c637280dca1df045c0b050c183de019486047d38f3a1f4a7c9c3291f2543b62a584bea1d7185c35a504ba09607f2874c54b0971439e1b083eaa1cb0e5422150e38a7e12e2870c37d100e20bc22450df8ca21302387c70f0ec50bce17982f10ec543760fa818aa0c317cc2ce81fd20c2053a86dc14f0f6e1eba86cc5a102a54036424900ca1af07f481587d4a14f429c22147b582521dfe3da877ea1ab1ad430b862504bd434e23a84c0a1a3089c80987e9219f09a415d8395219b0f9c22150cb8c7e1302864c22b04bd431e3c98070a18b1e0c40250c38e8a1d5a853c3290ed9427e29f84c085f3036c22142f585f21d8417a507d8ace1c7281dc30320760ae283ac6bd0ec541ce3638f80a0db0f9c2228442a0a71e4c036502f8f161c9a816c6bf05f540ae3d9812888f711ec23c8734a053204440250278f22407e3ce8098877f05ac80a43b7876e1cb41df5017a05e12ba7fcc085204d1e0604287809f3f017c7fc48b180be407a457c73d20a5195603486548ef301843bc48ad839e405a455c3072051229629d85de913b0c4483e489b8a6640aa44cc1cf214d2256034909e9123073c83a4887839e41b204dc08501352216185902c9107135c7cf407180b601c2036c05b00d901be02d806e84d3017c13442b981120ae20cdc08703350676043819c8963018425844af80c212ba04bc085012d13de04584f6895b018425644b380c212ca137c05f04dd09b602f826c82a701740a9414f80ba053a0a8c05d02a1053602e814c89eb022c27a44f9811613e204cc08501310aee04482ba89f7022c27d4875914a2262435c8a510e92056452881490cb229443547f3915e1fca3bec89d0ef91ece44e87b2909322ac839477791561dda41bc8ab109120d641b8834904720dc411480f906e203a3fcc8370ff12176432885c90ff224443f4877912221da436c89110d91e0e458878290f322c443c4871916221c2415c82b110d218e415886290af20ac42b48559056215241dc82b10752186430888490bf220c42f47d791061f5a3bdc8ad0ef51c9e44d87268f07225439340158f0600523bfc77f00291df63be80148ef71dec00a47778eee00527fac05f1fe94056089805d202906660e681989f6b02447da4faf81223eba7d8c0911f610bae04882ea9f1704147c5427f80ce09fa16ac09105a90b3604882cc859f024416742d181220b427bdc0911ef50b4e04882d29eff02447bf44bb80d212ea0acc06502b1057e032815e82c301940b0408180c602020aec06502b9056e032815a897b01a425e44bf80d212fa7cbc47d1f2d3dbe0338f6ea1830ca482847b181de043c0b880370f6142fe3638762a17b01940f1817f02b10666043810f033142ee3118032a17300dc81cc0eb0f6340e43c888ad0f6204a285bc2e5216b202c3fbc8910fed42ce0759038a163)) (q (ReplayFast.packedGroup 6 0x49960b28d5e9cbb39740b581711cad397672e81671d09498e13787bd02a5498692e8762a4bf03440618415043d497606a80c30d8615e292dc0d10186087c20a80d50e1e15e27efc6c31fbd496600b80230d8e1b2c12f51a78836469a92bc32d0551495603480670dd219ba929c06700ca10e41b683c0a4a301a403280631d4237040b58edea49f01a403386150cd949360338065085e0eda925c79510861334256800700dd49261828f9e8ef31de41354fcd83aa075c7e652478e5e1ccc11c524585aa0b3c1b69243881a1002920c223247f0c4c13550c78aae214e8638852808f011c07a8080a47b007c012802b006216467ba8590907314a427a84891072213291dcf99097548e62a684baa46f1d343b745c78b8e3f1a6d6c2d705b60b3c6d652358b820672919c1df062a10a23d0c3030f4148be0ea811302a5480e24287349f6f0c2c1374ce38836281e0e281c902323f1a0bdc7390e761cf439b8c0119be05ec66685e10ee21db420e84390d9a1bbc61e8ce30b061c8438f85cf0b9a065427983ed24121a720bdc7390e76337c39e8c010e421cdc38f817b087e110421c8c3d245e48cc2f18a07140a03742dc80a11f6e480c7e35233940e281439b876d0dea2922917ca07140a1d84919876d0d9a1bd4377922f01b948ce5038a050bc603748ae920b8ada18220bdc73b0e3e1cdc390873d0e72337c5038a0518021dc43b785e50bc61b3437b86ef01ba482c61e840f06da16e45038a0507fe03742b6817b059e028c365923082f70374016827d07820ee48ae80a1039205ec0ad520b99c648bc3b086cb169a482c0ca8fb6a45f15b467185b9245e482c5a680a324634104290522f8ada16e40ca80a12082127a916c879100946a620491a8a45708742b68606a45315ac304522780ca056c01380dca44b22844348628a44710243b152218dd2487e3a5876ca13f13b484f84f0a43b1d241e9875aa437183c31443c7878e46ca90cc74d085e1dc27f2d21910da18ac38f87230ea63f941c052199016229c1c092178e421d4a82cc76120b148561f08758a423141429150458c2a4112906c35910ca46368c6837ea32f183c8cb869ca40745748ffc12f0391446636786110d390bee20d86cb01560bea24fc56d014244647db448f891e127c01950f381260244879519190ca223288ac60f0c5643f68c8886e92f7127427648dd91ba25ec7158998932b4454038497b8bae44844ca48dd9c5623744bd8a332242175c50e50458cea18da40bc74b102d25fe20e876e92f71d144bd875a91bb23744bf4f1f843611a277dc6b921f925fe7158efb12fd3c2e36087629df71cf47158415011a023c0e38127027e255c81e905c91bb023404791ff2242175c2d988dc9de30d5438e497b92f6480c89089151c56175c48d4ee98d86484275cc62b1c7721b44054e3188260234048834f24193846046808f038d25ee1f08eb912f63842715c415011a023c7784e1187be233c20a91f7042e16cc4cc497b87c23ae48fa841523ee085c708897f2242175c4bd4e1187be0f5c20a91f708be115c10b8e11011a024471d8e311dd23bec16f8e07073238aa77dce9907323c2a774c28d1dd138c604680911e3e0b7c7184ee99c720b7c7904e3b87be0f5c20a91f708be115c10b8e11012238ec774828d1ded3ade89d90449c770b5c00c8029082a42c2708c2d70126023400c809100520ad470883e91c76485477d4e11856a0b5c0498019012200a47088eb7242b097c87588ed0b6628aa909c35920a938ee16e82d91c753846046808f05ba0b647084efb9c420b6c77d5211812602342b58520a41f183c31545d18126023c2f085d09de3085c0e24ee99de23a341cc8ee89f7f1d0c7df51218126023c8904eb9882a024c04791f7042e28cc2eb920e9d6f0234048808f1c1a3adc16d8eb8a41f448450e464b8c961cd2901c6cb082602340489202a41b1b1417d520b856a0fc434f920990fe207a903c86d0c5148162a884ee8f170e7c3c58752a1fb024c04890fca4070d1c17d478b8f1622a2900c4a104bd47fe20a820f038947f6814839ea3f702340478211038947e62b28608a3ef023404781c4a3eb009c0658160a3e71b8c38c4235846a08dc39a51f18e6a08dc202477780be088c3bb510d88ea44328f7c53508e6190c25951ed822621028f5c08b0a6621228f4c0e501de34aa2eec5f10bb9479e08191e583ca03728f1c50f0ec5478608181e701b9477e2a684bea3bb0c5c17491db84520b328e6c1e52399012e0258080a3b318c47bbcf770ea5475e307862ea28f471406e808f080944b68a3869ea0f31c046d1c787114d355689684ac9a7b0174045869b1a7a377c6d18d5501ca00f416d8473044e043483c51d582de37928e9c10501ee37f23d0c2db0f41474618183051c551e8604b87a1056d473e23a851ea39b0c6c221502ba0561e7a832d065012d472e3638636a393038401a8098a38f010c09451c581220c8406e51c38d7a1ac28e0c10d0226379a04dc06d0f221e7404d484180ba21028dfc2a30ead46f630f91bb8e9e1cd28dcc46f08da3cda3f5c303066a1fac15b51b78606089416c82b8a36b07a408e8160a33715148cd51b386ca10641c651b183d60ff41908442a35f0ff47d851ad883a0ac41ff51ab86b220c28d4c42b06da0ffa8d3c0ab03914696306862aa347) (ReplayFast.packedGroup 6 0x36ec302925d028f0cb40348063053e220c6e781471bb1373e2678de29b771d8c06980d10186061422f821f0c021c4422dc6cb06b5009601284cf08b536e6074816b039e36526dbc2271f3d3656825806c8713005c011838904bd35be12183831aa338ec318445b9aa24ad4012806900ca116c73584d509ae3d647a38eab053205bc3048f07030a06ec3b1829f1e721b2c28d88bd05be393a69dc30b2035116e95a8d51004a34ec2ff806500c6116c0c8925111b216a47c688f488b7009426a92b51aa234ec2ff806900ca36547738eaf1eba03a40e7845b0a2a1d8c6db8f551ade14247b14db780ca01a475781cf02d603a403392a51e3535be03380691e36034c068845108861dac1fa8f691e5214d434d90ce88b701940348eaf039e05ac07480671e36034c0618395110e3cec6db85150ec6116c6b74db780d2019475780671e361c347b483132011365601292b51aa234ec2ff9229004a135495a8d511a7617fc94d80691b2a3b8c6db829f225536de03480651d52073c0b580e900ce3c54443839507323d4c6db844508a208043b187d50a321e4c87d8e4a9b6f01a40338f15060a034c06880590046110c3b58f5f081e1d8c28586cb0d7a14647ab82cf1c9614d479380352565365695a8d51004a34ec2ff82990a2a145c3b18d95082a106c09a92bd0b5623bc4688331117936c652e833113a536b6377912e9b2f03ac03480671dda38b401c82df013536560348065053e3a7c76e8e3d1dfa05bc0748035204e41ba69dc06909aa135c7ad92b91ec9051e0348e6b053e135c79c4025a56a35440348063004a364469d8e6f1bb237742688dcd00c601a414c8d8f00ca35946ec80590c1206140dd8763053e36d48f1851b0d9603cc1828dd71a6e14a401f82df0f0222f40a3890c9a77364403180650996131c6b38de31ba2167c03180d3004618240dd8763053e36e428d86cb0d7a24346d68d3a9b2301a40318d7f9b82132c6e240259aa24ad46e9806900ca018c2ff80251b82357c69ccd7b03224aba47ec06900c623e66ee84c71ba922ce2638db48fa71b143b144a9860a088c16f8781012e12a43cf83878fc209aa012d29b1aa24ad46e988b3004a17fc069806900ca018c01183871aca36046c78dcd02da01146ee829f1b6a1f4c3b186cb0d7a14641678d37257e22f41ec88f88fa7018c0348ddd053e36d407780651aca073c0df840f1a6e37843e943878bfe019403184c71ac635fc6c68dd50b3e073c14f8db301de0e1c3b1841b00c6243416f81bf1a690e1e03180671b360c146c680d300b2008c28586cb0d7a14646e782cf1a6a14c495f803f0f01009614c838724b20354012801700461d8c20d81bf04be148c31b86170bc2141a459cd510a2a1d8c1c288b3002e008c90048b3a56a14544598f810ec615ac06980c311fa34e46b7c41b06b534e60318dba91fb22cc033806324ad22ce28a85170a124ad46a88dd30bfe4a6c034806700ca018c14c88fd244622cc3b1845108b606d46d88db51b2e35e46ae8db71a6235bc2cf853101c62272459c445065a22cc20982fe9167378403191e901a601a4032805900460b344598d391b2a3fe46c78d591aea36440e78ff10a62402a7fcc03f1ff13fc60b681cf040136560338063060a0c0c6ca4d3980c647a4034806700ca016469b8d2b1a72349c8e881cf0a623fc26f0c0d300c6008c16b82cd257e34b416c8d2e91fb14543b1840f1bc123e647c83e307a224c447e92c38e7a4b0681e8fc49bc3145495a87630a2e15ac95a8d511ba6034c14f8023053217fc0318de108360b349618135257e4b02961d2bd026a16ac45e52c180d201940318d371a564abc69352bf85b60b7c6c352bd940a26c4198890ca5771bbc3b74de180d201940318db51af2357409a92ae9ba7018c0348ddb098e374c2658de1257318140dd92b78a2a1d8a959c2db0f0149de0d3836d0801494e3a692529cdf01a403392771e3139ae26b8f669aa3354403480631a9a39ac736c4d71cd939ae03180691aa2353473792b50bfe13547358fdd2566145c0e052b5a53649cc51885a913ed35462678d50a56703440108fc7255b103c955c517039135460318d5109864aac936806300ca34fc95692af1a814ac63c1889ea55f05b42cf88d8a55b17fc6a7c4cb1a9d4aae0318d5100ca34fc94d92ab1a82132c2cf8d4f0bfe27da955c06300ca4372954c84320623e6c8198009029d4a6e2f6929aa403106c90052a7811622b2952c31120fd19be20784428cd719bc394866aa54706ec3b152a1899e3d2a7a1c4c91e854a7e38787110559397e03480651d12059c72f529d8a0a1aba94dd2730b5e168c504529980ce01a40318d9d06260c446ef876b1b954a5e36580ab0a4949261119248a52b1b0c38a52558e9649528f6c1d523d94a4e403837ca5231834314528f848618c2815d02b01314a3693f8dc0a5170f4c94451378026001489b52898e8a1d62943c6c10c6d4a16209834f08d14a0e2898762a5031a445024143828a050c807527f899a134c7a0527d8e920f3c3ac527b87c63e3293cc135031d43861af90e0a4ef01a403380630996135c6ce5275a18a0df2939cf8d07c649ba938d0fd234949be3a287570d2a49b6936926f13ee16c44ec526f8b4e16ac4ef526d91be23542d188d8a4d7125c276526987c23e32933c16d1abd))) (q (q (ReplayFast.packedGroup 6 0x5c0e781cd03a63a5c73d8ead03f60ccc2f081b70af2066475741fb804a049c3b185190391005e0fe80170986498200bc4c301aa030c0fe857908ba00940b8806900ce005c0fd871303323c4478782991b2d066638986fb02e203a401b80d301a201a4032805900da1e3c3c887970f6e1f143ce88030f66382c71e889911560c1419c83951c92111422183f707ce06620fdc01708ba07ec01241998332384a0fdc17101d200dc034806d0f221e743d98e52802f035406184c303fa15e492e845d004a05c4074803700d2034c03280170046145c286806d0f1e1e443ca879720061f5c40181fb061e0bc489f8419059a097c34387771d5204340944777806e01a4033806500b23c6c7578f631e52043469e430f81d201a4069805900461ddc1a5870d0e2644fc166830f0f623da489d8f628f630c4c1858f2a8eef1bec074803700d2019c031805905521c243bb87b11e2e3c74184913a8f6303a40698023060a0cdc16b913f036e0b343d8477780d23cdc04587768f6311140b880e900d2111c18283370faa1ec475d47d5860a034c068806905b244448728f24861f01a403380651d2e3c5c7868eed1e3a022c187853511591dde034806700ca3c3c74f8f351dfa04348dc877683fb1174012817101d200dc0fe90530fa907f62f6845d004a05c407481fc9a8f167446c4781824e165222ec06900c600946e0845d0f0134f623789278112089c3bd47b381c602623c0c06300d201946b28169024e3f743c08d370f6635cc0d789268f67049c7ee806300d201946b28169021a07540a787b920061e0469b81270252010c6e687b3124f062c46c47b38a361ebe0de87628f03018c03480651aca04343c08d7303aa436c6a94781807a018c03480651aca04340338d9d01a200847e381290f5e1ecc3db879f2246053c6e580af07fa025c3c08daa88bb0094031806900ca359408680671b3a370469c8d471bb205a4441859d09a2376c6e68609124e11746e591230f72400c69e4d53807a04a269ec06300d201946b2810d037a04a401e8d3688bb34f422e806300d201946b2810d01a6034402c81b11ae6021c6a98443072a4a643b58ddf0a5e06f480e80e71a6d354e3b0913e9a9f1ecc3e44d3d80c601a40328d6503aa06c46b9492780ce01a40318d9d00ca359409380d300461d8c14f8db5060a15cc35e91e30a36353c1678dd71a6e076c6d58dcb05b61dac69e89269a9f018c0348dd901a601640118763053e36d407985730d7a478c28d82cf1bae34dc6d58529007a4aca6a6c74b249d352e395858e9a8f0094031806900ca359469c8d471b02059408681270b2a145c69b803d01c640aa6a3c06300d201946b285ff0b3a376a6a2c4a10c6e350e39785929a73168c2d4927314611e0616d82dd1b6a0a446c745f18732221a1cdc78f00d90e5e1ca88b087130ad47b8433381a200842078fc6828f133c2638dbe804b00940a38d911a9e0ccc1c485d90986018c265859b0c0249b44fb81851dc50e2603480630bb201946ec8d650be2167430089f6866736442ec806900ca133c26b8eab02de167446c83e3030a282430185af13ed051e19984cf004a0ccc1c487810bb201a403381471cc213546f092b71e29051e012833307121e042ec806900ca051c72c84d51bc24adc7544147804a051c19983890f02176403483971cca4ae48954397866605bc182833301d600940ee838920120e6c1cb859d11b20f8c1ec8a091fce251a47ec0eb060a2124420878f000601b23c0c4c300d2133c936878113ee38b42f98e71030a3b9a3c0c5a30b520f8c518438986660094034806525420e242678ea10b3a38b21c4c333028e01a4950802501a60344033806500c613542678f411cce3cc47508f110a2a03ac0ee816f0b3a0c14804907f11b20a941ca8f3d0322086c31a84430ec610341c4433380d2019403183330f0237046af84c71b7e14549518d388f030ccc01284c30f0249b40c288fd0b3638b46c248fd80d201940318f3a8f0300942ec83331bc2051c3c092b711f91e062ec8de10e1e17646f080d300d2019403180170046350c6da8d650b3a1d8c36586bd0a32243495e82cf0f0234da6a1c5d91bc2018c2cd84c7256e36cc03180d3002e008c3b186cb0d7a146448692bd059e34d43c0d0b1257d0cce0a380250bb2130c034806700ca018c02c8d471a9a352469f8d450a6e07742d08305098e354c6a585151b7626c4716856b140a145c19983311a4a1e0414c803f1a8538b626180d5018615e44fb86fb0b5e4a045044dbb81aa030c03280631b7615e4936870f08ba062a6ddc76308ba18120a3c063028e36ec6a4829f1aa536ee0a384cf00d2399c14f8e709a9f01a46a784cf1cd9353e03480631a9e35320a3c0251b7638b40a38d909dc717cc6c14e2d8bb2130c06a80c300d23b8c7848e2d25413c262ec84c301aa030c14881bb0c0a0a7c2bc870d099e01a46e7850900d2019c0328f691e123c6c7578ee71ec614ec18992a69dc71764034806500c63b8c0dd8605053e361479dcd651b0216742f989f69b0b018c2cd89f70be63612771c5d90986035406180631b9238b638985791bc306ec3024dbb80d2018c6dd8d911bc2370426392b71b7d37866c88069099e135495b8f409b2301a46c88dd3899e135c7a34dbb9b7600926e7c4d51eb936ee2ec84c30ec6) (ReplayFast.packedGroup 6 0x1dc27a4c01713bd3d06284853d0b1a161479ec5830a0d3cee2d48abe9e7314f42bc4ceba0ba0dfc1af8bda999733ac2d28cca9e6f04bc0194f358a0e14f42924f2b805e141a794c4a322d53c961e583b6895303942544f1d8b5e16a466a4f1b802e27ba4d6c017135927a600b89e89e2f06548a64f118ad20372787c87911113c3639e87529e13121c90d4efd890a141a776c33f0e3100de3088739006d3b9e11990e69db315241918ed89dc71d2c3384edf846e08a431c4edd8d9a351a76cc2d50062141a76ac35f218a3f1275dc49920893abe11d863a9d5b15943004eab91421d4a754c55310f6222c37f4e9f86b20e0a73dd1ab089d39c67e78752913322640c84e6fa29a08cc82a4e6d89561912735c6110e7e1e0a733c6770c71399602b85249cc3126c2924e5f901e0dfa72cc4a504ba18ea729c5670d0a12642754e518d0e18e2727c81b1ee1250600b89409c9b095431e4e2d86461c6a705c6810cd5377e117831f05a9376e3a287709b4f1a4c6d34dd781da431a6e7c1d320c1372e0eb90109b8f075c7be4dc381da492a41cc46f10711e8607287a08bbb14b42ee4dc183ba44c2178c55105e10cce35f83329b77133c6e74db583b248d26d7c31b23cd369e361907c914b077c452489b80c2226a27ac52909e9366620c8fc09b2f10247d445c783da171a0b3c32102cd0f1e09983c69b2b1aac7da4d91863e3dea6c2c05104bd35ce6b5899c9ae3190c3bc4d6b810e02248a64d698a9e0c8c06e4d678e5a0ffa69ec24305c9293e527891f0d7624a2527c6c90d7e28ea4b0c68b0ebd22d68a48243149e2202411c36d07711d6e33f92888d431cac3ad46678d8e256435e89612292220441186670d86259436588fb066224f419687610d4211841f083df129225a42d688c48d43021c044841d085a0fbc49c4667810a022433389650d8a1ae436088fb12c225648a488810ff20b8a333c8b50106022c04280890d7a258469e89231ace1a848a486a30d9a2564305874b243e1b2433b86690cce1dbc13b870f0a9607cc06e8f2101f238e26b3c8810ff2021404482e30d9623ea69ec6bd12c2022c3678d3d2231358e216876e9aa710bc91b4d47883a48da69ec87b11161c023d3c7a7000200346aa4d398e6219b2699c6170d7618e2693c16b2549249e39983bc9157401c03744b188da12c244cc15f21de064a441c54906461ab437c4779a26e1de23eac2271f6d0bc626682f08f7310141748faa8f671ecc4418de28f67133c735409b806a026a2e3c1250b8d1ec6111831104d11e7e2c185ce8f3b1884019479b88ea438a27ac46f09e91dde32892388e23040427280808e1f08bc7d7409b81c2026a2e5c1250b963f1a337d11b0885117608e904e88b71af431185030d5d0fde20d87d286670b0c17b430f841e105423142eb809a138c04042638e7218349128752812f183401bd2b10ea50096321923e802f009400b8037012e133c03280630996131c6b38d631ad6145428b829f1a4e357413182eb1ad2166c3b182991ab20b7c20d890c85d7019403181270bfe1d8c0c58d57053205cc6ac82df083622f2131cd391c5906662e78506831316e42f5416787ea0baa0a3c1cf01de210206ac3952361025e00b859f01aa27dc2d780370986025c93640d5802e00940b4859f024e019403188d90422062a04bc3e3141100f63958733078100de012803702d2005c0328063099e357a01bcd9100c6005c0a3802500c6019401b8d5f021a019c6cc80170986035406180590a2e34cc01e85091b8614c423981670af206246bd80970f7206640ea8d7103624a7a04bc08500ce018c6cc80d300b2008c425879d0ef6249c27b82231b4e1a646c582cf05ae0ba404b80e51b5d066601b806300b200940338d9900ca357c26185171a66005c2848dc30a6211cc0c48d7b02ce04340a785a11b8e3e442c185d3036249820c4c03d010a04340e787b301c61e7c3cd87bb0efa2124131814c82cf059c01b8017004a049c03280630bfe063c6e3859b11b1059e0318065006e357c00b8025024e06249578d7a81a3077404cc5a1029d00de267801788ba00940328069006e3a840b3801700c6049c2618dd32542063c92d85ff1a8e3d2201bc01708ba00940348199061e02640ba84d71e7201a428b8e3d01c200dc068879100d903460708037203d02661878017004a117401b833302ce043404c8517207239ba04cc33302ce01a403380991ca63c6c85987910f3a472204cc33302ce03ac01b84c300d2034473790b30f221e7404c84d71c9d0346284810d02ce03ac01b806901a60344036878f0f221edc3ce82991b2e0c1489180991c92388c1fb845722223e2c1ca866f0e1d0fde03480591ca239340ee91ea866703ac01b806900ca135c0ba8eab00da3abc3c8879d0a2e382c04b82df05323a4a187c781004907f6198844e8333066422f81fc85e33d742698f6683fb034c06186c308b5066614f8763083601a4735845f01a60344061806700ca008c1ad87110ad606c492f840f02c60f4416684431e363abc7948ed520c63d5200bc069002e3b7c0cc8edd00d20a7c77341fb83b64a920ccc025002e117403480651d1204340938e5f00ce42e476c401788ba01a403280170332073c26b8eaa83331174012817101d200dc94d8d94802f117401284c301aa030c034806700ca)) (q (ReplayFast.packedGroup 6 0x524883528fa4f6103c200843d080a0ac421d93011f964b8409390c3263219fc348932b0192087c0e28095269e4a3c5378b450b562ce29a7cba7150a16ac5cc4fcb86ce3f2c09f92e0a69b069c20785832242174c7e48745268649cc8f8813d0a014d2e1af88750af642ca833c24320cd21d61af874310e94c6e121931aa42b1a4490a5349a36a0574016837522d51d6e1f0875aa68f04fc1c65345a322486a70fc2431c3d4d0e20781c301ee035c0f28808a667183c34f532186be3f42947c243251e0b92975d2eb241d47c68f8916aa5d71fe443745018a024b32603c40f180e46ae95e81a725e933f679484912599301e93d8c0698fb19fc59e4c07a63244fc361888925264bac63e91ab180e4c8467e85d719e94c862eb8b5899fb090c2eb8cfd26663022603cc070bae328c2d88ad6980f175c6038a6d0b622cda603c24306624c842a98f73111621a4403920f180d4c8655d932103f239ea8d5d13f0e8a103c0d393270e660d7498a85d30806144c20e81c5038e07d409391ab08954cce1af911498fb4bac4449293266631f42eb8c7898fb175c63e8be516524d061af933f84864452999c40f25aa44fc3a281a7264e1ccc1b985d30a02144c0e39273027a4b4a975d319227e1b0c998933b25d64ccc2eb8b9715062be42a981f9267b0cc4847d08f0e0d4cee2078367267304fc8d0533786623dcc99ad31308914c561b983f926294cce2eb8b88a6631d140d385832242174c794850124e64b349934fd19fa246ae8d5837ea65f1a54944532d8f86153c6ed532b901210f42f586f91ef94ca624b9224a64f103c8b584050b0608d2992c5470bd53c462ad8f10a6471a44861532197d63da459b4f099e12489298fc3e325114c760fc8a7085c72194171531b86be49c298cc69521854c5e24084c0a62b1f0c19182ce8d131a2486153138f0e20ca988c0db06464c32987c19f0a9e17aa986c5eb0ee54c2e3a5876ea6131b3420e87c29b330f646cc530789e6121c28e51e986621c02444c43923d121c64388888a57b10b495e427384e619b27abc6c11ead4c16360863ca37707e4227512d8c2a46ea85bc25b0c793be619887849ddf44b43a94e1fa16e0df26c5c6c7003e029c2528f348f433be47778e1f1b1600d43d048d5802e2352981d2cd07fd4b9697292d2a603023c014916aa5ff186c126863aa5fb068c7d552fb92ae254c96952f98b4a2e5297bcbbd0b4a2e9297ac745085a4acc3e1854f0bd64bce065929aa5e304bc2c952ef8a8e15247be52ed8c221b3c34f52eb8bae2eea974d2e914fe169c5ca52e98b62168c54052e78bae2e5a972c0d3059d4b8e9718a850b5a2e9a971c5b30b4a2a02970c40f01ee100496fc1e503854b76200840301224b3296dca770b4e2d3a96cc08f0122100a7c7c54f1f1d4b5e56d85a7199d2ae62d985a50b5e2ae296ac0c10196087c8fb52d3881e4b3401992d1834645aa95ac40f2502068c95a4c99a5a216b42da8c98a5a32af42d48acaa56b103c94092b5033e056a7fcc4390e9a4ad41ff817f1ff14b3e2eb8b5aa59b0dcc1ba8032a597087c0e252bd88061004048872d25794b2621684629b6336c449852c78aa63dca07bc1c3038e03dc10f4f359e6a148a962c33108914a6e0f6929aa57f1a2c86152bd885a202420192b986461dba95bc73b0e7a2fea95ac36d08721d348e483c0a56710b43b852b184261192829c13520a54abe3a782790c2a19dc3344fd98af61c947ec52a786ba0df27d4c74f1f514a862bd858ca53f19b4334854d09714a6e06b81f310114a663638ebaa5271b1c89f4fd99fb2164a8c9c6c70942464a8f4c74906da103c1ff84010e1e067c0d191e885c7103c3fa88310892113c20e81f507fe0724158809505c54a3e74f87f4889b0cc420787f510623dac17382b1012a0ffc0e4841d03ea1132940c36d08721002936c2b124c30db421c83fe980f3d94603525f8d9a1c0292ed28f23223dca92dc26316d94966198824321c1495e7bc88a10e464a4a925c2431fca049c9259251890e1652925c24323b24a3c91fc72121f948d6397858ca44b04d42ca4bb99772175c5e152038d8a4542900c5a50b5e32728f4c3c110460f540ad51e782923a428f1c74f0c421cd28e8ccf70bae34228e4c70f07fd46e605384a30a4945ae202840106420b3a8a6cbb50bae2efa89dcc790bae320a89bc41d080544c639883fea2371b0c89f51198d86488a859c35910ca0e04859862ea1f721f44358644a1df121c83050db824e3f12867c5831389431e30d824d0c7142e61398621047142ce24381270b2542c60938fdca12f015c83ec0550b253d7e3608f5ea0cf0d647b247858f0a1d4a831c36d080d41867bb921a9f830cb47e05053841e0722825c36d235210ac3a483cf0e1e0ee2822c871113d26860fa89a09dab18343a08ed4a073183439c8f789fc310747f0502b86aa1182813ce3b0705407e833871ca0371a1c38e50118e9e0ef2805cc131ed22d8a801c35701b93fe638788229fe30d5438c4fcf8ad6181a7e0c1f5089d3ede2b587149f6b0d5c84b4faf8ace19ec38a488f8e921a444474fa984f242327bec7450ed93dee39c87529ed3090c7b2c35f06f93d8e24192029ebf1a0c38a4f5d8ae218027adce3b07010bde19682f69eaf185433986389eab14f42a487189ea71d343b84d679ace) (ReplayFast.packedGroup 6 0x16a42d687a092371ccc67e47b595ba16b466847a1995a4ca456e444d8b4a1132246c48709d911362d98acc86eb0dd494982b3089a175c2d28cc6889b0dd41599293081e160c0d391072242174c3968d99026a1ed42d988e286eb4a4c15982e323a24a4c15982e31486291c3d0910685670b8c226835d06ce0db41598375178634445b08c0f04860df440788a91e190dd6159844d06ea0dcc1ae87331436163c2c68127026a04f42438a2b0c26245c48d8a6f006616d42468b3894571134399858f027a04d42c68a1b05660d9c1b98a8525f616d42468b9894370b8c159844d146228cc476c37506e61ccc51542b3889a0dd41b9873305c60acc2c7858d026a04f450d92010b66123447588ed2599286e52d8a5715e200cc2d8848d1981184e1218f5b23ad0ace226872d0566184c7d542b394360acc226836d1f5e175c6654faf943611341b382e30bae4bda50dc44d081e1d8c2078733034e45cc2e98d99026a17a4890872d0f6a144c06192ca85670b8c22682b30e66184c1ba837314353eae207842d257a4acc987876e9437175c50e8a1b14573ca4019888989221632159c2e3089a0acc96782e3126a24c43d0c72d0f690ace1718a2b089a0db41b3837506e61ccc949840f0486175c1598a1d1436333c6058f2904be00cc2488593026a2b6c9a483e523cd0ace226873305c60d743078243216621f41b6836706e64a4c20781a70ba613cc8a082b10566366409a813d07ca097c20781a708061d8c21d87330ba6448439683e722361ed4289888900c61e826ccc5930a22071a515c44d06ce1cb4171896b12ce175c3da8bbc889b113451582e31a22335478e85ad19624ca45704d0fa47e18aa515ca2b089a343c5a285ad0b5229bc9948b389a1f36641218a2b0c1e113468792b71ef11e7630f879c94571134171910719de36645b1860f19b215f46878a2a9de31b0c24b90a884e718841394e938b0a402a745c48725413666745844d1b322e9c97185a926522e626ccc13f0b2a121c6cc840f027e0e4411d844d256a4adc8ec4e8b889a0b8c5e3844d05c6103c09f839114624c047d7444d8bae11326cbc3cb205511368838d970899387e36185671de1365e2d285af216a4ca464b4d0f8486103c95a9261026a3fe415881c9012a165469e8e1f090e1fd4391904a90eb090c43a857b04860d7c1be880b10da40dc3174ccb999616945a14ccba052090c665860f1ef131de2438be7a1fa475a595c3311ee617ec227444d8bae113250fc24306be31da226c44d1f560b8c8838cff0c1e333c50d8b5b081e4c0489b82431b2e10b4595819f236a0ffc60582b10e1e4c441af934b059e343c43e8229041e084c34f8adb01ba1b340a487730ede3a2c2a5874b1d26190c67d444d889a20b62078a1e889b43141718fab226e20b40d38b5b19fe32046058ccf0486183c9a5844d17cd20b6171840f080a071c41682b1012a2d6c60591ab86be387a862cfab05c604d41f2840f218a4d240d681a719022b6c6058ccf03f20524742513785c62ef4883c1a71059431609a812705c6103c200841d105a2ef46408adb2642302a416c40f0802160c4164fab8bae36647d550298e761cf45fc4faba052103c09f83911f56069c85ac5a50b662b22814c5d72051412e432862ea0530b8c207813f07223eac0d383fb2602286c12582571e123dd4805c4910b253ebe12b824b1eea163a784c24b04ae00ca25ac74f04f2187c25a866c9a1f0ac41fe8465065a42d41be4d0b8d861492608d2eb1ed528963618a24980f1ba4910871721ee1c525f3d11b1a012ece09d825707212cae216840f0e9a4ad41e68b2a9457304c883900a944b1ba47d74a1f88721d3495a83d1165522261ad80f902060712416d1f10ed245ca404d02906fd1ed60d38583264e174c794850085c70b8c20791aa8c27103c0d392bc85c7301c94982e30c26222460643c987924d1a309cc0725260b8c6418b5d1a0a103c87a8d0706624d34674933b177e0d7c5128a23143e33442be87431012107422490e1105e20b411e82411022201c44b839f06fe184c0a4814b0f692026947929b1bb50b8e404904b180e0b8c99d8bc316c2303c1af824324e21d6c6854809980e0b8c6428b61081e43d4687833117664cec5e1824314562224607835f21c249c420e8d0b0f861bdc404819f251d2ece60382e3190a301c1718b61081e43d46878331034e4cec5e182430e8a22249938c0f262a44dc8704b2b86da47244114b0f90de21a441a888b08924c24380487586be49d2171c40f26624bd417143fb881e00b496842e397664cc40cf928f07f610744448c0725c20b8c3078afb16a22cac5878b4506be15f43a188750f06225c4188867100a204c2258f0906fe0e7c0b28a6e85c74c6420790f50c1e2f9c6088331218a04d41718f08a18b0cc4224882f10d2483c121934e982330446768bc519ae090c1af857d18ef1d0c8628f6497cf183c5f38c7718da2e2c2be87432657090c1af878310ce483a970cbb32662067c94783fb081e4ce2947cddb265a17aa883c74306be43127e5c0a703912ece2078fcb180e4cc494787331f924b549a181270c1e22241ae9315080610745d9837f100e20bc405886d100a43d48838be7161e4b1460851078c1e441c5a88b450afa1d0c3c151078486483a5d9cbb316f22e9c542857d0e86)))) (q (q (q (ReplayFast.packedGroup 6 0x18a4243889f24a6265c9b1c80706c23f643c14839812e3d24518814911be005c4ef868d1442098c24392248cdb025c1ef83cb11be05244be45bb8b7620e204bcf49146201a4032866d0b5a237c39d8ea107a20f644be895306be4d8c0938fdd012e15f4506536391be01940348ea107b2254c1e8897d06be3d247f38a308cdb3d24518873b26ca4d8c1e883d912fa254c1af8597012e049c7f340979e92005c4ef8a3100d2019c2c791830e561cbc5108097144e1a0433653659e9228c49b0927980ca018c93c53639e9228c49b0c5ad11bd3d2686186951e91000e2d08002a6bf0d8c20f839ca6bb1b141a787169ca701a40318e52a29f10348a7535b8d92350c31d495d92ba0b0c898495d8d7e2572954c49d22dd484633d92549d771b0475d51ff864608d492251798156449a87ec41921f912d634084b49c3f1a4c70f4e598d96396276cc6ad1db14346363917886671034199501d8d7a4842254c0610951050e02e8142a02f017480e4fcd839a3f326e1c30b21a1355602e92a89123190c80b802480231f8c3ca806d000a09aa001c16b1b8613347cd88910022000c6aa4e7b9cf6417219ec34d067a03727d9cfb301ba3f1c05091fe8c3f187c25c53598e8a1db41948ddaa6af10542324049809202029aac74b0dee1dba894d1290ee54d4e91086e9102e19cc87b8716a6a3301c40b534f8c6e431c247534d882e1d8a9a5c5e50c0d414608290509ca31b04728515fa2be1d4a8b0c6eb22c113f627e85cca69311849a3c31d23c14d0e219843101b94cee2f08606a593102496453398d6236443385331811a024c291532b87760a041e053279956175c65a53218e9e09e494f50198c324062470c8e10b5e16cc46b48e191c216d44f0531584e208e2988c5ad0b6a276a3c8c7c70f2119863308734a61f105410b81c8a603160c2c38fc6a5f7384409a92d48237046c0e352f79dbe0b5297ac1e11f8d4bce1b88fc6a5d707940e052dd8066068c96e52e5826a084430292e18382171c2c752db875e1cd2969c6e7256a1c62170c2b505c13c0e7818e4705ba3c8a932d2db16c5397672e8d7b24ca3522968c5830ba606d42c9522da45a1a7a967c4a10a4948f616c8448892b125491e52cba0aa0b6487352b9811e02442024477812611da95bc1f308014ad618b831d0d614a9e18b82cca5430ad41f5529b83d2056a947c22905a520a60f58fc688ef11dc01946db8db620ac4145275821a053a1b5c36b160947b61de83b903de056a2e7c5a123d906860d085ce99331d3c8e4873495732ae464c523f877a47c60908734a3cf47241dc436b97060ad45e8412d825a00ca1b4c36906d600ca8e4c36f2391475e0f88190a3930dc401948fd80be23f27fccff901ed45ce7ba8033025e163a101c1c9038e080c7e35163900e4a9a883c0ab0a4143f609983928f4f01843d350c586e20ee27fcc1e70385371e1b0835f17b1338e1138dc69997457406e809f19c5303e35f82c3083602ac12a82fc97671afc7d0482d96862cdc2d58a6c834f20b40d3494b975e16a45d0491b83ea1822245cccb0a41069e0d382b3081e122c16287631296246c4c2c985166a16d453549858b5216b4534491b9236261464e85b515a126164c285b515024d0454a49858c1e2fa45ca88758e7a21d248dc5a90b5a246a4a5c13504223fe42ca491b95862a4c9a08a7e8917103c1b3848b027e43141c885950476121c00b91d90e762762245c36714ae103c98082b31766159430086090bc608544a581ad071a0e4414b8299049613c4277848b00d24b4a476c50b0ec50fee2c191070a1e1632162cfe322c5069e1fd81a7123624c449a88ed0589246e0d383fb263244dc93d82c50e66163448d88c11216184e2d58910834f0fec0d38612929710048b590fd0809184e162873306ba3f6c2c7858d1e36049c243891b14b6184c4b541a787f6252c98c89e921860b140d387330b1a246c33f898492970fec98c82c50e660d741b98f290b1a3f2499f849112824b4c46389450b56252a162cc0f058935466a8837c8a0331745f081491561069e3998f29034e1402862c40f26020acc52b82c5087643128b1c4970aca3f6c2ca85850c1218040dc8f950a3d44de00b8906a20f069c2e950fd804647127fcc5150c11292e5b782431799140639991210a02174a50ac2710779280e1088608858b0acc207930114ae0ffc50182c506461dbc395858d1e5212449724a039ff243124c2c963142a26144958a03149615f43068a1e981f10f421d84390566103c3b19301218a008c8b590fd035a163c2ca857b092e303a87ec6090aca14542c6857b181f250400b89e912ea27646078906a18b0b8c854c6010c12178c8ae504b88ea12f2820c60f0d390a9e156804b054d15c62b884eea057159427443fb881e0d9c09f8391071a0fec98082b30ec6163c2ca902b0b0a125c28a85e309720a5c1ed82991e121ecc4f7502b8b2a400e28a86009ff3008c167471ba442205c33e871b0876450a38dd2210dd2205c2f1871b0876400a1c5cf0907153ebe24382629f5715f43c14e6d8d9e39b27adc6910ead36665b9824317a5303e3a18c0e99fb103c9794ccb8a8e4102607c60f2655295e207843d033e1002515c43b0dda1dba50dd1630ed90dd621d92b907fd0b8e2b6855d01b90ace94982e305660dd468487a199a2) (ReplayFast.packedGroup 6 0x37ec6fe809321351b662848df684430c1402f8f9f0f5649247f78221044e21846f582d71bde1b640b391af1f621a641fc916aa7f734949fcc2971be520ae0ef81d71bfe17246f346dd90561b724cac0010016265283fcde523aa41fa9fbc40f03914fd69f38df2a7e337c418480f3099a35c46f693f127e70a046f953f19be2133429580f31bd600e4038879910aa420a9f7c28d1be54fb60f793eb02b2006c26584cf1bfa34943888e00a7d737cc9f4c181099e34929f3c1cb27ce37a40bf815ea7cf07348da8de6a7cb1dac701536f804a37e29b0c2a31be541260c08df28ffb190c23685390965193e8bb897c83ff1ff422381d103fd192e327864a9d1f106c04f81c89d0b03748b091130a821c626bdcd7b02de3a1272ac16f02ea05dc72a4e0981d24122702ce0505ba0b647044e059c0a0b6c747485381da214c9b7503b81de40ea0a8c1cf0b3e05422edc5e32225066e0ea8f9b0f961f5c0a785db03351b863709360841308243024049820201221c7cf09071d449626684c51ba93d5e7ab827f0551062e0c991250315278636393e493bb278489089dc93c3175c77489e0a7cb128499853e38476399a9f0c41521e94f7e20c813f1c214a562b39294a3fb102495c489b913623728fbc2b520b5462e3a1814923f9362620d91f69a634f7c8c54d2f8d82488a696cd2f1b1234b416c8d309b130b6c16e8d88a7bf10b446e53dd819a032c46e84429a731cb469c53db8126023428f53d98122023c21c9062a31723746d2c091011e361e204840291370244047840b231520fe44d883f1b6934be6978d8705be36921bbc031005e0dda87ec25121f94f5e20a8f0a9a8712846a190d09cbf486c830886f0e42397a9eac091012643aa9e9c61b049e43429e8d2971e8245e29e7c6811f2d4f3627f851ca79713fc35753c98e7a40f47b253c78e460df29e2c2170c0940068008628a78714ac2ab53c18e7a457a9dcc57727714efe547824315d54ef63768716a7774d1c38a53b9843218229dbc74f07814ed61b093b3856a0fc27afc6830d823d7c9cc8716a6933c4c75383991e7d3bbe30886cf1ddd4cb6216932d1bb61f0c204934925914eae15893ab0d450bde20f8f7108920ac417b53b188720db494093afa5360f029d6c349013e0bfa9d5c4f322f1304615a8c108b8b120c2e28506a75317142f553a7890e3f629d2c3b9077a07bc91f815aa28b104c21791449e0f11244bfc6cd12fd364e6c984cf1e0d4e8e33f90c2a7431a04155539f8cee18547f5c6c71fd54d4e3778d528c73095436486388ce71ba433986c126a61c529a3c54f268d4ade0f692b6a73b1d2c3778668a7371d840e24335866a41ba9cccf7d21ee1f0a86bc10d039e435a31ec6c70c794e5e2b5851ca0a3024419190509fe71aec7f95395862209b26b8c5391ae14e4e0708070a723074407887aca71f1be42a78770a71b14fc25f538b8d0e34ca82dcf71083e416a9c4d3430ee1224629c846d098e22429c3c8390e0d4e165238935048625aa0ffc1ff0fae2002933c17724cd35760bb816d1ab935660bb816d1ab14e0e20a81c4a70308d41664db990aa155a01ac0351b7141c611a8fb0866b41c419a4e7983a239e29bfc73d0e762fa21f6c36307d94df60f8815e9c1f02240438e0e8fd7089416c87eaa113073c844814ca6f705946f94ea38b7e3a8a7eac74907a63f5207bc0f703c6070a94dc11d25354de62a2847d09814dde89e84af26eb00340098f9e9b471aec6d14e678c2a399a36fc53b0dbd4dce02e805f074149d637f84f520811eee3dd877d0afe49d29b8c11702b9495e0f7815e9a1f495c38f8d0ea4af495c3a9536f8a5215629b6c05704bd0e462058390a6d704fc8d95369827e3f729b2c6ff2323464431443c986ca0f229b0c61d0cd13d567ba858c8dcb3d5437286aea553015c23b52738a121632937c6431e95493616482bd0565408e0f0808f020a408a841c0f3210541de02d9076a137040403181f321354366048831f01b940fe29884730959043e08781cd033508de16882cd046e1aba229c4530ec53d260ee90d8941b1bbc5064da38c2e1ac26a6c6e30e2d26e64dc882e946301a403386ff0d9a1b3c77189c2945b1b8c3584a21812e288446c926f0b662822514c6c51f41289e07580709443025c9398a210b4a23d2510c5a7012d283603480671c1527de3a289d293bf103c20049b9903625f24cbc243234925f61b083ec92a71a6437c4917890e154427448df89923d8245dc20f07be064204bc09713ed22b62b384ee9073368c3a9409780ce025c51380691e9228c400b89df0d0219ac41c8a210e76018c3778a29091b12348304839812e289c33b8d4c812f3d245188839132e25f446f895306be005c4ef80971442283401b8a290cdb185c35d84990c6d025e7a48a310e76265c4be88df12a61d4c4548835114e1e1c1af8839012e22ec0338063207e08ec12182ab0552245c336832d069626e42278a2d0f0a10841cc87011b421b4c45648df812e265c4be814911be20e403483d90b3e3d2a506c57d255228324cbc9971e9228c41e89360932f20e47a48a310e76019c0328063055a0edc196841d249a1e144dc4839907225f47a48a310e76005c4ef868d14424d944cb8952a6cf0d843c1536580ce01941e283650e9a0ef24cbcf4914621d4c45088690c1a)) (q (ReplayFast.packedGroup 6 0x1e4c1409422861b0c346f741ef86e2048496d41e38d9a129c7d2866a83973554256419b9bda195c700414f8ed637d204ccffd0fa90046a1680990022135c6fe4099802237f406880990a5a37fc0a78d271a49053e9f78ded002237f404c852d1bfe07cc6fa81f11bca0e640f38de903da470406885fd02da13848444099802237f40e581e31bd202646fa81ef03d607cc6f291c11bfe17d40b6859d029e1f0442b85b6813300446fe80d10132066c69283bf03c637a49f78ded00be072c18880bf0fae137c6f281f11bfe17d4270942f04011386223940a89bf4fbc6f680111bfa03441df81cb062242821dfc0111bfa03449f78ded010e02dc6f381e903d607b46f28df51bfe1674007419b83c637a40088dfd01a24fbc6f6819b010e00040048de703d207ac6f28df502d622ac891419b83c637a40088dfd01a202649f78ded0396349c3d18dff062237d40f781eb287e37946f391c100e6066c3ca41e3802237f4068809927de37b40e5885103c207946928de71bea021c18887a281a303b4a1640998c7e02646fc80d11a4a137c04c8df90022036425d919b239d034606893ef1bda0c441338df5287e401c1df40d18c7e02646fc80d901a205466fb80e9a21a3802068c03b2875001e0378007095d02660088dfd0a5602646f281e91bce021c0e593ef1bda017c0f18de901e207bc6fa8311017e217c0f88dff0b36177204cc0111bfa14ac9f78ded0b3e02646f4885103c207946928de71bea03b444e4099802237f4265852b01e217f404c8db90f8102660b693ef1bda054404c94388023380400893611a4900469f78ded00be072c70080111bea07940f781eb03e650fc6f48de51bce47046ff80e9010e13840688df90be637cc14f879b1be237dc182803b1fd917ce29d85331c0617cc6fd40d1802237d40f58de7010e07946f480e903e637fc0f78de5238250fc70093ef1bda072c29b85a101a223f47cd8df10f2a41bca2244e18986138426e8df71bf200ec45580d08023380400892628be711f43bb4011a85640546f281e31bd203a40f88dff0396111c00885f304010046a1590151bca078c6f480e903d2379c04381f11bfe4fbc6f6831100be072c3e887d71092004429b863f286e37e280ad42b27de37b41cc83111c02510c80a8de901d217c48889440a88b0a546f554438f7e3ff49f78ded073238040e592a50f6203aca20cdeb052a37c2803d00700e550fe0f281ef1bd205ac6f2543ba8564fbc6f6805f03963fb40438de703d207aca1d543d8c3a1ab43344d27a7de37b40e581f103e6079c6f28d271be950ee83f8df4a8730e646fa4d279a4e37a2a1bc533286b4de46fd5433a3aa3492a18c0eb285902660e581ef03d607cc6f291c1013237fa80ac1e303c2379480a8de6877f07940f781eb1bd20efc6f25405a80a37d2258c4b11bed50bea15942d90a23492421c85f108550ae8ea817703c637a2a14c28d1bd9509ea0b8d24a84b50846f853efa7de38021dfc3bf1bcd508e8378deaa8430a1c6f9541f81da41daa0ed1c30b89506e2a684c0a8330c1c18a8df11c06041c2a1908489bf137c7005417851637ca931cdf11f4b0a7c6f9426f87d20672007c1db00ba0e647d29033208e1f84007826e9f4b0024005926281e71bf40798301064a0c846f68def27f637ac69d8fa5066d48be1808319063637b46fa8227073209bc3de922ea82b18748e153f98b424e563b58dfea3e3047c8f8506d82b2379215bc30305b20cd483682b69fff16847ff483d907a34928f3c6531c01440e26180df1bfa474c0808de91a4a421e0bb8072a093440c6f950059be60a046f547fd8d320b5236cd3f91bd5062e8f787fd02fb1b646fd40ff80c603fc06e407580ea062c0abc17f1be501ee182830b1be2421c6f7407582fa01d40ab8dfc80eb0604032852b0a5214bc6fc8dfb1c06024c23e93791f2e01ec3a7866300ea479a0c5c193075a37b46928163072a02cc2938193075e0e9c1d58df502ae37f429584d71bf201cc98b878f0c7e4e520abc15502ae4014080818aa00b055c0328163072a41246928193075a0ebc1d38ded200a37e42409413a1c6504626e8e00a72b404c9ca5005816602f429384cf0a6214e46fd8e03012603741918def044e09a4802807280f7149c049852b0a5a14bc6fc8dff1c0611f425c807b1f254f0e6f983ad1bd942be0f8815a90a34d84700471184460c14295806101e6153c2a48dff1bf6022c3888de903a617d4424885109964f0a388c08b0a5601842658711108a40c47fe903304d207740ec83951bca42bc6f347118e22380241ec4cb1be203cc01c80710f1e20f49f88e030a9e15246ff8dfb0b3640fa913c2d91bdd3ffe0b08de49fdf14dc7f78dfe8e2311cc298903f095e1c447018643051e37b2388d4110b3e37940f180fd02fa056c94d815f244e006c6f38395063a0ca419183270e2237c46fa8def1bda37f407982271ffd50462a7859b1bfd503e0768070a81b0c1c6fa540b9be20a746f9433785b20cdaa04c3ad1be5501e2a385c4a80b0ea46f946d780be1eb47cf884f002613ea1fcc3f90192059c19082e90f720d6c34c86f10df61b5c7014db7811236daa01cdef280346c46f3439b84da22c4809800107354fee84d93faa7ff190c29c90310fc212bc9fec0130049426e0798313099a35c27f7c5310a56) (ReplayFast.packedGroup 6 0x78c6644155800e37d40aa8df307564f9a0aac52700f637b402f811d1bce021c00180bf0f5640cc3d687cb1ffa40c4427826f1c0605542a2853d1bf237f432193fd060f149c26584ae82ab04746f380870006149c03d8ded00be02fc3e587ad109e09bc7019033206203240038df50216006c0168dfb060e0b541f38db51bfe152c2a08df91bfa190c239907b095e349426193ed02aa0202183cdfb0a4e021c001805f0f5a213c34c83010b8237fc2a58df908e613da180c52709f109be293810b005a15342a785491bf237fc6fd85c11b6a11cc180400780f637b402f811d1bce021c08f8003021600b420e81d7000e060418987cb04de149c2a6854f0a921eb46fc8dff1bf6213c2e08db508e60fa418684fa84df0c4c3e58007030204746f381d7083a01ec6f680870242047c001802d04de18fc32c8df9076637bc18383970d321ab46ff8dfb0a6e170436b43b383ae000c085802f044e0fa46db8d3b033a14c43ef85b91bf640d4283869905750e5e18386ab076509be01380210022037418987cb000e060408e8de703ae107403d8ded0242047c085802f005a0e5c27084071bf6136c1838f951bde16e41374407805e001c2708181023a379c0eb807b1bda047c09080270042004406e839706261f2c20e810b005a101c1838def07d216fc0ce440780be1a643b287350d56101a270c007030204746f380870006075c03d8ded00be00bc08f8121004e008400880dd072e1eb442783130f961074085802d1bfe13846fd85c11b6a0fa46f783070d3213d627d847307e913866f3819909b7017c34c86ad080f338c6f74397872e37fc29b83f5a83637e21cbd41b1bf214ac6fe83970a6237ea1cbc56f07e90c4e0038181023a379c0eb807b1bda017c0438121023e000c05f83130a5614a46fc8dfb0cb24de2189c02f023e04840038795023a379c0eb8087000601ec6f6805f030202fc01380210022149c06e83971bfe20043f1841d005a37f48e9909d1bd237c422383390df60c4c6fc85311bf60fd431f8d3b1bde1ab418343f58df20ed635483b38eca1cd21cbc52d0a6e37e4189c659220648e20c0c021004e004406f80d101ba150c6fe4007823a379c03d8ded0042009c0088e03000e037c06880dd1bfa14fc2a0853d1bf237fc6fd85c10b360602186c699060e37ba0c0d1ef10862292003ce03062604746f380870006075c03d8ded00be0d343d6884f0f56218401780071bfe06043218df91c024de425e83bf1bf6136c6fe85c109ea37da0c0c0030dbe1a641864007869a00bc8878df91be601ec6f6864300be04746f380870006075c819879320620e5c9be816303024fa40038d24872f01ec6f68643023a379c043800303ae0e5a1a6c5390a6a50d46fc43138e960c4a186c11d1bce075c20e807b1bda047c001802d06190c4e31f8e03023a379c0eb841d00f637b4090811f000600b439a861d061b0c1c6f78db7005e008401380110a5e14e46fe8df91e22438a183c2d524860b3a03dd4090242047c016827f00f637e405cc65d0cca1cd203dc121023e00b413f80b71c0604746f380030172505c692830700f607646ff85411bfa0c2ea1093f0860f03aca12430189f60f9c3fe407b816e505c6928e030a720184043807b007102e6a1380270042004406e80df0242047c016827f016e380c29c8061023a379c043800300f602e401ccfed0072401205cc0270042004406e81d9039a37fc6f491d323c24fc203dc01102c6057a001c30100f602e4701802d00060c1c377827e860f000ca108df1060e5012184c02f0cc6506a05cc0b900050ba635e912e80f7000c03d8e0301730c24a12407b80060c04085802d00f6150c2a6854f0a9237f46fc8dff1bf602e413f839509960ba46f285a11e923e7481f42e9805a000c18080b904fe047409083b5076637d48ff830c81731bd403dc00306020084013802d0022037403d82d51bde0c0c6f891e706ae1be203dc0270602008400880dd000600bc00d802d259a01ec05b827f0df20d5c21c940d1be102de32d866080f700bc013802100364b341f380030602042c01681210b1204946f285071bce37ec03d863f0cc637e4058883f272902c6921870f080d01ee13f8439248a418a001c0b10602042c017801b0042009c01680111bda0c4c18883050616380c6fa8df11bde01ec6fe80b71b5e03fc6f48d2500060f9c96683fd07ea379c05c82cf0f720cfc6f5876b0df200e46ff85f505d204842c48de50a0e05ac6fd906f0f2236d2174c0bd0cb237e42668dd6817337b41888df50626380c9ca8ded061637bc1898e030d5a37ec34c83111bea000c1fe8de707ce02f408585c11b6a1f3c42784f8800737b41828df10022009c18080b701fe34941888df5004236bc6f480dd00f637f41858def0626380c05e80b1005e00b416a8fb1069a110c1b8876b09c21bbc6ff8121283637940018df8816f37b41898e030a9237ec2a68df908e6153c6ff830b1bde0c146f883111bea02e405b8301021600b437882cf05aa0ba41f383fd1bd6379c1118db50f921df401c942c80f70c4c70180110a8601ea270c7670d561cd226fc76d0e521aba213c1df27ce0eac6fa43bf89ba438a140c52f0a7214d46fe8df91bf6024c44a406b9bd2073c1ca80df018237c4008806b02d604246f983a91bea50642238427104a))) (q (q (ReplayFast.packedGroup 6 0x840138011060e004c06f80d12862066c06e8dfd1be20e642a0853d1bea37cc6ff8dfb08aa433441f401380de37e429c93ef1bda190c0038de503aa021c02e80030f561eb47fe884706720e1c6f88313004a34940098005096605247f64387800e37949f78ded1be601bc6fc853903aa000c043805d0f563ff43218291248237aa19cc06f1bf214e40038de503aa000c04393ef1bda190c458430780de37e429c93ef1bda190c0038de503aa021c00183951162066e0378df9000e37940858021004e004406f80d101ba37f42a0853d1bfe37046fd417f8a6e4e520aac06f1bf2001c6f2808703aa042c001859f208d01be0bf819b10a234940bf863f00de0e540038de5005e0e640aa8df51be602bc0ee81cf03aa05146ff8de91bce152c22b8123024a46c46f78d3b20261e3c183807282ab00bc01380071bca01bc1cc8df5000605fc31f815510a2349413b8395002237cc19c8df108aa110c44a8dfd01a201746db8def2362379c0438f9f0f461eac11184c310c237ac1fc84b886732144692815502fe18fc001802f28620ce42a684b9098626543d14339800650c40aa817f0c7e36dc6f780071bca01bc1cc8df5072a380c700838704420ce4043844528010e1e701802f0dfa0efc6fe4339a862088419c800b070e1ffa13bc31b064237c46f794311b6d055603780071bca09dc6fe852f0a5a380c6ff81551bda12be1cc814e84ef00bc2938276880f37d48e28dee87eb001c6f28021004e004487b81071bea42141cc8dec87671bf49f2439781a215620bfc02f0982001c6f280030216149c2a585450a7e37fc6fd8dfd03ba022c068817f060221020bfc0071bca152c2ce8dfe80df001c6f28003021601bc293854b0a8a14fc6ff8dfb1bfa077404580d10b3a411a037c02f0972001c261817f1f361e544288d25072e37b40378df123aa50c403941558a5e0552037c01100de0c641408154872f2144692817f1f361e543df8ffd0986000c1a683971be202cc03743978986000c184c30900e10d365138309800a09a20bfc0071bca0d346fa8309017607546f38123024a05fc6f68397282237f21cbc06f1be2000c01784c10c7e19641368e030fce1bf436e417f864a05fa184c0071bca042c184434d800e379408581db06130534180c8512865047e4ca88b080df001c6f2805d000600bc037831906360c5c6f68df51bde076c044811f206603446fe8277a82212e2100c7bd0fa901be0038de50006042c0178021004e004406e80ff01be040c6928de902d6073c0a690171f36021c00087951bce01bc0918125060d05fe0138021002203740038de5005e07740e781d51bfe37a46f39135024602e426041558612380a08fc7e121961f5208ec7c90fc2089c1cc8268800f00bc13b8e03023e0fd400382771c060c746f8811d1bce0ca46fa83231bde0fa4a188155021637cc70082a31a4a0c040b193e902fe01cc6f4878f0f2a111c3e287d70402175c0ce4301800e09dc70183271bda0c041918def1fea0e54008815e8603001c13b8e03064e37b402f811d1bce0ca46fa83231bde0fa4113831d1be250c40aa80db010e000c085802f0fbe1f8481a87c720660aec0ce85310d320c0208fc00704ee380c1938ded064637bc113831d1be250c41948df501b604746f38121023e000c31f86591bf20ecc3e6826a84ef001c13b8df1062e0c646f78ded069a1f7c1cb863f1a750e5e1a687df000e09dc6f883191bda0c5c6f7822726de001c06d802f09810d3608e8de7000e09dc6f8831b1bea0c5c6f783e9063237b4113815501b6000c085802f206a1f1c15d819d0d321a6c180c5b90a0e37ea13bc3011bda2144692805b023a379c00383251bea0c7c6f79431021609dc1a68dca862750c432192490db10c1e26186551c0105463d190770c7e00ec0a84301805e0c0429785391bfa504c6fc4301a86250b40aa805f023a379c04380032066001c06d802f060237e426793fe8603130425c863f09861e8a0aac00701b6031c08e8de70242047c001802f0042009c05781d903ae37fc6fa8f9310a20c947018d251bda0c1c6fc80bf899e35c2003c121023e00bc0aa8007060e37e203dcdfb0c7e4de2003c0bf1c06009c010801102aa037406f80071bea01ec6f6811d1bce000c3218539062637a40e683008627037c42891d3061b132c6b88d24860f13043a587350c9a3802180c08711624ddc1ca93ec817f009c010801102aa037406f80071bea01ec6f6805f023a379c0438121023e000c085802f005a1d9c3b587351bfe07641378dfb0a6647ac2e080bf0f561eb43fd87cb1ffa213c6da83e706020b546f78db71fea18fc1ca86f908861bec2228345067237c2180c6990c3a13d2137c6a90331078e1d58df282ab01ec6f681e302aa37bc293805f023a379c043800304de37e42a585450a9a37fc6fd8e0303b2170434d87ad109e0c02137c26f1bfa01ec6f681e302aa37bc293805f023a379c0438003060e380c2a785491bfe37ec0ec85c10f490c1e1138527023a379c00180250c861f9c6db884703b20c1c6ff84730a8e37ea137c1e302aa37bc29380c9000e37d403d8ded023a379c00180270a7e43042a08df91c0637fc32181d91b6d078e03d8ded023a379c09080d1030237f4701853f0a8214f46fc8dff0baa37ec32185c110a234940758df10b36) (ReplayFast.packedGroup 6 0xc240b180b281330cb4388883c80e350842a58df1098211d46fb803b08fa37ec26b854b01a201c442986fd1c02380c1938098816f0c14a18800300221e4c3f08073069a058c8ea80b3872a0562057cde503b641fa04cc79910aa1e3c41b8529221a37dc01d885308de420c27b86fb12a6380a037c4cf09aa37e46fb853f2219017e30b863a802737cc70094291c0201ac6f88df300de37a4a1887090022017c18282a3053234946f5822302ee444483783950f1e1e543f490130fae09ac05780990c7e37d43b582b71bfe37bc00988831bf502660bb8098815f50c41948df50133074484a406f820a50c43848543013202cc6f7878f0fd202bc6f6832700dd02ce4288d250a86000c00880b300e6058c0ad91d4816713542678df71bf2194488640af800600448098d3b1fea18fc1ca90bd1bca0e646fa832908ae1be434c8dc28133214469281050e12150c0088091064641448518069002e37946fc91d50b3e01cc848903f1bf6220c31f8509096101be00880670ca6436414286f91bde37ac34c91b680d73e9470040259f8e379a009c1d323d5001e6f48d2502d6001c0a780b30176019c9528dec800f003c0088007063a4272007c0030052006401580931bf638042988df90ca2137491d40079bd234946f880070a4e004406e800f1bda1dac0358df5088e34940b580b3017a4fcc7008deb0ca60cd47b79226801f17c40a74007864e0ca46f685f11be9000e017806f1bf2004c6f38123024a000c29385390a6e14c47018dff1bf617241da85068007004c6f380071bca000c0858021004e00440aa8dff033a003c0128e0302fe153c06e80991bfa474c85281011bd237c4692816b028d02660378df90996009470181551bfe214469280071bca000c02e819d001e066c0bf82012101009600781551bfe00840098de7004a37c48528dfd00de37e405b8ded0336000c428830c804b01bc6fc80b71bda190c0aa8dff001e066c0ce80071bca000c0108027004a073c6f488512266349484d8dfc801f067405b8ded00de37e40038de5000602640be8e030c86003c6fa831b064237c46f780f31a7637f43f388470315026606d819d016e37b40aa8dff00de37e40038de5021602bc06894311bfa37c41fa831d062e054c7018def0f7e190c04c417d833a02dc6f680071bca000c0858329064637d46f781db0732424a08ec29b1a4902de0038de500de37e42cf88511a4a02dc18c8df12862001c6f283251bea076c18f8def0112000c08e40b782aa37fc0098de7024a048c0038de50006042c016819b033a05f470180b702fe09fc1ca90470403076c0a7417d82fa505c692806f061637e20cec06f1bf2001c2cf8de482fb05546ff819b00de37e40038de50042009c0088dfd226615046f480dd039e0404692816b0b3e01bc6fc80071bca000c08588410f4e022c264817c83370084013801101be034406e85411bf905560aa8181a7de37b20aac1551be201bc6fc81811c06190c10080071bca004413b819d03360e541cc90491be908060378df9000e37940858317063637bc6fa839904023d2213bc0130346379a0cec06f1bf206047018643000e37940ee85a1000600920c0c1551be2001c6f281dd00de37e42d080131bce000c0858011063a06040bf9047033a0e541cc8de91bea11640d1844282ff004c6f3802f005a02240458def02fe37ea0cec1551be20c740c080071bca07740378df90b42000c085884102d64dec14e8d2482ab50b4a1880071bca07740378df90b42004c6f38003005e00b401286431c060554044808b1bde37ec191817f8a921ab416a81a90a0d05560038de5000607740378df90b42047608591d51081009689e93750965004e01280131c064fbc6f680071bca0754043806f1bf2000c0858021004e004418e8181023a037407f8103020e34946f48dfd02d614ac2e79017095e37fa08ec0131c06001c6f281d5010e01bc6fc805d0006149c2a4854f0a861eb46fd8dff1bfa211c08e40258026380c0038de503aa021c0378df900ba000c6f8943102aa1eb442380250a92153c2a18dfb1bfe37f408ec4730b42132c25640259be250c40038de503aa000c043805d02aa1eb44319069206a4fbc6f6811d1be60e646fa8395004a004c701876b1bfe05fc6f793ef1bda089c0378df9000e37942d080131c060754001802f0022177c2dc85c11bf6141c34c86a505760f9c22184510ec505fe0378df9000e37940098e031be204749f78ded073237d43b58dff0b4250c40ea8003010e01740aa87ad10c600bc2ef85b90b8237ec356850682ab001c6f293ef1bda04741cc8df50026380c037817f1bf104766f8802527de37b40378df9000e37940108027002204746fa81550a4e14ac7f780dd23a634944438de882ab37c408e8df52862004c70180071bca0754043806f1bf2000c08593f9208d0476012943127de37b40aa806f1bf2001c6f28021004e0044293852b01ba37f408091d31a4a17c46f44025a862004c70193ef1bda001c6f281d500de37e4001810b005e036c19483231bea37bc1cc83e9023a05540ce85310b7237ec379850680274fbc6f680071bca07540378df90006190c29c8013004a37c4a188339073209dc6fa4025802601bc6fc93ef1bda190c0038de5062e37bc2cf922e802701bc6fc93ef1bda190c0038de50216)) (q (ReplayFast.packedGroup 6 0x73c7044005801e037c4288d2500da01bc000800480d7115c6f9406180c237c401d806b000a01bc3cc8855001e000c6f281cf1bd2474c0ee8dff007601cc1d9839680e7003c0018de5039e37a48e9885109ae3492037c00f000637940e78de923a6037c4288d2509ae01ca002c0611be2000c6f2800f01be03244288d2500b621248198fed11fa1e3c3f0800500e609ac26184ab0c7e12fc6fc406b8006379400780df10a234940448087016a37bc6f380d52011018601d80031bca003c06f88511a4a040c6f481cf201237cc1ca84550026022404394028027000c6f2800f020637a40e781071bfa037c4288d2500b621243c780128077000c6fa800f01be214469293ef015e37b2012c0030601004e26b90868007000c0088161278600940098df9000600440ad800f10a200ec05f820d021100ee0128df1060a214469280131bf2000c008816102b601d400780df27d61de2012c0030022058401281e31be900960078003002205840ad8163072a037c4288d25004a37b418891111bd60a54700402580060044a0481608027000c008816102b601d40b18395001e037c06488511a4a004c6fe91d3020e37a40c98df1075a0eac1d783a71bda37d498b830503a218fc1cd4013800600440b0815b00ea0e5400780df0192214469284d7002637c40818de903260a1c1d583af074e37b46fa93170622074431f811e802721442a880030022056c007832d02ae0422007c0611bf200ec007854b017a37fa007c8511a4a003c8ea80611bf201ac9f78ded0076003c6f281db1bea00440ea8de7011e01a40ee8dff1f26380c70080131bfa1bf48e28def060a50c4012879710060cdc6f982991bd5003e0098dfd001e01846fc806900d64fbc6f6830510a23494001801102c2056c1ca8163004a1e3c8098ff504d209b46f780050c7e02449bc90d301ba37ec6fb83230166380a012c0131bfa01846fc88511a4a01aca18802500e637dc2618475097100ee0098dfd001e01846fc806b27de37b418288511a4a50c40378df70076134c83b8995011601ea037c00f00c237e403593ef1bda0c144288d252862016c23a806f2066022c6fd80990c7e26542618f96813301846fc808b1bf61514074406f80c237e403784b900de004c6fe800f00c237e403593ef1bda50c42a685451c0637ec37e808b097a18fc04c82211be901be4288d2500d64fbc6f684c3016d009601d84d3281d004e00980611bf214fc03488511a4a01ac9f78ded28620044085806f024647146f780250c7e13646fb803b01e621343c987e100da03447fa40f3821601846fc853f004a18fc25d846b01e637ec701801100d201bc09191c51bde1a6c00784f6824b073c6f4402581e637ec70180611bf214fc0088069021601bc09191c51bde1a6c9f78ded044e003c0358305000634ec3ef903510960aec1f384f90b72065c012406f81e637ec04580611bf214fc007806900d64fbc6f68305286200440378db70132101a037c06b27de37b4182943101e637ec04588511a4a003c0308df90a7e0544700863f00dd0266007806b27de37b418288511a4a50c402d800300223e7c4588005072a0e647f680991bc9048e6fa81df03a237fc6f490ed102e3e2a085c061282237e2079c0611bf2042c9f7801100c237e4034902500d60cb4079832b1bea14fc0078ded060a21446929431000618fc09184c309ba2654057816102a21d3c415943d1f4d048e0308f971bf103ce0308df90a7e01a44288d2500d64fbc6f68011238a37bc70084dd233618fc2848d3b1bee404c01d878f09aa289a007c0f3001e37f2085d411233503ce0858dff00d64fbc6f683052862214469280f3015e37d40308df900d214bc2948e031bf6024c7c9400f80c237e40078e030a6a37ec08ed4111f2d003e0858dff00d64fbc6f683052862214469280f3015e37d40308df900d2003c7c9410b80d64fbc6f683052862214469280f3015e37d40308df900d20044296853b0a6637f47018dfb06524092079c0030022056c001801100ea0582068c395000600440b1814520d902fe32180d080c301846fe80bf01a3004c70140bf90a2349403593ef1bda0c14a1880be80c3129c03593ef1bda0c144288d252862004484d8061099a14ac70187790c7e38040688def01220c8c06e80651bca03cc085808b117237ec34988828217016c424903320ee42043c787e1000a01cc0a4826881e7076c0858df481a34fbc6f688511a4a01ac84d8e03094e01840688df5065203cc0858de52216023c6f381d92729042e0ee939481e74fbc6f68227011214ac4288d25099a01ac182943100b6000c0088849206642043c787e100e609a40b1814901e503469f78ded044e022429588511a4a133403583052862016c001801101a22124819878f0fc201cc1348163073203ce0ad8de481a3214469284cd00d64fbc6f683052862000c00881db1bca034413490130f1e01cc0b1815a81a3076c6f2839527e902f66f9842703ba3792035c06b1be102ce269885308de503c367878f106e13da04cc16302b101866fc8ded00c237ac04c8e03213650b2030c30500c20344293800300224fec70185490a9e37ec6ff808b08e6132c05987ab109240cc7fe878f206238042568fff072a0c2408e40b3800600440ee8de510a2166c692903f108a211c7fe879900e6) (q (ReplayFast.packedGroup 6 0x9fe3008551044a09fc3008605146e257c4b18313061a3df45e8430d92c6257c51b86050c020c4c3b687371ce20c32189c54300210c364d0860484ff2f3c6ed87710ee62f4439b86cd04fd0896112915a860f4d7c4428f7085430c9c15642258ad60892132c43f246d089630486c30bc21ebc2454099882602620ecc73904c6121c7bd88a126c6227a0e5c24324e105e63158e3b0619052e3a691ec82874eec38e414183b2381470340e18286487458480e10e8231f2070d21d16120c1c57a835f01c2049c82e8805102249a4592841f02860e7c0a0839c8207040c10f4143966a4c7c90e8b0901c20c1c57a835f024e29a482e880510223efc20f875f16490386861830715ea4874584835f024e202490e8b09162a19fc59e87410d162cec3068691167e0c1c57a835f024e242407083a1073e099c20e8143164a108c1bf830b1016203412287c310ee1e1c3c486cd0c8a1c0437f84470a56507c0bc927b14d1050e485890707c24cb2070d21d16122c541838127062603840a0842d1649050633f8b3d04ca099c1cc868b167618343488b3f15ea0d7c482890906fe0c2c405880f100e091443688770f0e20bc314844b089203bc0e781410da641a459a867f167a1a2c59d89051212052c3bd84710441050613282670e82050a070d21d161219fc59e826504ce0e640a087410d162cec3068691167e0c1c57a835f024e241448480e1164a0dfc185880b100e091443688770f0e20bc314844b089203bc0e787c30d9a050e32286ff08da14ac0a1900f0296072a070c261162a1a2c59d921d16120c1c57a83e1081211842318225054206e41228dbd01c2390a189d21d161219fc59e868b167618341838127062503869c980e120c90c4e3a08af506be0e7420e837f10161f0c43b86cd0c8d0c461658238861b0d841c0430ba04e4692184c3d30e921a2c3ae430787b63e32182c4190791077e0ef877086031e1c92f42dd8d7a44fa16ac42d03be4aca02fc6bb00bd0ade1b1889685031ce413fc8390dfd09de3c3880a84db1a847e4426b848621a440393c70c5509a6999921310f908be0e481c1081e4c02113c34526ad08967758f0107323a42111c67f0eb6066c0ce866a8443183439f8726841b0d846a842018e96178c37a876c83c7126431e41df88c611849a3876e83b302547028e8d05be3a620e9c4810971067619290f882ff388c71e8e131c92386c0bf8e32833719fc94541938dc6354a0c5c74b0ee10606853877082ff03bc22383e90fd505f602a8051038d05d615a92ec82d70f6409c858f0e6616142c3838e82c31a7c90483ea82b31af494e415780620b34169832308b5055628290fe82a719e49a8415187fa171a0a7c1f3102d053635f82c3081a0bf20a3c6e30edd05162c29320824b0d0c9de4123a69e431c8b4848f216d047e362834f0e39047637390f0821301e439d8cc4817707d48d340798e7602ec0848ba50e7a2fe439b876f0e7233243b685e504f20f1408e8ac913ea27cc2f1843f01ba01e410c8139032504761b283bd02c6056c08b91b2821302ec39d873919921cf45fc92af198e1cdc3b784390eda17942f1843f0211042e1a482a8821327d44f9924b19962d0a079c41b038503a613c8e0a817f3cfc79183e91da102f62b5871c81771cec05d80bd198a40a437b86f5017e1cec4f989f5192e03a43b58441149103a639b87710bca1cec4f989f50ac2182489c8fdb092e171428f40d58ec248c2068c40f07fd02fe37b873b0e7a1cdc05f80d117f227cc4fa844105c503463b885e513e627d417140bf8dea1bdc39d86010bca27cc4fa80dd0b6a182410c8ac8817b1cec39c8cc881771cec39c86ef1991003e0078e411c4e0b6471c40b98aca149205bc1ed264902d61b692f28167125c29240af815e395c0ba8d5e815f05bc0b48d4881330d3c230407b8c1a4d9203ac5db27720372039d2671af501c636786fe80df1b2431d406d8d9a368a035c41922b1018635d82cb091e440202dc6bf05861ad201dc0330c4a0b2c282910480731af436582b2804b1b2c883401186524792007c00f1e420b7477f400f85be0b6c77b400783d64baa002c31d0e1a0d6a001c1811be6000c1828df1053e3802001c003001e037c4288d25000a001c8e9852d0a5e00e46ff8e031bda02bc0a74007800a2144008800f0212001c6fd8025023a37e2003c0031bca214429a8533000d004600280bb0006379400780df018e21446928011020e040c1408dfd1bd2380c296803902d637fc6f6876b254a37d201cc0251bf22144692852d0a5e37fc701866300e100960018de5001e214429585390a6e37f48e980079c06001c6ff401386ce0e42002c0250006379401c81250072000c6f281dd1bfe00ec0028ded00c2004c02d83b100d637e400791d310a234949f893e480d7003c8e980031bca07746ff81d51bce21446928071226a02e202dc00f007201bc3c787e9000637940ea8de7007600146f68061002637c406f80c710a23494008806b1bde016c802406b842646c202dc225056d00e601d80051bda018400780df10a2349402d803880c3000c6f2800f01be031c4288d250022022404380b5000200246f78de700da08bc1fe878f235e377c3db86bf029a3a3c22990e4800b000c4288d2523aa00ec0018de510a234940308445000a1e5403587d71bd2) (ReplayFast.packedGroup 6 0x1b343a988a1100e227c03480670cae3b8c4f4860b20c24e9c3c1459b8e7a1d4c44f88a110f6005c37e865713d2183c83090410b761e0a2cbc017265225d439e835f00b23f9c0938753115220d4032806321ba113a275d3290042005c4ba83d9128213ac29bc23b279113ae0108017265225d41ec894106be1cf426dcfe7095b049c6a143b580d2018c93542ff890e45ba156c41b01561b2c17f426780d2018c1318917270d063e0348063092e13a2010c18f00d2018c133902b1f1a008493c88f5031e236439d8487093a238c13188e90cae41844754267a4f228820a5c60d240d0086156826700b2019403180af024e0084961814a8043019403180af024e499c01092530b5a25da010c021029716b44a3402182c6019c01083b520ba0dfc4b6835d02950ed60338065100e20bc2d6844b12ee10741db42ad9f1a063c033806514120ab44c483b51fb50ab6061816300ca018c03980af024e099c7c68967031e01a4033835f1f8a1d0c0a488051d423a542cb859b0f063a9432084ad14a21a04277426780ca018c09f80ae832304fc20c85930e660e320c7c0591f1a3c6c00b806700ca063c1db841d0322276439d81f522bd06460328063032201cc46a418f9f1a3c6c00b818f03bb23542d689d8831f005c4ba806500c6063c0938f8d1e361cf409c92c11281016602c89ac81db22cc6d9405989b6016499789d280b303b434689bd00b227340ee89c30c1a40e403184db00ce08ec15282670c52121c196873900d213a42a8938684cf1ce47bb40ed80b227340ee89c309b6034c061806900ce018c07682ad04760cb41ad8255137a4694434888b240a1c1a0eec059139a136c034806700ca018c340866b1a721b34156832d2512274c0ee901112e1077639e833480b326b402c9211138503b626d806700c60aaa02cc9ad0d26016426d806900ce170202cc4db00ce019402c8971076e1dac4d889ad09d616947ae809680b326b426184db116e01a4033806500c60164326876b0d260ab4386865b04ce3d3c7a68f4b1d4e37240ee85a10a6e03b4840465b80ce3c4a326c9ad09b61a4c0338065269113ae4d689d309b61a3c4fb875889b726b426d89cd2422270c32d84db139a26b403480630d2619744de864d1f5e13aa326c4db0c9a273232ec4db139a394c4d6465ba632274a26dc4db136119462b2809689b726b498c89d30e761d4c45387871142194403185a50b5a025c46885e107a20f644db8971127615f41af88970c16196c4e38a310c1e18442a889bd138619d426d465b935a28344e1860d137a196624e846c8ca3194432c85d7136d19667f189ac8caf01a403386558c3a1bbc7714651812e3ab44d6464d8ace26b2205c40b21e918e6165840485ab102421692d905a90bc61788de311be3d9a30acb450b522ce22fec6af0d6a0c8c9c042f185e244946ee45f3a61211222f8c6c71a89177e21c81468bbb02140458e1483b718240f3860083ab1dc430283130c01073e39c8eee839b07340ea81cf03b63aca0e6c5dd039a075c74345dd9cf239ca2eac40d058640b22e7c08d05ea24422e4c0911ad115e606280d90af117161e083cd215d17067a8926f1e2516fe3b793470ee116de55c8cb50b4e2b1a2cfc42d26ad01ae39985850b0e3c24035459d95722b5465085b119b1162605586cb1e6915861608625262915663c0905c8a8b10fc9aa454183a619c2299c9c50e5e434227bc19509ed14c631282388a5b175c541452b883e20641f64527883e3f4227dc67b08a113e633e845089ef26e422544f583ca0602270c16d1a7d136e03484ef13591366124825300650fb620f83ec89a73b047588ebf1cea221c6b644bf8c2e1a2c31c41378dde470a095c12b026e00ca25dc4430ee90c4e082831289670b741cb44b18d82406a257c415256112b60f39108894f1ae4372448f8d8e45c2228c451102d0c7e365831e80f317b403c4005820e001223ec3d921f911d6361939688e70f2c8a2446f8c3a4e72236c6171fe511ae35c8a2c88c31aec88041e9810a383a0d5c1e90355115e20792dc88a70dc491f4451a4aa301a213d0b525ad101e35c92d287f3102495e43f586de478a05bc5c9016d0fa602a8fd2830f061c02443c9881e106c95343bf82da373a1dac72b124d0ece1d984cf0996131c6e843b3876613542688dd887673d6426b8dcc87634a347a343af827a04bc3ce43ad8d8e159424c851c865f0cbc36a8700874f1b3495743a1865a1544383439d8ba606dc290439b883e08921cbd15305650e467ed872b1f750e3e36384a120324a1c397861b0b263ca479b438189424892105cbad04162f0c2d3838115150e1e1e581de87030d141058bb886cf179c88943658fee0b9a1a7c68109e10d360ca85d2868b160c7e4434384fa08e2105cbad06862e7c1058bd124f616ac545434384164c645e8422586c63efa091c68d0245082e10585e10bc617944af89631f0a2c041128b91042e10543b186c71792069c1a18431068211921a1c415042e3eca19cc8a30ea508961128bcf175a1cec3a988a711521e1c41a83379ee607f42a8891a866b41e43a9432b8c2a434218fc4990d1a39320f1c68d03c50c3613c8f2484ff18048b7850922cd082e4af8963146e1814300827f1722086c1058a8b175a0c3421883130ac23df45cf85b517a10c366ed85ad17a1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b8c38c86570bca178c7da465b8c3a4ce232bc6e30c0e209c3b6874d2399194620f90e08c9b1af46d64641868e0ab21c3c017085e0e1a31fc7f710da3dac31582b10c161ac2317c211234d0bf636580ab05f9174613c846e8b83005c2ed91431dd9137e00b86b90dc61c541c28efb09be1abc87b8729028d16ee30e86ef0d6d16de3a592ba8b3b1834800405b858644c402d4597809e164a2b8d2b501f20d6a277c58322fd13b644591e8835329fc1218abe8077005c8be81a9007513ae35f9150891b1d1424644b1802e197a13fc5e104fd123600b85e10ba207542f0876c8717005c1c54483816e1aba23cd1e906624cd220bc1fd262647a21edc6bd24450ed62db859c80db0ac403643858d72353217bc3df08cd0a0635e8f8084a310bc187411b857e02ac08d84790906449a08dc017081e115c01983fd023507de377921e83bb4bd40e4418f8d8e1492096c017027604b2034c11702b5018e8f8815a802f018c00b83e11f1a018a032c6111cd9018e0c7806500d2018c0ee902b1441077624b818f9e36063c032c01700ca018c45d418f83ba16d42d488d881a7467415940c39af205bc74140979a5a05bc0a040679a961d5a02cc6cf23d1011620792768047022c0438e7c80431b247c140178042005c02c8045012e019c14f818f0046279c14c80d3018615444ec873b270e0cc40fb4023808a019c01186950d0223a452885ad13f9063e4f586811499034e33f868113dd030e00b804500ce034c06189fd0d022762069c6770d1a279a061c0670ea2025c06180d300ce1a0402280230b5a23a2069c6970cae27a2061c0670e76011401180c30b5a2352061c06900c613a424390610d0228d2033c023002e01a403180d300ce13bc0ee406781a601a403380c3012e1d2c32b924f0cd61b3400b80630aa2063c12889d9140227e427686ff090e4d12128c02300d2018c39d85ad11aa23ac24688e2831f008c47785ad1409034e03490c30046005c03189ef11ea282427785a70ca1030e022801713ce018c03484ef21861594528802305ee23a204bc045002e01a4031809724aa22b44f34097802e19f434989e6808b0e148618385031e0114011801700b2034c061806500c627bc47a8a4304a20ed40fc809705020d6c6d88d5c84a3018c0348021002e27bc277855109da121c306802300ce0f6c154823b04a20f944b3820d24a6269a1edc32d069629748c88706876b290c306806300d2005c4f784ef01a6030c03383b5223e0aa21daca431262018c034801713de13bc276848700b208ec317886f106a07f42b38a5c870b063c022802300420164034806500c60e141ed88f514861a4c14f860d14ba105c4988db10769105e0108299053e0ab21edc69507090ed62588d5d211e20bc2a8886922da13a21c2c18f008a008400b8f1b13c60f6c1e9829f053225044ba835f24e2090c0fbc2ad120d063e022818f0d1a1a2c78d418f80d2018c4bd804521863c6a022c0230042005c39c8045070a07dc3a988a9106a063c46a89e3076a105c1488255096244da20bc06700c634cc154841713d10ed60108299002e14cc4f1418f808a008c1da818f0d1a238a0c7c3b50d1a1ce4022838503ee00843a988a9106a0ed414f84b1031e2472258c05900ca018c1988d5d03f9063e39c8753114e1e1c0c785510dfe1b3c20d8a390d7e1d8a20bc32d01a10e160228017082e0e144f184b1246a4a1a20bc0450046005c258841711aa127447144b18d261a1c4f14417882e0a0417b4417802e12844f1428180d2018c2b841f7802e01a403189eb147a1a344bd4045808a07dc14043c5883e48f47b8438580d2018c34984ec85033ebc00b84b113d625049258907252e008c2b58a2083ef18347bd88a110d201140fb806900c63ebc14084e90aca0bde2d980968503005c4f586c3004216541c2876284cf04fc2ca41f7804601a403188d511de1a4c8b684ec808b01640108f7b115220d4450881b10d2183431387510c7e008c034806700c61bec8d286290476121c02283e503ee0cb419882a90d2e13a42a882810d9e099c45e88eb1192105c19986bf05ee232a133c5ad121a280435f934c83ef1ce4011801704ce0772022c05900423dec45088690c1a18a48d280450476229c3c3832f0df622a441a86270ea218fc011801700d2019c03184eb1172235434b83c505522504196823f0892113c38081f703a21b4c83b8da111223772275cf7b114221a43068629090e12c62588023144112c603480632055008e01083d10045034639c85ba806f1b3c10540238042005c994802307c627ba011c0212652165c2758017265225d40698063004600dc34380d104aa0d2c7ab40d189d64ca400b897501a200dc00b89d90b4a025c2b584b081a30084994801712ea13ac01b805901a6008c19682912716394416787310b8220bc224841d083e03444c645c1a652005c4ba84eb006e201c2568fc4806f0d7c37d873d002e019c03189e30ea64f2492588a10476241c403834b055219f44f385c1006e27a22e0c73d00b21d4c450881b279208ec00b86990666263420f8f710f0a40ec9e04037a0c24e9c01b45bb8d9e0cd22cdc6cd23d113ae994802109d6165e1ec894089d7005c99489750e7a27ac27589e30ea6229c3c3875100ce018c1af8d0f1fce08ec0208597065a0aa434b859b0dfe) (ReplayFast.packedGroup 6 0x3ca480583692341081e3a28ddb0f7206020c3c3dd04d901ae20c813f0b1e165428a851b0c02171c0e34019803201ac4f889e525f64f7c4a2841b08f1037e282864c81970d84293406b80d600640c383b5026a3f247ee85950b0e121c06f80cb0407080c92586150b4a2cd2101d2f91731061e00c8cb902bf32b42d28c9a8227469c7e082ac81ff4b9c5cc40f7995e175c65240eb86c249c206fc41b0156080a065cc351746083405fc15f1745027620d82fc800f0604003877080bb4a6c07b403586ee074a00cc7b70f4e006409382a5013a032c2f2812f02b604f43d6805d0e9a48dc0758035018e4d5418e83270de602041e082a906ba08ec10391151a1e330201ac7b70f4e032c00c8127054a027402e80eb0bc217940978fc702b6178c38380df076e3cfc7538d91006a02fc60f40df8bca049c15285e301ba17843a6812f1f8e04f407f83a504e21a8406f40ff8bca049c15285e30bc21c1c3a6812f0f4e056c09e83c106de097c07f82a9030e19da07fc5e5024e0a94355867681d748dc3d385e5025e056c09e86970ca64edc39988890e2101763db87a70032049c152809d019617842f2812f1f8e056c09e85e307ca0a9c79f8ea71da201742808113006a031c9aa808121da37247a580ff1ea214e41508f6f06323c8c79980eb1b950a869a48f1324de2fc207fc31d054100d62f686d901ba3b842238f3301fe03e46e480351c8d0a9e3d387b707ca006409382a5013a032c2f085e5025e3f1c0ad813d0bc61eb434b8f8726aa0ebc3b787070db2037432986ef05a20a9c39986a1047208ec14d8073158e3f9453f42a78dde178432583771f2a127a152c99113e2276c4a283610e763f9a04ec0cb0bca178c04e843f0db20b8c3044207974640e45ce40df8e6a12c477e849e813b032c3b58769003204f42f285e30f4e1edc1f2819d0886031c18d8081054e04bc34b83af0a820a9439a837707d1006606587b70f5a006410385a10032037c06587a705e602720a2c72f02890bce3a685e504ea163c397873300c60f0204ec74d0bca178c3d386d901ba163c39787330b0e16141178063013a0f04138803281bf352c3d387b700320f943d680cb05e60c949be82070ede037c379832706464d247918bd717e60ad45844325811e024405f899081bf00643d687b70f4e032c1f282f326fa17942f185ed0db2037406f8e691d4e3cfc770850102ca435c2238a9f14fe2a4c020865085e7081c34b93550b4217942f18324840f17942f085e30836081c708858f0e561dbc193832305e5006606585e50bc2178c3db87950f821efc21f82070f8a00a40488019011a242c12f8f028f8b10fc192c3250b1d1efe34b82790f7d1f063ca80cb0bca178c3d3819d0886031c18d82a70f7f1dac3b486970b1e150639787330a810bce20d858f0e5e1ccc2c29301038e0bcc05282390e4d1e5606585e50bc2178c3d387b70f5a0f9421f82070b1e0c942d0c9f1128a11e6925890a864b1b6406e80a1045d081e20d8e110e0d057e1218b4081971e9c3db80cb03161dc43b9869723be1cac3a683e51e7e3d3c7a583251d4e47d40af9371236a035c06c82070b26070428b8794864b14042d08c29083e2fa2065c3251bc2032a192c0cb08361074192874d0eda1b3423c87bf064b032c20d841d0f4e1edc1f29257064a4f7406b80d903ca001c3ca80470aa239745588ac5266e29a2065c763019610743d387b7064a1d343b686cd1f0a1f0423cc9af13da11e448547c18ec61e9c06587b7064a1efe3a687bd83aa1db2192c3e50649032e06580d701b207ac0f287950a324e6a192c18108863e1c063832506360a9a3dcc1eb25bd1ede9ef806b827e01ac2c747ad8f4e1e8e65c87a3157d1e9e972813504221e962ca85170c111e8e2d68c9a81e725f422580f308911e7628d85948f3732b42eb8ca28f33369438dc3530ef5164691085e50e350d36279834c802f005c2c845c9802e172216ac01705a9075600b81d487d3005c1f4406b802e01aa2dfc0170b7d136600b84d88257005c09543af802e0eba189c0170625077e00b81de8287005c0a1438f802e0e3a3cbc0171f6905ae00b816a80c3005c0304795802e45923c9c0170f39054e00b8152844f005c1134075802e01d208ec01702391e4600b90248f1f005c9544011802e00423c4c0171d091e0e00b8c988efb005c8b4477b802e42623bcc017271119ce00b86728eef005c9cc4775802e3d7a3b3c0171ea91d7e00b9302867b005c19e475d802e4d0a3acc01720451cde00b91608247005c0914457802e115a23bc01708ed1c9e00b91728e37005c38d4369802e0da2171c01705c51c4600b91c88e0f005c6654701802e3c4237ec01725991b9600b91c48dbf005c8a3433f802e0cfa36ec01722711b6600b915c8daf005c8a146d5802e44ca35bc0171f251aae00b909c81bb005c06e4033802e00ca350c0171ee919ee65e8ed517ed19e611d91d88cef005c8544675a2a60b740d3423384663da20aac6c30dc614140aa8159046e1ca4332c321028d198e7cb86708cc3005c3a687710882286a0bcc24302f1197e1b182250e8640ba0b0c2b502c10bee22482b1065a0bea1c3c74d070d197600b874b04024e22079c195066207d40798b3a826704cc8d342b796ea2e541b1841f0e820adc4098fbe8caf005c774856b0d86)) (q (ReplayFast.packedGroup 6 0x1b3429f4117822e42ba249c619092519ae94d80b50781119e36a84668927124c8e545c58e9a0ee42e29218855f014402a81c883e307c41e042a9855e0ea41544663887e1bb491b425984b214ca08fc6c7023d197e25084608caf163431e85850ca7161c30f41238be204bc091464d8b0a1632325c6c91f41187e12d824d00650c5e7d384e6859f0b3c18b8e2c8c2b12749124313a6f2147a08fc4a1233d02669ae811f062602622b7c56f0abe0372300c355232917863a684410bca1dc22dfc13504221e9c2ca92ad0c1110ae204842b1b2d168620a9052846f08dc359459fa40232c22c8c6a10e6915ee3b0871c8aeb1a843c145638ac615d406e4559887e037229fc7610e2d10d621a843701b914e62d685b51851149e293858f0b1a124409545278b0a1a84095850b8946165225bc72f075e163a25ac66b0cd2152c30f43cd8d863eda0e9c53f03a50f0e90c854f1aa50aae1e1936a84a30f3412840e981d20aaa10ec21d07960d4c233449f86da103c9408439275d011621c8044891b1bdc37a80dc890704bc01943bd825e005a085c07d021503a607484b504f21d3c03b807d0e220ee41de843f221503a625b86f501d1102e206895c87d30cb41f4440187be3c7a1f4c41d03550e860b290d6817b1b0c05e42f784360bda15bc3470355089605583a08357085c9ab418d8422070c0d5818c8353198c89740b1846a0b4a03ac36d03e207b405883c08027004c991807481ff1e5c36180fe82c3107c0b040ff8e8a1a4409280ff0e3903de2f48ddb03d61e7a05fc6e30d72051c413872d0e52120c200407580ea4f840094075817e03dc65c8225158e004c15b8ba301a627c413f81a9194232ac03a81270afa1d343a5867a856f02fc07b82251f862b1a0d4c58f0e5601d205fc0f71972089456380130352123465a8f85017e2e8c09a8c3506c2175c655858302aa164c63b8cc08353089407b87a7158d01d6104807481a7480c06940f7835203dc00980d32406004a0d4c0f702be0adc00980f72406089446b8a69081606a481c859115810ade07b822502be2afa03aca2b00e908262f2820882bf103c15b40ff8ade1e2207bc15f07d212340098f85093e142c07f81d913ba04d47ee80f70a0319f428040ff81fe04d42c18155172a164c105873b21dd142e5bf924b162914063618450893f1e9c1f441d98c1a07620afc3e90f4e057a1f4c48d044a0fa47c28a6887d329fc9258abe854b1b8c38a4225844a0a92069c40f01a50f7615a9332854b058c1da4225891a004c88d83dd072a140400983f7044a2d045d182a519423da41af918a844b0f74280801307ee058c2d682250cae2cd464e860f10e90f76009816307ba0fa432b801313ba127a280c1630f45127e3a685db0cc217942f086c30ad6122c050873704ca0372246cfdf00250f7620783dd0e9a4f649408a2b033e12321eec3dd17ed123633086d70ced11e69c7876e88af1d2c16a43e997ee2a4c1eec5ad17d10ede350858e80c7018c1db43c789e60e9615a9140854b30d4634841f17ed004e00982a5074a167c2168da51f0a12cc16e93c50c1233f42f1856d0ef50e9610b84b2867b067c19e42a5802649a415243a19fba163c2c381dc86eb35641ba816f1cfd0dd66ac8d74864f0d8499f41d58b8e0752192c4590b7d07560ea8770860b10bc9ee875c854b004c1528135025e0ed420a87630d7a085c1799383063220a47e383050bca062a18cc5e12676142c8b3430590523f1c06b80d905fb179437c877285e738ac05085191ff6178c2f280dd0eba0d0482c42a58b1e10543b185830b0e1e740eec1dd038d0a8620a838684071dc47c7876e83ab459c41440199f8e4e0a009c0190966006415280190cea004c0ea85e50e8a006420789e5023610ec1ba873306e61634794849108ad046e17186768027046c00c840f05420adc15984ef0f364c9c20782b7026a080c2ca83c70026121c9bf8678856f04d410887a50391046e00c840f054204d470880ab038e068c7e485950b0a128c08d84d901390a9e11d8112854b19d463142a1803219d43d14225974629fc2d68b94840f229c24382ad0f0e03ce1d0929681c33d947e2823b024e044a035c8350225006600c927b00d600643a280f3040e03845c28c611f0a2c9460f8361135e175c62f85831e52089499f8c6681c3081c079806b00321d1407089ed18662e8465983611f0a2cfc12185d71952160c7948225222a32fa136c2b50d9e4bb478791e8844b45f428286bd034a12c42fe420781e601ac00c8745091a1d5c1038c1f18ba317c2be921d170a0d845f0867f0e86319430682212002203c2438558840f00643a28757091a03cc0708c33193e32a42be921d158a2fd433f841f1976183432f40e1803203cc035921d0e8a1d5c070867f0af6089410383611f0a09b419882430ca249c45f8426d84da29a2103cc2917ae30c43068a1f040d08961128b7e84db2cf45848b350c1a107c32f422594fe2e7430682b681c31634243858f024e3e343a287570cfe0a647c280e1066235bc58792911739081e7c28b1483ab3df430281870d9a07d44f684171f0a242a079c019157e318c0358b9b196e326c90e8c2f17de107c1128813102a201c40d883119d6049c07941878e8a07547be406b803204fc18284190ec601ac0c382071ff2171c9ef8419027e) (ReplayFast.packedGroup 6 0x164a3e6d2b506b51f2e90d929115d91f268eb88988f8f314c15a8b6a8f231d8429285230af204043c847c59e72148a240c4811f324c5a3e0cee102da3a9a25ac60d0c8a468c31541578c46055c25a431d863a0d6a3dfc5650d7a14923cece97099e356a3c9c4c109d11e0e31184b58a064412155c5d71a2504c6155813087af1a5c25a413187ae04c2268c78309aa13446f147839baa135c7b046c98a3a466c17846578a9a1db2209c75d082510462658d64813302649424131913604c21dac3b51572104230ccd9d098e366a2d8c3230599133635886b3012612c204cce31013113162628d9f09963672262c4cf09ae3c621d8cdbb11f10e7e1d8839f1e863712208c4110b62168c56a441195c616ac66c4131882204c225ecdd31afd12d66e48f4d099a3d2a23ed0ed23be3df20a4c14918250e7e93f84c51b7d0d16346849d0cad0c0e98888db0b52235a09dc9e1094204ea15cd0450ea507562c381d482d716d42d48acc82bf21a443d921b260e410209cc56b0916456a099d1bd0f261e0a074c2790d0203a2096c74d04f24884374867d096904563058eae815f08ec1724041815e16fc020411183a24032020c041015e4ca45f640e18476350a020c041015e04e4088820b0e7a1d4c45088071eca08ec1af8fe7024e350c020c12d0266038408880af041604540b1815f00810456057816302220384099820b056601069e4873d0ea622a441a88a11036186439e87531142206c44f881106be3f9c9e4804126e6492c11f89291642107c1f68f7126be1e141cf8fcd06060ae444287ed0c1a04549b341338222322c09980af139605aa099c11101c22cc4925820a81c3044439e80af02661d4c45088a9100e20d4070847d041504ce088873d015e31cc2d28c85042204cc25e91a684bb350c25093d304ba005a099c211026504b609680ae822304441c080ae82230444057879d0e7a1d4c450881b026a0d1431785950026121c2d4906102be1b223cec73d026a16542439061092e0da2317c1350c5d1cb63cb871886d30da466885af193504e609c91848dbf4de427446158c1e4002271c40f0f4d044605785bf02210da62d48012868b08448fc41118e7a02bc7b68eab244a121c1a288692436185489d40af822202bc54c85ad17fd02be08880af15a20da42d28ac3058a2b8225ec20b024e4b02057c5b50b5a044439e8751193a1cb43a988a1100e1edc1f2820b1f8a049c0b48595015e138c7534111897a044454a85a5152e16a41628a92897b04442d685b50b662fec1628be884b33d9411d81e28223044425e82590dbe0b142388539a79208ec2994471950216a453f41118a7212f423887b70dbe0b140888f3b1599044639e87531142206c08881a70f3914e625e8ab5097a11c453393410f6e29f225ec4710b5a16d425e87bf0f921cf43a988a9106a228440387c1166a14e43db840f172a3c2c7e28c9f02e607f23e0c4710b5a16cc3df87c9058a0acc61b47bf897a16d42d6873d18ba460c09387531142201c7e2877f8f6e2e1a25ec7b70f81044639e87531142201c7e293c9113e20441af9373022111c63db87bf0f8a12f2088c0410ea6228443d860f2292418411f8897022211c43bf91c6897b1cf43a988a9106a2284403841b01c21f1c25e8a868f8f1d4c450887b0f8d1b7e971873d0ea6228440388691f8a049c2ca8ab90dbe127422647c98e7a1d4c44f881106c6107c1cf816d27811f1e30790610f363de23e2c41b097a1f063e085b5058a004a3e0c5b30b5a1cf43a988a1100e21a49718cd11f8a049c36f47bf8f8229f41af841b0e7a12f43df8ab48f8316b4010873d0f820d7c5c347c198de1efe3a988a10c1e418474588968efb350c8688477827a04bc3be4025a52e11dc01240f381e60ab23d1c487024e4632264c55300e1012602484c91b91158e2b1871c8d932d1c1c48c388c331e8c5b3406f89421b2412a806f26b64bfc30c813d09051eee7b287b51f8918f6343863c8f6b08ec25645dd8d0e0e3a25ec6c90ec511fe25e847f0b1901d621b8074860b10b418245cf8122173a254c547283909be397826e87271a141c944858ad6342a02dc40d00b50e7604385dc822b04543dd403f807e12a20ffc76107390186048806081df03bc0ff426f890a09ba1c7c9e1071d1d7e96c875e80cb1cfc03247ad8e764d8a0aed37102ba1e962c385928f470f14627479d94c20e2453d479b890e08ec9d5809c8f13103c3c446dfa4a2486a1eccf451e9613147a6438b8e5615021b4c5b50b522b420c8c6cb275904c61c5858d1e52163c098849106d104b61ec93df025a12440c8443d915220d4453878706623c1c8f4443b887a10ec36f44f589ea1dc21c5c3d708221ccc2c3858507151e5610b930f02324e0a3c4d2fd0c3d1dee56e8c830736311a226c44d0f691da61b193b28e5b05749b885870b1d16662cc839e86d30da41c54707843647e237bc36307e1104e894846488032ebc2d68a8c868f104c1a384008dab035c2f5467b824e463a20cc35f17b90e4e24e9304850f068c0194257850e08e2125c7390cf504ee39792f10ef904b609d8257049604b21c6c0a71cc104ee20c9117072604ec1b4412d883204b41b4838c8d5730dc2d68aa4862f159c24b8ef11fc60c5a33dc73b0e7a2ff233cc76104224aac50146779f72145c987453f865a))) (q (q (ReplayFast.packedGroup 6 0x195639d873919a50e2e13c86ef0caa487c2a5838a8cb7055c019861f094a017a329c7990a6618fe32989c48c47097c9b6907c8bab15bc6854563881a4a0226cc6cd1a8e439a21bc6ef0cb50f1e1e381fe829b18fc8f4411d8e660dbc39340a586da0d2c36285d5229e3e8c161809f086e029408e405d80d20172052c623034612c426c80a5029911a63b084688ac31a4c2b1453186de1582115c36f04e208ac11a853082f318340bc480d848620323b3c243182116ee397873327490e2e13c874d0ba206a432a86ef0d021afc7cb838b0b751c9e7948766844b1e6411287268dc31d3c13c86e089931324438806490c31d3443046b186da10e48a745618492158210ec4e323f5018e6a9842f0786178410e86b100c603722e2c27920210bde21783c30bc21c6c17b423186de00b43a682310b89221627f82368d931b2406e45778aee1b0c050848a8c7f1b3431f4793819215a43c9473186da1cc2370c67d0dc1220e3a68663028e0a9443ac4410add0bb63c184910a060bb429148638dc620640a3876d03e615ba430c4391045217e016836f04e247b221dc72b0e5e10ea42bc6bd0922140c28e48518c4a470a424c84b008112f60538e6481370c6402086bd1f061edc04d8627109212f42b280130b6a16a44c2924b150112f618c87510f6e21241f2809b00821af431391b910a2004c30487af042a14840408f97097910ce3cc841b1b12469c219812f0e4e1364160809c90a7097c11490d490a3026c18c80410d7a02e624b918f017206fc3b148498b7e026e3db809a8ecb140c019409b8632026c020850b8d7a3e0a1dec24904a60ef426c4275a242056204dc09b04e9089609e850a8137058c18c80410eca02ac04d81350449026e16b85d5029a0a4414a829301351d9631393290026210c2d485af24962d120acc6bd0b0613bc2828f2922fa45d40d284b102b21d942fe409b9b92026c72343198f6e0c623dcc5691fd116863cc8726861f160c27e420f9f02105409a820f061e1ee42d046c98d7a036c27f82370a871af427f85430a391aae7958fc686333e1418c44638d2e1b22080c101010110ce09e8fca863310547c090750cea10cc10b82f308260c6400cc5e5003110ce2198675082a41d410786aa886719d420a90750866118c1ef86aa88673e0433a84330b42105483a86ab8ea21aac19e8841064e4b8a27ec5e709f9168620a81350b42070c28d93010b251d7e2a5854d0ee51bd62f386f5243d197627484e78546139a02dc05b0ba904060808fe888b7116c8e182cb0065104e7158217082a3fec915865d0aba104a194c32923851bf610b8fcf0ad61b0c1aa8ff10ed606aa332c1d916d910ee332846a880b1af441593ca8153212400940a38d7a1034161814d0152028c3c1808d0dfa1d7c202843b105613fc3594333829a0ccc05486fc909b15f4810484b8dc61f7a424c6e32529211e1a69140904b387c009441986c21062188c373062115662f0874d10561db491b85e30ab1206635c91f283531d3437785d104f21a040d445df9f7a3dea2e0c74d0bbd11e63a685e10dc63bec23c4333a29e3f8419944798cc617043b64275904a492c971407f84f201fc9d04063885e1d3490c830d1aa60f2c379827508f2018a186c3cb04f20c3486290ae8f93086c1ef807f0f9118861a983411a620372188c62506210d0e3108342826f187409b44a98e5e12a2137c54904dd1e662c288888b831b142e0445588aa1e62112c41b04491f3e3db90c88b8b10bc2e2449f8e9a127a2ddcdad0f9e16ea19ec8190b4a16cc568405b8586016c6c3840b0a920cf21bbc3771ec51e9620792608f2b1cec39c89fe8b3f3c742cf473184e20c4223bc72f08ee164a2a0c7a502b50d0e1b7834281631d3c38782d10f5202c406d85408033085c3ca801888f30f2c3948731085e0ee423c41df885e1d340ef41d58e5607521b2c365101521163718da2817f102421680be8f931f243024843908616bc97c4843974e16a45cc457b8ade15ea3f5c8430e690b4e3f582d2908708e43504841904a499241fc6ef1b4520f62208558907342bc1e041a98c3a06a241bc6b310571bcc37880dc905310c49aa478b8e7a0d8c3c546ab8d5616cc2d28aa0904f209c601873f1831209e3a0874319c1209641285b30b4a29aa412ca6f0b5a2d1217ec0d701b210cc17e481999aa16b4570472da05e0e6a38ec56f0e390f6636186e31df615bc39640499e963d1402483d88fc7129431d417182e207f2332c7fd0cca1f8a409c5a7190d0f5e1eb8012901b12ac25a47e38dc61f8c0a347c78f8e346a404c6cd232d200e35a86af0de6476a400d11d0f851ffe20f8b22882f1b3c20b47fd8f523fdc3b747fb888611e23f6c1e50ee11fae1668fb10de61dba3e7c6a70f9d1fa69be87708fcf2abc20f8a9a8ecf125c3b341a18bd206823f1d0f90ed91f862b7851c8d63178439b411d823a1ac21dcc74d087e09d41dc46df8e761ce466d46718c1a191a0fbc6df0a3906763a586ef0c3a487c985819d0bca19a433884430d023e5c19085ba833b1bbc3a581f7033a1dba3e7d0710edd0ba635e874b0dde0ba43e793cf0cb51f7e34992948faf1b0c2b380b2831f15440c747d5890e4a423e8c7d102ee05b46b047d19afa05bc74347cf8c3a470c6c88668820f041c3e6440587fe07ac202404d809a) (ReplayFast.packedGroup 6 0x48da07bc0f7151e2a042d48da714fd02f605e8a8f01362a1c83980bd151e026c5438687054902f653c80f70d86231c3a2815315121a4405e83850416485453e84b31f0a43d453d853f14c103de07b869101fe03dc547809b0d0e2a1a07fc19b111e4b8c54740f781ee223c1118a8e81ef0d541528a8f01fe03da152c6c30136010454382a50792137a07bca850d86231c3bb87150dd61e5c07b852c84471b0c463845115121ce43a988a1115220d41aa8a7d0d86231c441820b065a112420e92370d9a1c340af838f150d066e3a688c70bc2176c3cb40ff8ad61b0c80f83cd118e1d8c37582fb07624d2a01acf850bae2a0c2f6858303420c3c46384ef02b20ae41058a8f1fb62a0434d8a7d14f629844638035151209b407f8a8c806b3df43e1819b006a088a34dc5831fb629fc9f08a8d09921d6c54442b98bae2a0c4638159057241cc6a98055150d0ae62eb8a83118e056415c8a8701ce1cec54042b98bae433c541411195021cec7c280e78ea6228443d820b0c1e01043a68a6105721b3407386a3056a0b3c53d40e794fa082c02090610ea6228443d88a70f0e22a441a8a6105721b343f98487118a230c46384f30a6a1a6c3238a8d1df2455c0fe8f7316561b4407381108c8f198c91b86c308821f8215cc60f07ba1a7c53d82b10f49071e20d80ab038e027212fc7390572191a00fc031003e097a38bc16f1aed04a60c0843f0ee1043e0948d4f021d1c0635687a88a53022c2948f888dcf1d147be90f90edd1b6e40b93dd09f114fe1b182b50c22416c29f81608c57090c07545f9a46e3f8438b45f784764e2a2e4c2e124261fd20e3c1c705623c5a2cdc5f70bf2423a2bdd05d100a410c1b0841b013a0ab4158832d07e239ec0ca81f5217513de20f8218863b0c7440044ef89de0aca26cc3b1043d0bee3cb857a856f1b942e4876e84d301046498c1b083e31620c7c269031e315c2079075056d09a60c7915318ad063e7c2818e84330864093905d100a201c821882f05f6439a10cc0ab0836469c0e381f509ed071610c920a831f1edc5e681c519222dbc0c78d171496415440588070f0e20bc1348d21066219442248c19083a166c91b42698f6e2f340c78d1714964154402904316de18ac36d8d1f056a136413446db8c56198c3a683e70dc61ae40a38547846e1db4220854707b118ae3db8bcd031e345c5259055100a410c405886d16de07146488c191ee20e241588d1f08d6182c315418f831e1774690418f96de0714648833109421edc5e68a5308ee434411d905510161fdc3c382e71ee602540c740258d961c041c680248d0b1a1409141c59f0a07121b2c409217d07161b28b6f0db6201482182810dce2dbc68f82b7038a315a36dd0731a2e1b6c7b48c188dcf343452985d719f605640988d0d0bae33ec36d8c191a3e0acc62b86e720e6345a373cb6f056a2f341af85830c1e292c859881d10fa211c3b446db94a60a82134cb6f056a2f34525826886cb1edc5e641c586c20ad49da83eb032a10740e242b7a526069c68b41c58356085c20a81c3024e071404a832d056e2dbc85f8d1704860d941c146d5a7aa0a8233ec0330e22285232fc6bd046d18d6204836d23fa0e1a29dc3150a761b6c9194227844e084c06e4633827a1a8226dc4cb19861edc5d0856f1866136c11d90550c37203c45487530e760b4226dc4cb1986004c3db8ba10ade30cc1b0832b19761ce426d456fa526004a2afc61721a114068398012894b129402f8d8a89db3b9c82e44cba57e004a1e7c3090025077e1e781de88cf0f2c23344bd856a48b482e42d185a2326c4ed8652895b010493681ce894f12b482e44618d0e197a1e4c50908c10ebe13584ec85a3189c00942cf88721dba166cd9309ae132c6c742af840217842a280dc80af159430482c5231e06ec83a405180a201543a7805682fb0acc168405780a2015436180570e5e05f499883af0b2505f6028805500ae1cbc7e484970a023ba447040578cfa09e4374866880ab0c6402040518dc2026a00dc56f113a1ae416782290792225c02b8051097a407429187090036059c166401b80a2015400d82af02fa07749268758859b157c80e840f05990f262b7889d059e08a431a8f0b0c66446c371861b0792059c25382cd859a1b543b9456f859e1b0c2b584bd11310b3e16786e7081e3c2c44b805700a21212167c229113a1ae4167812505990b3e44e924d081e08a404882cf0ade226c0cf817d112d2276159928e91373c2c1e48384859f1b0c11482a5059d1b9e11482cd23ba4a3c37386b90e2d2266343889784521edc12f405b885a016a30dc4ef0a0a45e430d48898486222201ac03509712256121836117cd224609a84e304220722444c7b716f5221e2b280b290e329dc15a8aae89c3031c0628442876307940f38dda82e739541d8816902e6355a1d8ce5509c235020e9c4d103a60ec23bbc70d0eed040e0e48103038d200e87691df0ed917c6596931d16b916ee81e838289334efc53b44938e5616ea247c58b09d107863978e590d41040e0f0810288db17842a2820105c617c406e43ad8d1a15941d68499217e124c247846d037a4cec7ca86068e4f4de49c6904b0a39186e363861700be1414401412b8256186c7f545f181420352233c6870cc60d54217921908ce4652095c493025617c20efc41503bd)) (q (ReplayFast.packedGroup 6 0xf3c3a2816105ae10dc554921d03960d7c54844bfa6320f3a12ac2551542160c7ed85a302210f963db83e486731cf419c446d8bae02621e7caaf0f6e02f4550873b079e2a9c2ee8aad08da1d343a9802120e6299421e8a9c88db2a4483980410c2e14dc86843cf955e1edc05e924b1f0a299212ac5d7154505867c28a6b274648745398a6306be058443388052522121c86d859482c31cfc306827f1f5629b2088c11109b60584561846100250446088801302c22b0c30b8255061308ec868425582c22b0c35d876304aa2b1c30d8255158e4f245498161158641541be8a9f0e4218d42068ab108e229a212ac53504aa2ac43db80bd02c22b0c00986bb097e1a2c5348d33066208ec328854684ab0f3c549416188da235c3db80bd002614fc558830915260d7c12a84db0d821dd433980210d9a2b04534861102c2151e89f8a9e84ab14fc558846d00260c2454987b7017a151c11d825514d20cc4328856f153d151e2369193002514fe236853592c2004a236c46d09b61774009446d80261a6456388d7219e2aec2eb8abd20e642fc0109293156201042368a69153e09b456040bf817e0aca21fc43f0079137e19081e680ff0f4403f42ed8d960bb2239c6250e61055688d815488c71a1c30042cf8e9a0b3a12ec9e104b90f764f086528497092c41343c5854a2f4a024c4c3009104e636181388727103c95c828722d50cbe3508383024e461a0f3c1471fc2218a080cf8501a7034c5e3810126322e62080c10101a649ec5e34101817a16ac5d340d383ce2f0457d895707262efc18c82631ef62e2c24388a1114e21ec3c380d304160154159805901322f1415a83dd22821b34279864681a7079c5e08393177e3dec45488351142206c81c831917162bec08086e30d72034c04c83c516f2198c91b874d0a8d04065e08bbf1ef622a441a88a70f0e098c24387390ea225444aa8bc51df20cbc8f48f7303fa1b4c2a881d1272203c442a900d0d7a46e42ab816309860404231439383ce2f0439c8afb0726185c35d90d11f0208ec5c5801b178a11c63a988a1114e1fcc3c3806d9ed601b48f4401b803621121c9c1e717821ce457d820b056618443a98099114222a415a887b106a073c34f8bc50d9a4f5c3608b8b00821a1c2fc41e7a73e2efc04d939f177e0a9c02881e6854f0e2c12cc4390b6d079e159939f177e082c5e28afb03ce2e2c04c8c11047609641e892e284b3255c074884283cf255c15041d78dde4aba095c6d50415048e20a84af08ca079c24640438486183c1b082b520aa39bc5f3880b100a010c3fb887f208634f4170869f0d46439c07283150a6a075c3ee40f387ba25fc9504099813214fc0798659188e04ac23840f38a7e048c0798c468247026402a84df189903ce079809917b21edc5c0853f0e7a1d4c450880704b103ce3448c4c813314fc07986930a7e03cc4cc8099188e1b0409140998a7e03cc1538c23072631343db8b811a1e0a9c61180f30f6e2e041218b1b079602621c9c68f24f90a9e3db8b810a7e03cc2a58c4d054e0e4c2398c46872714fc079854b189a1edc5c08ebb0726312411d87390b750a9e079853f13320a9c1a28c46854f049c29f80f30a9631343db8b811a1e08ec153454b8e923eea079c0f30a963132079cc4b0f6e2e0429f85ff092e30dc39d87531142229c4038787070608ec0f18c47249603cc58d42a7986e1cec3a988a9106a350c62387b71702492c68782a7163517fe093918f0a7d152e945868b09e914fe29f8c4d025713d4345812a8a7f30b42d48c368a5b03cc3d1811289eb311c3db8b8109ea3134239d24b08e513d6623921d09bf4e8c62487b71702371c0e584739f0a2c6a238c09b189904ae3448c2d186e26642d5812b1549114658987ff166510065b886cf16e500de01b8bd2879b1a3408f439787ba33fa0a4c14919b10c3e1878b12868b1b0434241118f6e02f207bc54b0cad039e4738d6f118102f601a8a8f01a22a1c1a28470806b00d4543811f01ce00d601a80bc81cf1a2c54340df8d06047a01ac0d1151e231c3a29269006a037c0c385e30bca046c06386f3044a0adc428403581be41d401a840f14f500d60688a8f150a00d453c874514fa107c3ab869514fe3e142a9933714c1037e1058a7d01be2a2436780f70ec61b2c530826d0cea29ea06fc0d127462a3a068c0d106320442068c0d101be0e5c54440d19506026c2eb8a85079a1d440688a890e9e039c217830d24310f36463874d0ab203242b686bd227e015c7c18857072e12e421b8a88872f1af404d88c704c6121c0ef8a830bae2a14196c19b0ab1077e80e8583231206cc8be4035918e17b401a820b0bae2a0c7c28158806b2a143a68699072e077c366803483bf2a1453d81df14fa0cb4999888110f620d444580bd1f0a2cac530432d856a3e1453041df918e077a073c111151d034654783cd0416183c39c8f790476039c05e80d1039e1b3c19682b101ee42b21e6ca8f0416183c02a8f7b114221ec6a986cd0d3e0ac48d48a7b07ba11cc5304345918e0d121e4c5ff09e90e3e66084ab19c90e162f286630dad0c3e4448c1685f7179431042b9a4ae1fa2152c4012652252a111c2ff2435066e2b68fe882a740dc90d40f78ec210547c2913f14fa298453d83dd10f6222c8f480bd951a02f444780f681ff198c361871910ea) (ReplayFast.packedGroup 6 0x104042808900ce240c01189bf0c2e0ce43fa830905c9019e0338021137d019e04d800680bb001c2ee89bf0136019c3db893d00ba17744df80870112170423c898b0b6a240a033c7b7127a17744df89c90c360fdc481405d800e019c05685f7137e026c11389030f6e001c04180a50dc20172033c067015b01540034067800e021c0448067137e026c3db893d1cde17044c540678172021c0448e6f1316103c785405d9246177c0044023810a02248d54009927a35ac4c54007800e00243f890430c3226a420790bf0cea2912004c0071f0a24cc08a89d5010a02248ab8a5f0bba291469e85fe800f045403384b31f0a020c04380890f6e1d1400492ef000e008c6ed8f7d26b209bc0568ecb00ba13841bb80111d6202dc79e8198816f07a404380890d4a1b8c28685711d923b042fa89bb12320cc4517405d88820172056c6ad0ff9017604180dd072a021c04481e91d861b7407a80f907560ea42694023800e00247c28745004602b43e1805d0112021c76281e90d4a051c35487af0a1a15c47588ec91d82111c2fd89ba80bb07a4a03805c815b001c7c28009004607a43b584a900bb144c2888763037e164a011d2ef0e8a1ff435687c303e64ea4838400780121d147c280070ffa1ab47be87c302a241c2003c05d0012008c3a280ad000202140448763036a06c40018e19016e376c71b80070bde0bac1d08e2f08ba381a02ec009004602dc3b092ef010602140448ddb1efa4d640f586a50886172c35581a51c5e0e8c87a8f2902661be2011c1b7250500263a28f85015a0004045808902860e7400481b7036606bc0f593011f92164c02e90710a2e3a6c73183371db500261ce8f850e8a021c04580891d8e1ff4190865f0116021c0448ec71f0a0e747d8802d028602b4004876b1efe3b5c3d78eb51d9e0efc01183e3209d0e767c281430e8a1edc043808b01121f0c1ce8ec71da61ff42d88f7f1b2a051c11487af0ae23af475a8ecd088e240c49e8243137e1a2c76f439d8f86376c7c28143015a00040458089036e06cc0d781ed0b8e1d8c7bf8e631db63f242c9805d0a2e3a6c19bcf2d0bf60e820a1c745011602140448e35073a1ff40a18ddb0f86171c7bf8d950bf9050e042808b011238d41ce814323610bae042808907aa38ba0a1c3d31c8902e63db893c80cf3e1408a87b700ce02e435e82c4817302e4033c0850112019c49e8667128623ec3b1840f1272050c4b291570fea1e9c40a80bd12920e6c90e89368287020c0438085245215ac8ad81b10f5e084410a81431c2e149417584d71a51019e2b980670ec60cdc85f8675137e27ec04180870116021404486c3147e455c1fd87f1142221648aa85d9030d0cde85f8675123d019e2b985f90ec6019c4c586010ff21fdc4498833066e1b0c4d24601810a022469e899d22ae17744d24573881e1e9c20785730bf2019c4c985ab131d17e604180870116243c4808d6b0c022084093885d1fba163c489872b22aa17643de4067810e02140448d6b0c0239bc40f812704861fdc03385f922ae1a2c4df45f98d221a2c51f4573810a022446988bf119a35ac40f87f71a7a455c47285dd11e104569348653126618bc52c8647148a15cc043808b010a02248c0922312d226a49da881f0fee21fc2fc82e5022a1a8a329c5731f41191e2b9862f14b2191c7d089328c8f186c2ff45738c5e29643b087b712d215cc85f89330c362912317c5ff176624cc04280890d7a1d8c20489a91ad6207c3fb8d3d148a17e4057805e8c37021404488b48c3335ac2ff4601a2ee35aa2ffc7b712d117e604280891a7a128452245bb8cce3e022dac2431cdd167e6a3844889bb1af428e8525014e1372113c4270f6e492c0804205840a089a2b7c6c320ad155e05e905d04a9152e2ab810089a300a401384d089bb024c3b244d1a5aa00ca25bc5950b1a491c3194205840a4d5a208c20d04a90c4e26e8312873f3e5c871851e867b031c8354303817a13b412a42f1a0ba3f1458342d18f66412c268427d8d163342133c61909aa133c78a42518f6e2eaa0b5c4d7082101360c180fd009a0202068c2f1053e0e7a058c669213d01ae9488c5480ab01ac13f816b00d60b143cc825105a216d402a848704ce1624068924b13090156035816b04a20b1416885b50b520154181822506de00b43cc8263159e12dc3a7827d253e47b414c829f093e42e415680b085a304442d682d084a34894108889109c63f2409a862f0a2e070c0d385c722f505ae03582c507ba034e00985bf02d501ae213806b1fba4da48b78127026a04042438ab9067a127472f844c80d71d4406983b5026a165424384270f6e04042cf84a10a96004c02a921b1a1e492c2d4825110de08ec5a2806b18d9034e21393290ade16b43cc8497231e099c2c4812701a60acc5a2809924960d842268fe7253219522b7cacb0e761d4c4508799092e463c40382670b12049c05e82b30aaf417404c44278ea2175c2d785a505a24ca47f184268a9712843d045478bca1fb49a5453f8e6e03743b7831b0e3114de38b8e808a6b415404c44bf8cb20102076d12b01d910de135882f11162caa12ac3cf0e8a09547ad8aac84ab12fc088825501320f3c4678aa10f6e061c05e85e50f3243a41ee8aa702c210dc1358243155621cc88a806506be2aa408d8545152110de35e82550132)))) (q (q (q (ReplayFast.packedGroup 6 0x126419885c9034e0f3a02cc02100162bc43db80bd14ee0cc494982550b921b1c0058af10476399c0f1818f02220164446886b00ca2b52005c2dd04aa017c3db80bd088a23dc03387e7001602ac20d8085047615ec156812706921564081408580be002c0108aeb05ba019c20e82550f6e02f41b08083a4e2020a005c2dd00be019c20e82550f6e02f41b08a7700162bac0e580838b6e063a005c05f05ba019c3f3800b15b61af447b84a10bae0cb4571406795e609543db80bd043229dc1988449105e201c2ab9055024e08ec6a1849880bf118416e82550d7a1edc05e88f715d63e1424c9055101613e4011c86d234a063a006c41d246e1f9a005c00b219e2baa005c7b7017a002412a88f722de121c7c28a7702b22254578400984fe12ca003d39f031d000e046939b2661000600380ad0002228400187530e72248c0eb8009000e000445087530e761edc4fd924b12910026003800111421d4c39d890f000e000445080030ea61ce449180ad0d620e2a001c0011142001c78680011142001c3a9873b12f100063db80030476002400080a301590006000881b000e1d4c39d89491ad6264a001c00b001a02b40048807181e000a006c0090d6202b2005c001000e00343a940098f6e017c00580010fe6001c01180090ea61cec487400980120214044915712ca090c51f40238fe6008a02fc7f3015a185c868823b0f6e008e05b8001100e001c47d801ba42e0df2006c81b100e021c044872107e20df449c400b8016000440d80ad001a008c207919c801b001c7bd80511245002e056861700364342001c007013603d2000c7b70002000c333913e80031edc02f8003103602b40048083010e022449c83ed07e224dc1ae874d0002008c30b90d11cb21cd412786a08003021c044881b00120fbc1f683f10e421c8c0018937000e02b47bc88690c52252435f82d7114e21dc006800b000206a412389230fb21f6c809883b0f621924255848880bf000c40d87f3015a0024043808501121edc47d893922ae0fb41f78965126e10743a681468007206c3f980ad010a02241bc8d6b0006017c4808d3d0172185c05790d080bf000c1bc881b015a017c11d80670abe02e2033c007013602b429880830449017e40d800706f2201c1c1837d024e1c8c390825d1ef202e2001c06706f202b404280890d7a000c02f84a30942214c44b85111c720a64717405f900e000c11d803b8f020e0a019c6bd09fe150c35740038106000c00e822480071e64041800900ce206c6b5885b0fe621a40568699010e022c042808901761c8c392835f00660b2c350805f1a86005c243803b014a000c1bd862d1c4a383448f8a110d5a0ff48ab85c31c5214ec71040a5810602b401982cb002e021c04580a50a22396c1bd8ebc80bf020c05680330596120a019c35f0e4602b404181150256017c0f48119096200cc86880f9024904ae0568083010e022c0448ec7220a0464258405f815a020c288805f024a03e424141258256001a08ac35f0e46001c0418d43022a0494288801701f204ae04d8980824b022c0448ef506f6398a08ac085011238741bd800281f3001c0568083005a0c44312834308b6098449186cd04bd02ee03388070fe602b4041837f024e350c05d872f0d420b2c23980ad0012001c04280890136247c8ab846b147d02ee4038fd706fd029604180ad05960a1a033c009115220d440380ad01060b0c3c18333015a002411d838306fa049c1ae914f083a02ec225405d824e0972011c7b701710026003802300ba001c004806706324e7c4fd85ad0b52169447280130f92288a033c0070046002402a935300bb1d4c39c892280470024450802300ce02943db881b00ba446405c40f593023d944ac40b99ae62562052c007063228fa033c7b700ce228443d88070fe6029469789650f76261a052c6d508562954052802112590296045808501121a8c172861104760cac49140679142019c05289a50106119a057c9010fe6021404480ae814b1edc450881b1ad616ea033c81b100e021c04487b700ce35ac37b893680cf1edc0458089134a24e44b786c11eca08ec343863d08c604949c592f70a123cba011c8a10012001c011831900ce029416b8a4f1f41029643d808b01121a8c97683510e46248c36680070632206c04380890e961dbc20e842d07e600844ce4067800e0c64450887b1036021c044806725da0d4449186cd014a260448f87690e96358c4ce40a590f6022497689230d8e04c49f188070fe602dc05288fe816f021404482e480cf001c18c88a1100e1fcc042808900ce260c51d89290f6e082c7e287b505c9019e003831900ce247c52788ff0c2e4344450880704764604052cf6511f5019e05287b700cd029600383191142206c3f98085011235ac172823b0abe0f6c4ce4067800e0c6445087f3010a02244ac80af0abd008e004802300bb0c6400340238f6e2284011805d02562284011881b1ad6019c36a89a280cf020c204838680bb21ec0038089039e0d441d389228047206c3db89591ad618d44ce4009817201744e780091206001c0428089249626fc03388a10fe60b9411d832b1246073c2af89c88013019c450887b1036106c011805d139e001c04187b700120db435887a5139212b415f9149124626fc0f0912c80cf001c3a9873b1365008e05c8973000e) (ReplayFast.packedGroup 6 0x28e2f182b680c31d147ad806081171cfc406408984863ae47b2407f829e488203ac6c30e3901867c2807f00ea018493d8a6d24d22acc041c33104d60ebc41785f280ff01d43db927b017901d601280750f6e16ac5d240759f1a0f8403a802500c2020c7c2807e810716ac635407f82c6130c26b882d02ee4cf203ac3d30e8a46fc1f0816300c21d1401284c321864e8c14682b908fa16ac6648bf918d601d43ce8d6502d6190c263807a80eb05b40b48fc51016201c436882f2522112c243839904cd01860128ccd24f616ac56c402580c2009403a8d012632136a03ac061004a01fc03a80130d2601d4054407f80c2009403a80130d2601840128075062e004a03ac07501be32aa03ac34507222872012c075004a17744124075804a01d450b82a080eb1edc5dd8319181214e467a4025804a1edc03a801300fe1b0c2b38083129e2e245da84fb10922edc3a686631ef62284454883503ce082c0af86cd0fbd020e2b386c3211613ec0418c410dbe0d8433d8fe681071b0c2b3908b00ae089c27d87630fae022404582ef0105022e40c80548113089c7c28b1880ff015c66685a519d901d601287b70bba2eec62184db06c24a6467c87391fce1d4c09388a1100e038482a402580ea10343e98075004a0c7c26d402580ea1034009807f19ea285c012809a80ff212c03f804080eb1edc9498013010a212c020874d08724f6491b8f530dd601d4043c7971b4d02165dd8b59249633d203fc40d24c20af49ec836d08721b1491b8f530dd64adc19f8560804b49841b68563057e0af401240619f0a0182033c1c70f1a044a012ca5703460092030c067010a02240308cab00fe19641d682b280ff019c5ad8c8106622864044807f19ee090c0438c0b06be3da492c81cb1016201c20e84230842063c3fb887f0f0e20bc17381fd01c64c2c36686ef0e0633fc307869d0bf614a2043c2cf16b61b341d74061810a022403f80872496028c05686cd00c2022c63c40618d1a078c030866d00810186346874d06da10e499587a51b2a0c8c39a914b02420182056c2cf2496010434c84bf18f23014052c0010e7a0cc49258a0f07ce4f243c292c30ea60cd49c3823d062a108c09388a1115214bc3f9883503fa07d407887ab0fde0aec8ab809527ed028e62f83310026022c36680a30f0a107491b80410d7644fa051c73d0e722fac9578ca481170cc40458334810f01fc59b80a516a6078c12d824d0476028c3a988a1100e0e0c0938915010d029604280890136028c3a988a710ee1d341b68439014a178491b86cd015a208c1e0908d0cd6056c8318d9503dd02b613082790ce22d52052c42716a1028e39d8b428113019c03f8089014a028c5ad8cf7188a32041218361066219442e49271181633fc1c5818e814b019c03f8089014602949258c79066231e42cd805719d102965a98b1900aa1af404d81d903522d52051c1e30476028c5ad8c4519020cc42e4865919fd028e32c80548113019c03f8cab00262cdc62f8c2b0662022411d85c9194e027e238808b8b360422044c05d0025021603f80670a0241cc0424087893a005a042c08519ee021c9948ad6810f16b46634085810a0c64605835f16b6090c50e8f6924e2202c402818f10fe410c3a58681010e33fc0798c45085a115c95983f90ede153c0f684550245021e3a586ef08de1dbca0a842d1b210216042891524962872042cd530d9a0f2c3a682d5010a2d6c622824306c24154938880b031e21fc9a98396810b343c925823b163203a4041c1d916a901fe03387b7177a01fc8398319176901fe3db8067177a2e5c5c4808306622be418f8bb5013602143db831f176a01fc5db8f7b040e098a03fc0850f6e253c340807f04f202f408582af0b660402042c7b7063e2ed411d9039176e1a0404d85d100a9020e03387b7177a020c39d8ba4810700043db8067177a1d4c4548835270e0cd42978b89129a113c22480f103a20c542fd8f8880cf4c64265405f8aa607e4847405d894a04ec868405b85b60b7c779405990521bd406e404fa6320f92021c49b231e013c189400d84fe3422005c00b156e41cc3db80bd1f0a29dc003805915e22bac259832704a9001e000800700162adc02c8af10f6e02f4479864114ee016c575800d0f6e02f40058ab700b2001c3208a7715e22bac24c81a707060954438880b100a0d843fb904305c20fa41f5400780162adc85587b7000e29dc575800b156e016457880bd11ee0a849a08a9a801b069c0218254800f08ec0058ab7000e003440588050fee410c02f805d0f6e02f41b0805915e2002c55b8a7705c20fa4950400d84761edc05e800d0f6e02f411d800b156e3d9431a8a9a800f08ec3db80bd1d3e002c55b864b00162adc003805f86ca0f3a003ca7710fa016457885dd15e605d4003405980b22bac02dc00b20e62ada02cc00b156e23dc20a838700b2142c53b405995361edc05e805904aa0d847b481cb100a063c82186ef0e961dbc20e90e7056204da02cc00b156e189c3db80bd11ee10b431a8a9b06be016424c808280b310b420a805b0586359c205809f080607b4415400da0aa0952005c00b083601643e98af280170164579800b0bba2baa005c00b034e000453b87b7017a002c578860f11e609544388043060612f4366800c80b3002c57887b7017a01645758f8514ee)) (q (ReplayFast.packedGroup 6 0x2ca45c48be504d62284037401b800e017400a8f850bba1edc00d816d16ee253c03cc5e10cc20e142f186c3024a1d3429f401b80ce001c39c8753115220d402e80151f0a17749258915161a006c331874d03cd019e00a80071f0a1edc033805116aa492c5db406780ba00540038f850bba1edc0d88bb518f230145a98cf100de205c45088a9083a10e4403881b106a11249658c4080bb001c1ca809b002a001c0d8839500824674207873d1f0a17743db8bb518f22d4c62083612792107c3c58fe7048222bc8af8165021a043a00ac007002a015200dcb57000e06c4020806f114221a45a9921b090e183c403889f1fb2069c58c93670e7601e40bb4015800e1edc00d8015010a1edc00a8bbb036231fc003805d00de1ac44508c43100e037a02ec015003633d404d8006802b0174003801b0f6e06c400a8b890a162be40b680790ea610f43a6809a802b001c02e81b12496005459486bf09d6308404d81d9035231ea00ac00700ba492c00a806705ba001c58c81d9013e2d52052c38b0339027e1c5809a80cf057c04d405d802a001c00d87b7036231e45da802500ba31040338b530662027c602873d083e1e1204fc74d0b5e04ac674405d8f6e2ed40d88c790d32001c1f384eb16a60294602874d025602da00ac23b000e006c0d8805d002a343c63c4015800e006c9e48d0f180a01bc00a88a10fea20c4403905506fa31041ae840f0d622d4c7b591ad2589017611d800700361edc0d88bb51712253c81c8bb70c3a1af402e806f114e027c124825305da15d204fc787176a053457c405d800e026c60293c91769006e3db81b1000e008404f8b891652017411d801b27922f9204fc05d000e06dc04f8c0900de228440387b717761aec30b814f27aa06ba04fc1b7000e1aec30b814f27aa00840d1805d04760934350809f161a01bc3a688a122c61cd204fc0070662027a0d1c0210f6e2ddc57c806f1142229c3f98787034601b20dbc00700421edc39e805d047606dc23893c915f106de003805d04764f245dd41b181f2001a0d7c23b049a0cba0d1c23b00b9067e207836d086a0ffc4ef82c9033e03720ccc15702a104de2ad93cc800f06643db8bbd188a0d840038d010bba3e143618cf716b63e041218c8120aa202c402880710da21fc821882f234a063c3a5813701e633fa003c0071f0a2d6a033c0670af5001e0d18cf7000e33bc3db8bbd188a0d8421b933f19020a0467f41a3800e33bc62287b7177a009450e802109421b1c839847716b618ec640823b258e09dc82a4007988a1edc5de8a1d1f0a1e9c5ad8007035e34040d884a10d8e41cc23b863b0336320411d81a30662302c2e4855919fd06c662287b71f0a2d6c5de836119ee072c99f818f05d233fa0d7c7b71f0a2d6c6678bbd143a17743618cf71f02090c6409055101620144368811234a0e6c0c78c0b0402488409282ae834b09b40c741a38662107c8fb905b24b2112467f82b119ee20cc1808da2833319d49498cf682f30f443a685e1038a149c3de836f0bc60ee406e4177998e089c5a140b7804a01bc4548835114e1e1c1ca8f7323d207f496292c70a5e155418a81d10852282c05b416d95f2089c5da41158a4e1894016801d0d7a08240e284051056045406e4137826e1d2c35e90f309be205a0b5cd130b4e339a0b4cd03044e2d7a0b3c54d21bd02e605c858882c71784112811b04f610fa0afc06f114222a441a88a70f0e201c434852c82a318fc868401387ba004a0a7c25b0fc5050e0488093220904ee1b9863882671af4378888482632c746288331184904ae07c827f00f21d4c925843d18f1049633185e104fe0f642bb41238d7a1b8c2b5856f0a8e0d5c29f412181f2010208ccc03169e4c6c66e4115858e1332089cd09013205e4080411198a6090c5c1410b8a9203fa084c7710a9e1dba081d05f040220a43a5856d05c617943bc40ff8f6e0ddc28340f98502015207ac4970a3d03c629a810081d31d3422081f10ee1038e389870901fd03862f48f5281bf415482e823b00cf049c03340839f0a09440718cdf01be336c5a480e118e2492c041818e81c74c8c06f8cdb1692063c3db924b1755037e5a492bf031e037c12840e1a4d2063c070831919b503860c787b71756037c3258b4881bf14e45fe806f1142201c16b89ff01be0df482a838306ba30ec09384951a86006c3c440df93fe08ec3be406385ee018a061c1011a222d8c2e48098815b035c06d84310dda4c32037c7530e761ce402a87b7015a01bc5d580c3175101be02a82a700dd030e2db861d107e42fc0b390d080df015405687530dbe1e5439c873b0a66006c0378b48815b1edc02a87530e721cec0568bab04b21d4c39d80550f6e1ce41c58baa815b0154056825900aa0e2c056d24b00aa1d4c39c873b0e421c7c3ca8b490a6202b41bf880b10da18a424385950c661632056c1270b2a02b42c740bb83a214bc0788429016f1f9405b402f8d8e4b3a00dc23b002a1fd416b801b05620b9404a82290e9a185c9ea825b005e187c388873505a6048421c932a805f1d3435d802f01733d8c23d8522805f00bc9ea836d0cb5006e87582d70e9a185c35d93d5049a096c00d863705320a1443084530cb5006e3c783710b2100561ac88a3003500060008014816f00043d540af9f9e1adc2b740ad89461a82054cd5d0185) (ReplayFast.packedGroup 6 0x2b945748a71082e2b9a034c0130cea146c04b805b8b562d1a02bc16114e100fe9348f8d009e1edc95f86090a2e430c14f829904fe1d142b6855d0c0a179415b82f50a2a1d8c9be85090aa2004c9d1904b05463d6c24380070bda44fc03992e1024e00fc20e8057012e016c178880b10da21dc03485ab169501a690d8b6916ca01945a3405b84162bf45818aff0d9e01ea02bc03504aa155c1b088050086410c6b792a115cd00fe3e186cd0f6e4afc8618f8d053e0a6417a87451eb60a8c9d18127036a073401f806902fe00d42ab825510160d84436878700861f2c02d870515d100fe3e186cd21863e3493487b7053e0a6417a804f00260a8c14693a30e8a3d6c95f803f006a015c1b08254807f1f441ba80a9012e03bc29b803f099e34aa039d0c31f1a49a43db829f05320bd4302937d0bca013c00982a327464afc2f686b3220a1dac415872f0b1e049c039809700d2173c255892480e7039c01a404394d629c45398a630afa010a034c7d10152025c0778e8902de360202bc013006a0dfc40587870dfe29d45698ae901162bba021c7430b39010602087b7170e0f7463780430cfe020c7c28b27263648745f14043a186010663a804318de1d440204043808601bc4508807136a1edc5c3877d04760e0c250812708ee011624a81508087026c63784bf00c101063bf8c7500860104639806f0c1e2284434887b04d6486c907879b164d010e63a924b0a162c9a019c27f000d000e98c80028023175c080400380ae125c2ca80111096004404280290062125c00182c1077a0272001c003092e489400886bd1f021ee40428029027a04bc258813f02ba01147f180070f9a00cc1e6800b07ca0ba4034818f1d3a010c0b588410662204a019c497244a000c04d83cd089900460018fe3008a02140188497244a1624090858d0e56004401981bf037206cc05087fd0e661cbc005802902ba001c0538519013e01cc05884650eba03dc32e40b18522095a039c46900e60a4c1448238813f0f9404f806980d2002a053c0031fc601140428031092e4894090858d0e56004401981b9001605747c0851d07ca01cc27287c0813f3a8c73b40338a2603fc7ca810b1f02036c06c84ba80231cac0188029008a3f8c00184971e6a004407a8f9502161db2008c7610e5601147f185690ab600cc7c8820300221db2042c497010a4cc41124085827a125c912804500061d84112802b11ba1342034c5d702910116259840f092e0b148c785650f7e04bc26e81b30275010e08c8bb080671d8c476851903aa4e6a001c497244a021416284970086000c03788a11036201c01993310f6e0404022854b01e20264093823b2312164c74981c70e561cbc3998f35014e005c138823902fa3fdc06b8069078101161b682b301561d3402280b8810b027c2ad8569092e010c998819f0f6e125c0ef80070006027c2b2806f1142201c3c08084813f125c02193310f7215643db849700864cc415092970a3a13fc3dc819f016e02cc28180b1013e025432c800300de228440387f3113e030c08086550a9603c40b480991fb2049c11d93670b26005c305860d0e5609c45ae8c830fd60ac438091570fbe341a061c4971f5a005205bc043071902c639985970e21027e02181a88007125c0219331013e489409b80b7231e1594443858d044a04740dc872b000609c442f86030162045c0f993b6816f027c24b81df000e3f540219331026e1ee40cf8659231e089409385310352063c3db85d702262d8a058c799092e130427381f6813f125c7f187990b123f541628fe3000e1edc04f83dd0bae47446888b6302020c9c04c409f892e4f4416282b280873f8c35e8fd5058a010c36391d100861af47ea80070f6e1b2c16286c30556175c5b18101146612cc12182a101860cc4643407d800e45342eb905d0966026203bc0070bae12cc0808b5d168a026430787ac80871af402a403d807a082c13683c4807b0d8401e81cb1a3500f61b0826d267e3472019c5d71fc6001a001c49700d23f5439587330b0616142c38033000601dc05b8589058a0eec8f6885f0cfa0acc7d8828f0506023478188408007161403e87330e5e1cac24b80690086156c2b2809f213e09e42e2803d01620f2c372821f0f4a12349808002813f010c2ad85830aca17ac2c2807d0066161c395849700d204f42c482b32602486410f80030cfa0a64146809f0079010e01985870b0a1ccc395849700d213c42478681221e059c0219317090207dc16280cf01b609c401c82a10cde00f203ec49700fa15a41a787928067125c35e87b9092e01a43978143006618cc06e8271058e0ca401e40b78e661cbc395849707a201a41e5829700ee01f414e828b007a0ab404f803302861b943f5409f892e0b1410f82b326023fdc00184b680d301a42a040858bae152a030c3dd00c1019e09a80539f922244108922509c647ec33c872f0a22014c28b81c30d6a0edc30182cb0b8d018604d80d306d101762eb8159000d0096371876c8037425c3e740158bae001e00a927b000d005600a801b000e018401285ab198d006e003806107ba2b5a00ac11f0d16001e003805d002a177400d8c0500de22a441a88a110f6206c3a68663036231e47c28b5314261edc5da80670d8644fc0f38c4119e60ad430890e71dba1a7a00dc00700ba3e143db81b10036))) (q (q (ReplayFast.packedGroup 6 0x18400b858d0e56160c003801f004a4f6c01c91b90d4209c492393db0a3a3fa400180610b1a46e43508271000616342c187330e56018489f8ed90ffa03a413286c8807303e41ee802b0006018403786c30bae015a012c003002e16342c1858707ba00ac00d806100de228440387b7004a1d8428c803903ba049c03e4025800616342c285830e5601843b180471e6a009422081470af100963b1840f000601843a8858d0b0616140238f350a460e2c29e801f0e5e1cac1ee80f90bd600943b88129020e1e4434b82a8808f06fc2ca401f88361b2c05582ad252e06441a587c4802f006c00b86cb01560ab494b93310676157436c84330105005e912800300c2004c00f80490d8615ac242847521ea066c8dc8047037e06f47cb801701a2164c0578fcf005a09c41b7872b1071012600f83dd000600ac912806100de227c45087b700920a940bd807300b634640068c5126c6184468a404987ba00ac001922500c201245a3805b07ba00ac00f800300c201bc4538877002601cc0068b6700ca2d92024c0f90006018403780130e9a10f42d480408077160c003401f87ba000c030806f114e1e1c07c802b27b627044908ee90aa23dcc520401b8f6e0f7401d86cb003e000c03092250092012c3a6801a809348940018013052e011c14d8595073e0122025c00300c2012c13c81450532124a025c7330e561b0c1ee800300261d4434b81d280770f74001806100261edc998803b033648940258099003e01dc39587330b06026c79a8d8510be0a640e9409b800601cc03040778f6e0f7404c801f00064cc40308f290c461c44116807681334cc432683bc807708ec001806100de228440387b722de001c01d801080b7103c02d408b872a01bc45388a90f0e20d48f48f7303fa4b1418a80ba810f1ae44414085907a038406e40838a463d0429240778e9a1cd202ac56d0ab100ae7c280f9005501462e6800680571edc02a80510056026c037924b114e22a41528787106a01668f48edd2589015602a809b00de228443d88690056014411386750f6e0a9449f8b7d00b218a42438073001a082c0ba8b8e80e71af419640598c1e183410582a7171d015692580518136014402a400d840215142f0827f055e1b64171800c80a301442df87510cea02940398059079e00fc58b40738f6e16fc05e803f15ed016603788a1100e227c2f0874d04fe001c82e81d9024e020c492873b0afa15649b382150142182c0e0822f016a1cd2028c67500a202642eb800704ea19d404c809b00de175c0038583114221a40a98b2080a3109c04d806f1142201c434889f0f6e19d408080f103b22d7c1c58b6100b2183c24393630e762d12015c08500e621a40289121011a00ac77486c31e6a089c243921b1255014604d8663010a01cc43486750c4e01e4113805109ea2c8490d85d7090e025c0034051810a026c0398079044e014433187b700de227c4348627010e121c0458077012f43d42c19189034206fc2ea408b8cca082a043d21b24b5021604d86750dc6198c91b813308820f6203dcee900f101ce450806f0135016e3b192610872127c38786a7246d0166121921b16c1015e5ae8c83087a341a004c0090016337401fc0030b56004a006c0a101aa281a004c5bf23a2016c0048c5300ae323c0068059083e3d4c60b400d9f0a00345238158801b00340048c5316d6016c02b8c8f0b72291c68d87c700e6347401f83310b061634794905b2376124460b8aeb034a1c447d440738bd2179c5238087001a3374034c5a30025016e3db8bcb0012314c523841d1f0a05643e390b109d901660048c530f6e2f2c3cf81952162193a02bc7b700b23e1402b40598bda003202bc05709de314a02bca4700ae160c79482310b41015e684800300264f8468e83e70b0610545e58a4702b2068427e86211a361f1c02b8213095e028420e81c9024e13b202bca4700b2063c2648cdc807f001c01f87b7179500fe417880718a642c482e4035806a49ec034805b21863e347c28745007e4c640098f5b053e0214027805700e603ec03d4057969a16ac53a403f80d2430c04590c3010a3e1493486fb0ada0c742b2801324f6430c7c692bf051a01ec02b86130ada00fc02d84b680af3e143db8057017900fe3a28091007d01ee03480ed00b61d14039807b011a00fe01f81868117013c042d3190cfe11f203dc07b010a022c16c84cf1e09022e2678f26810b135403dc08500f60b642638daa810b363416c8da880e703b403980851b1a0b7c69a408580f60b7c2638d3680f7131c6c7407389aa133c78282df1c9501a686182a31f19016e7c682992185013e1d984e9002500fe2f280a2806b3e341e983e3007e49a43a28069079209fc1d881810bc6085415b80350ec6422c3d780d50376148441584a90b1d00d68618f8d24d21edc14c829f055a00fc02793a320961d1403483c904fe0ec40c085e3042a0adc9be82a3002607d495f8487000e1af428d8035012e016c2d5804101062c5c57b8b0b16960d8429587410b7a185201ad0c31f1a49a43db82990546013c00982cd051a131414f93a30e8a3d6c95f827f000e00d412a8361008634b40a0824309ae38fc0fd8ab5266e2ba2034d13f20061d1415c913f007e08541d881f51f1a430c93482a305320a7c02793a31eb64afc2f182b71f0a01a433a82dd156a) (ReplayFast.packedGroup 6 0x24008807f0136446c04e8f8507ba001487a86630e9a01d4080805b0116006c0718015090e4a44433886f0bae21e441a800703ce160c1e38016802b002488d809d0f6e022c05281010cc6025c00a4075a1ea1b0c004911b013a3e141ee800500fe026c3db8075011a090c0718047010a049c0df905d0a4a202c243814a810b3e141ee8075014a001412180570bae02067ee800680eb1edc004807f0136446c04e83dd014a004400290f50d86198c3a691a510de20d4407905501e200ac2eb80e303ce001c00b80970b06021424381ff06ae13cc40487188023446c7c29323002201943db805f00fe026c02a83dd0c560012008c009014a28a405f809d0e9a198c1ee842f1aa60f0c0c980b30e160812004d11b0012223c03a80072236029423680a5223600243a68087002e0f740028f85002201d400380810bae015a008c0750022001a043d11b00123bec0434075a23600243a68367224202140628797223600248908085018a198c03a40858e9a0d9c331808481671edc00b800500a600ac040808a81630b440094009a6460022056c73f2041027634880098012005c7c281551f0a002400b8efb0dc61ae4052809d06aa3fc4056823710c614248cc409d9f0a002400b884b014a10ec2c7813507690046052801080134f84004408184864154405880510fe410c024c36101e500267c280a501660f7400280b50102009c44a84870092175c0044081816602d41b083dd000a3e1403f809b0c22029437d87410102015c04e85d7000e007c2c1858d090e02c48004081800a02dc04080050c2202e40039067016e090c15a83610fea207443e8d3d05c21da49509333074a03940cb84251d6d02e612183610b0642cc40e887d0ed20d341d240b784660e2205ac7b707ba00140598f8500fe026c34c80a50202016400d809900be3dc440e881f10ca21fc2eb83a521ea001c27987d525a102ce7c287b700fe026c02d804701660f7400240b38072184404440b18c52219c4088598815f0d841af803881573d9401c407f902e01fc51280ab06360d5488d812d088502ae36186e92099029613f80a50dc61ae42b580ab0e521abc20384ff07b217949a581e50ee502ae77d85db0245029e3a1872c814b43d491481bd027100268b78006800b001400440a3800a0442050c0050801002e002800a813f0014187409d800a114201bc005006d026e002818e813300141b54091800a3662046c0052709022e002896a810700144974081800a274203ec00513ad01ee0028ce680f3001461f4077800a3362037c005176101960028c2680c3001464a405f800a2e4a02dc005170501660028b7a80af00145b14055800a2cca029c0051269012e0028d12809300146094047800a2c8a01ec00518b500e60028bde805700144d54027800a2c4a011c0051839007e0028b4e803700145824019800a069c9498008802f00140158019003e324c3db820b001e005c00d8027183600245b882431ed21b0c40586db004500ae0028019003e324c00787b70416348c0138b71002e006c60d826924b20022013c005003e324c0078c590f6e082c00b84f71835007e00280191a22003c62c87b7041641cc7c2800916e2090c82a880b0bae21b400382ff0c6100660028019003e41cc649401f800a00642ee8d231f0a2dc43db820b001e31642228331003e306c1348651089208ec4178807094d00660028f8516e2003c62c87b7041600241219055100a203c40880270032084410a802b0015006600280190ad61b0c87a827f14b63f3c9a585e30aee122c29f81bf1a9500ae002827f000e1edc1058c5906c2296c672857d0736088460d82af031d009e00280190dfa324a00cc005001e1edc1058f8516e20024121827f1a46009c6498f8108260bcc00c4027800a1edc105800f18b20cc432880171835009613f80a1140d007e0078017800a1d3452d8017003600842ee8b711a460cc4001800d0d8e128408f818f100611dc31d838f052a0a64798401b800a34442eb85dd000e348c2c180030042461c0098b71026a0cc402f800a802f001462c80171a22175c00380050b0600243db820b1f0a16345b884870486083200bc00518b21edc52d8f85001a01e45b8803d031d003e002840f217e19d400440059f0a006c002800300c20f7403788a1100e03e43db802b002e049c82e8b8d15fa003c03d82a4802f000c00d800507ce009c030802501ae005c112858f005a007a013c00300c20f4409a8fdd09c60632012c00300c2005c00d85e10235005e002801b002e128c1ee800300c201bc45488351142201c07c87b7005600a4048808d018203344e0895b12420874774936d06b6020482e88e7148205c4696400587ba000c030802b000a02443d2899e800b001400b84910946000c0308711004e0e4c138840f00360094001806102f24ec2013c01b07ba000c03080f900562c74612899b011601ec62840118f6e0042012c0030e9a0182002c00300c21d3400b800300c200143978143003601542c580530e5e050c2c3800300c2076c00fc15b02c5006e00183dd00560da2002c50b00060184115801709460f743db936d000a0892007c00300c201bc4548835114e1e1c02c40058d7a0f74001806100de229c3c380f900560244013808d1382248484584cd0aa200147b9800f0e12290200bc01b0006)) (q (ReplayFast.packedGroup 6 0xc4017801300662d7402880b7002100ce0ba80351a09004e0098ae900660e6c60a4035816e01c45958036805f00240118d031a2a2d94595802e8063486c9488058805b0954054805b243601aa013c35f06c2371c20c8bdb004e2c1c05b925c80531af40528836800b01040048023007215e419e804b0d7a001200fc299003d001e0d6858b0052001c28792a28053007c0238183005a02c401f81850082008c02b804d005212cc029402d803e061408280568053008c03f8044803b0a8c00f400b8002002a00ac29f003d002e0108041007a482c00a80c5018e002c0168029003a00e40068f850069001601c800d0ec602040da80048017032401884b9001500f608280fd019203140638031005a00a400e84b9001602c400a8039004601047c284b3001a00d6025803b0d7a12c405285fc801700f40058272802700d46008ad3187a032c66b40118026360a006c0110019016e00881308003021c00040578002004404c405580221b9c000405380221382028c0110be101361d88000809700443fd404980221dea023d3a3000101166ed800080834874000403f8eaa000201ec747000100e63a28000806f0044645403580220102019c011191900be0088c8880570044597402780222f52011c035000100868618000803f3e340004019a09611fa00bd27b000100469348000801f175c56f8acb016a15f456e860d015900360c0807f05f20622005c67f0001001601d9273000d00060028021000100163db800100320014020805f00060044030800f00ca0d840058017273e026c39f80b50d9e1844426800c80170064002807d0002128423b800a8037023c0264005800a0036000803b1389002e0078198800b003c00080050056011c02d8009094214cc01e84770476002c4058383024e0112005c33100021fdc3c382e71ee602542a8802e800b175c0008009003614cc11d9055101620143fb887710fe1e1c4088005001a01ec005804a801b0004198806d05c2005a005c5bf00162044000853304760d84004857d07360034011808500da005a006c0010d8e12840cd89e1055e01cc04d8e6b002d001600089e109421b1c0018009003e015c2df819b00160e6c01382af00e6026c00b86110e7e02d4050864480033e14002800d0136183400480030f6e0064007801b006e02d439f800100ca00f402380a3066202244cb84b5007221bc36688350b3d0006007801b0012003404d87b7000a000404880ea8003003c00d8361001a026c0028009006e1cfc00180b50c1a18ac0419271047e0914019801701424084322857d0b0215fc439886b000221a443d888d109e49d49484033800a002400c800f001a026c00d80370e7e000c315805306c202d430686970d7a1c9c7a5803f0066019c2be83e52002121c039403f80a6017402b403780f218ac00f400d801e00243db800500320034020806f00f201ec7c282e9003e1d9c00b400d9f0a003c00282e90036005c0068037008e015c2eb803b0b1a121c90d886f101e41740938080806f1edc0048075241e21bc4348835101e222c00c905501e20194595803c801b001400782e9002e183c00d874b006616fc2be800b01660034057933f0032015402380a7004d006e00487b7007e016a00cc0191f0a0a049cf8005034e00143db8f850006002400d808d00c601d400f806900ad006e3db80050502005c7c2920f10de203c01b801b20aa011a01bc281002e0014907886f101e219c3db80370056016c15080aa806f21e48218281002e1edc7c280190e96002402480368033006402880030769014600783df041d00660048018804b0294028401980320e04012403f8f6e00de01f80370009021601382b51ed608ec16b8175010a027a01fc0090f6e00fa03fc1090311004e0098ee480eb0024121807480b335bc5b6403f8c4e0f1400d83e7011601d401f801700c6017c198826d013600348fb805880c700940818018807f006c03a806f0116045401f800a806f006c1f3808b00de00dc0ab861702a100de00183c5002e4e7c04d873f016a00dc0ba861121f501360498006804b026c002860d0f6e00641ef821b0e0e009404580332592018c037805b00b2092c2be80b506c6408408a8036804b001404d8019068e1c1c01282430f6e023410d83df0c1a00cc9648063003e02bc125857d016a408408a80a0804b02e418540198502104c026926921560a0400c81ab03e6105410b80250bc60c12026c04d06a60804182818b00fe0bea026c34106aa49a47c08e2b0d8e1af404b871b05c6178c3038459064a117c3af872b009a000c1eb40b9824e19dc2ca405180760142009c4cf002502de2a98012816b12ac00940078ba6001a052c505000d02762f4800680ef09f403b404d8006013204cc03509b1025e00482fc810f00d4259407f8e9e0c3203ac07505ae0404045805c80eb0f1402d8101002e01d436686cf01361d2c03f8d530ede016420e83632542207443285d720e6001c111800480ff017c1e2801700ea1b3c04d82d70132016c08085d70006001c009807f012e4b1a03ac2d70132005c1e2805b0202021c02f85d7000e47a403a80979116393c02c4087820241cc001800500263aa49994075802e016c00483c500be160c136807501350216195809a80ff160c03ac3f501160892004c009002b1a44008c7b7014a) (q (ReplayFast.packedGroup 3 0x1401192e90201001602380210006006400e8005009e121c02080390006002400b82b9003e005400e8023055a009c00380d701b2013402a86f90d32002c006800f04860dd4208400f808605cc093837f241a202c402881d10da204431492910e3e2c7c0158307162100360018009002e007400a801f055a001c026804101ae015406c86f900161b34011802700720ae40068ceb024e05cc007400d900a20442eb807700923032005c09d0049001e01180090082000c00a801f055a009c00e8019000a013c01c80170572003401d801b010208940938007001608d4014837f10162014403886d10fe1e1c408882f005a) (ReplayFast.packedGroup 0 0x20f7400187b7002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31055 : (runProg 6 (evenMask 217) (s31055,get4 s31055 0) p31055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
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
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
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
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h52 h64 h78 h84 h102 h106 h107 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31055 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3548,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z783,(R Z4606 u107 107),Z783,Z783⟩,⟨(R Z1496 u125 125),(R Z5478 u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z6899 u52 52),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩⟩,⟨⟨Z189,Z3809,Z189,Z189⟩,⟨(R u84 Z998 84),(R Z4790 u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u65 Z1701 65),Z5630,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u84 Z2702 84),Z7189,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u71 Z367 71),Z4199,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1129,Z5204,Z1129,Z1129⟩,⟨(R u102 Z1902 102),Z5835,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7522 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z580,Z4347,Z580,Z580⟩,⟨(R (R Z1312 u28 28) u58 58),Z5333,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2099 57),Z6786,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3595,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,Z4650,Z811,Z811⟩,⟨Z1558,Z5513,Z1558,Z1558⟩,⟨(R u121 Z2548 121),Z6950,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z3859,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u84 Z1015 84),(R Z4817 u107 107),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5678 u107 107),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7250 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),Z4232,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1169 71),Z5231,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u102 Z1974 102) u110 110),Z5866,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u57 Z2941 57),(R Z7641 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4403,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1365 u28 28),Z5360,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2207,(R Z6816 u52 52),Z2207,Z2207⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z881,Z4684,Z881,Z881⟩,⟨(R u127 Z1598 127),Z5560,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2629,(R Z6990 u52 52),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z318 71),Z3984,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1056,Z4844,Z1056,Z1056⟩,⟨(R Z1817 u107 107),Z5703,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2809 126),Z7332,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z493,Z4266,Z493,Z493⟩,⟨(R u84 Z1213 84),Z5256,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2012 71),Z6733,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3033 57),(R Z7741 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4448,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1393,Z5398,Z1393,Z1393⟩,⟨Z2310,(R Z6841 u28 28),Z2310,Z2310⟩,Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3756,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,Z4768,Z917,Z917⟩,⟨(R Z1654 u128 128),Z5591,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2657,Z7100,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z335 7),Z4024,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4885,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1856,(R Z5809 u107 107),Z1856,Z1856⟩,⟨Z2852,(R (R Z7451 u28 28) u52 52),Z2852,Z2852⟩⟩,⟨⟨(R Z545 u107 107),Z4299,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u57 Z1242 57),Z5294,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2061,Z6755,Z2061,Z2061⟩,⟨(R u126 Z3208 126),(R Z7810 u52 52),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z733 71),Z4488,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u84 Z1438 84),Z5431,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u127 Z2430 127),Z6875,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3566,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z791,(R Z4614 u107 107),Z791,Z791⟩,⟨(R u126 Z1530 126),Z5485,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z6906,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3826,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1002 84),Z4794,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5638,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2706,Z7195,Z2706,Z2706⟩⟩,⟨⟨Z386,Z4207,Z386,Z386⟩,⟨(R u7 Z1139 7),Z5210,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z1951 102),Z5841,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2910,(R Z7550 u52 52),Z2910,Z2910⟩⟩,⟨⟨Z593,Z4362,Z593,Z593⟩,⟨Z1331,Z5344,Z1331,Z1331⟩,⟨(R u121 Z2128 121),Z6795,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3612,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z843 65),Z4658,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1579 u63 63),(R Z5523 u107 107),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6958,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u102 Z292 102),Z3864,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u84 Z1019 84),Z4821,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1771,Z5684,Z1771,Z1771⟩,⟨Z2757,Z7265,Z2757,Z2757⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4239,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u71 Z1175 71),Z5239,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1981 7),Z6715,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),(R Z7671 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z644,Z4415,Z644,Z644⟩,⟨Z1372,(R Z5384 u107 107),Z1372,Z1372⟩,⟨(R u44 Z2250 44),Z6821,(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3661,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z891 84),Z4695,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5567,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2637 u52 52),Z7002,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z322 71),Z3990,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1064,(R Z4868 u107 107),Z1064,Z1064⟩,⟨Z1822,(R Z5791 u107 107),Z1822,Z1822⟩,⟨(R u126 Z2816 126),Z7338,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z503,(R Z4279 u107 107),Z503,Z503⟩,⟨(R u84 Z1220 84),(R Z5280 u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2019 71),(R Z6738 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),(R Z7751 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4455,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1424,Z5404,Z1424,Z1424⟩,⟨Z2336,(R (R Z6846 u28 28) u52 52),Z2336,Z2336⟩,Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3776,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z938 u20 20),Z4772,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1658 u128 128),Z5596,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2661,(R (R Z7135 u28 28) u52 52),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z339 7),Z4030,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1103,Z4891,Z1103,Z1103⟩,⟨(R Z1866 u108 108),Z5817,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u127 Z2856 127),Z7489,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u44 Z550 44),Z4307,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u121 Z1270 121),Z5300,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u102 Z2069 102),Z6761,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u127 Z3256 127),(R Z7832 u52 52),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u71 Z742 71),Z4498,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1461,(R Z5445 u107 107),Z1461,Z1461⟩,⟨(R u127 Z2443 127),Z6886,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3572,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u78 Z797 78),Z4627,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u126 Z1539 126),Z5491,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2518 57),Z6921,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3830,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1007 84),Z4799,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5645,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u84 Z2710 84),(R Z7205 u28 28),(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4220 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1146 7),Z5217,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u102 Z1957 102),Z5848,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2920,(R Z7590 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R Z597 u108 108),Z4376,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1339 u122 122),Z5348,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z6800,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3616,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),Z4666,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u127 Z1588 127),Z5527,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6973,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z305 7),Z3881,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1023,Z4826,Z1023,Z1023⟩,⟨Z1789,Z5689,Z1789,Z1789⟩,⟨(R Z2767 u125 125),Z7295,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u106 Z476 106),Z4246,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1197,Z5243,Z1197,Z1197⟩,⟨(R u7 Z1990 7),Z6720,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),(R Z7690 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4434 u107 107),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1378,(R Z5388 u107 107),Z1378,Z1378⟩,⟨(R u44 Z2260 44),Z6830,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3689,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z901 84),Z4702,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1633,Z5574,Z1633,Z1633⟩,⟨Z2645,Z7019,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z327 71),Z3998,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1073,(R Z4872 u107 107),Z1073,Z1073⟩,⟨(R u44 Z1829 44),(R Z5796 u107 107),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2829,(R (R Z7360 u28 28) u52 52),Z2829,Z2829⟩⟩,⟨⟨Z518,Z4285,Z518,Z518⟩,⟨Z1224,Z5285,Z1224,Z1224⟩,⟨Z2030,Z6745,Z2030,Z2030⟩,⟨Z3071,(R (R Z7768 u28 28) u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z713 7),Z4461,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u84 Z1428 84),Z5413,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6858,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3469⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3784,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z945 84),Z4778,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u1 Z1668 1),(R Z5620 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2665,(R Z7156 u52 52),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z343 7),Z4039,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1119,Z4899,Z1119,Z1119⟩,⟨(R Z1870 u108 108),Z5823,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u127 Z2865 127),Z7503,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z557,Z4318,Z557,Z557⟩,⟨(R u121 Z1277 121),Z5308,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2073,(R Z6769 u28 28),Z2073,Z2073⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z749 71),Z4508,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5449,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u44 Z2459 44),Z6890,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z802,Z4641,Z802,Z802⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5501,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u121 Z2541 121),Z6934,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3837,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u84 Z1011 84),Z4809,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u102 Z1750 102),(R Z5673 u107 107),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2719,Z7227,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z418 65),Z4227,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1161 71),Z5227,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u102 Z1966 102),Z5857,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2928 u128 128),Z7613,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R Z620 u14 14),Z4396,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1358,Z5356,Z1358,Z1358⟩,⟨(R u44 Z2193 44),(R Z6808 u28 28),(R u44 Z2193 44),(R u44 Z2193 44)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z859,Z4678,Z859,Z859⟩,⟨(R u127 Z1592 127),(R Z5553 u107 107),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2608 u122 122),(R Z6980 u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u7 Z312 7),Z3927,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1046,(R Z4840 u107 107),Z1046,Z1046⟩,⟨(R Z1813 u107 107),Z5696,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 Z2800 126),Z7309,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u106 Z482 106),Z4259,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1207 u20 20),Z5251,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1996 7),Z6725,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),Z7713,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4442,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1389,Z5393,Z1389,Z1389⟩,⟨Z2295,Z6834,Z2295,Z2295⟩,Z3424⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨(R u84 Z905 84),Z4715,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1640,Z5582,Z1640,Z1640⟩,⟨Z2651,Z7046,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z331 71),(R Z4014 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1077,Z4880,Z1077,Z1077⟩,⟨Z1845,(R Z5800 u107 107),Z1845,Z1845⟩,⟨Z2848,Z7416,Z2848,Z2848⟩⟩,⟨⟨Z540,Z4291,Z540,Z540⟩,⟨Z1228,Z5289,Z1228,Z1228⟩,⟨(R Z2053 u38 38),Z6750,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R Z3119 u122 122) u128 128),Z7798,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4478 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u84 Z1434 84),Z5424,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2401,Z6864,Z2401,Z2401⟩,Z3488⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3801,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z952 84),Z4784,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u65 Z1694 65),Z5626,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2697,Z7179,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z363 71),Z4190,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1125,Z5200,Z1125,Z1125⟩,⟨(R Z1895 u38 38),Z5829,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2874,(R Z7512 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R Z567 u28 28),(R Z4335 u107 107),(R Z567 u28 28),(R Z567 u28 28)⟩,⟨Z1288,Z5320,Z1288,Z1288⟩,⟨Z2081,Z6782,Z2081,Z2081⟩,Z3318⟩,⟨⟨Z777,(R Z4598 u107 107),Z777,Z777⟩,⟨Z1484,(R Z5473 u107 107),Z1484,Z1484⟩,⟨(R u46 (R u44 Z2467 44) 46),Z6894,(R u46 (R u44 Z2467 44) 46),(R u46 (R u44 Z2467 44) 46)⟩,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3550,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u78 Z785 78),(R Z4608 u107 107),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1497 u125 125),(R Z5479 u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2502 u108 108) u110 110),Z6900,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩⟩,⟨⟨Z194,Z3823,Z194,Z194⟩,⟨(R u84 Z999 84),Z4791,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u65 Z1703 65),Z5632,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2703,Z7191,Z2703,Z2703⟩⟩,⟨⟨(R u71 Z368 71),Z4203,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1132 7),Z5205,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z1903 102),Z5838,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7529 u28 28) u52 52),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z583,Z4355,Z583,Z583⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5338,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6788,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3596,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),Z4651,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1559,Z5514,Z1559,Z1559⟩,⟨(R u121 Z2550 121),Z6952,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u102 Z289 102),Z3860,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 Z1016 84),Z4818,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5681,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7251 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),Z4235,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1171 71),Z5233,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5869,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u57 Z2946 57),(R (R Z7650 u28 28) u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4407,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1368,Z5361,Z1368,Z1368⟩,⟨(R u44 Z2247 44),Z6817,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3647,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z882,Z4686,Z882,Z882⟩,⟨Z1600,Z5563,Z1600,Z1600⟩,⟨Z2632,(R Z6992 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z319 71),Z3985,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1058,Z4845,Z1058,Z1058⟩,⟨Z1818,Z5705,Z1818,Z1818⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7333 u28 28),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨Z496,Z4267,Z496,Z496⟩,⟨(R u84 Z1215 84),(R Z5277 u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2013 71),Z6734,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3034 57),(R Z7743 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4450,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1421,Z5399,Z1421,Z1421⟩,⟨(R Z2321 u61 61),(R Z6842 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3437⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3757,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z928,Z4769,Z928,Z928⟩,⟨(R Z1655 u128 128),Z5592,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2658,Z7112,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z336 7),Z4026,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4887,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1860,(R Z5811 u107 107),Z1860,Z1860⟩,⟨(R u127 Z2853 127),Z7461,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z546,Z4300,Z546,Z546⟩,⟨(R u57 Z1248 57),Z5296,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2062,Z6756,Z2062,Z2062⟩,⟨(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R Z7821 u52 52),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z736 71),Z4490,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u84 Z1440 84),(R Z5434 u107 107),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u127 Z2435 127),(R Z6876 u52 52),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3568,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z794,Z4621,Z794,Z794⟩,⟨(R u126 Z1533 126),Z5486,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2507,Z6910,Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3827,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1004 84),Z4795,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1739 102),Z5639,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u84 Z2707 84),Z7202,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z387,Z4208,Z387,Z387⟩,⟨(R u7 Z1141 7),(R Z5213 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z1953 102),Z5843,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2911,Z7567,Z2911,Z2911⟩⟩,⟨⟨(R Z594 u108 108),Z4371,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1336 u122 122),Z5345,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u106 Z2171 106),(R Z6796 u28 28),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z845 65),Z4660,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1580,Z5524,Z1580,Z1580⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6959,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z3866,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u84 Z1020 84),Z4822,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1773,Z5685,Z1773,Z1773⟩,⟨Z2758,Z7273,Z2758,Z2758⟩⟩,⟨⟨(R u106 Z470 106),Z4240,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1177,Z5240,Z1177,Z1177⟩,⟨(R u7 Z1984 7),Z6716,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),Z7672,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z651,Z4416,Z651,Z651⟩,⟨Z1373,(R Z5385 u107 107),Z1373,Z1373⟩,⟨(R u44 Z2251 44),Z6822,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3663,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z892 84),Z4696,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5569,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2640,Z7009,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z324 71),Z3994,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1067,(R Z4869 u107 107),Z1067,Z1067⟩,⟨(R u44 Z1823 44),(R Z5792 u107 107),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7340,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z509,(R Z4280 u107 107),Z509,Z509⟩,⟨(R u84 Z1221 84),(R Z5281 u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2021 71),Z6740,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z7752 u28 28) u52 52),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z705,Z4456,Z705,Z705⟩,⟨(R u84 Z1425 84),Z5406,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2339,Z6849,Z2339,Z2339⟩,Z3446⟩⟩,⟨⟨⟨Z141,Z3778,Z141,Z141⟩,⟨(R Z940 u20 20),(R Z4775 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1659,(R Z5617 u107 107),Z1659,Z1659⟩,⟨Z2662,Z7145,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z340 7),Z4034,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1107,Z4892,Z1107,Z1107⟩,⟨Z1867,Z5819,Z1867,Z1867⟩,⟨(R u127 Z2859 127),(R Z7491 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z551,Z4308,Z551,Z551⟩,⟨(R u121 Z1271 121),Z5301,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u102 Z2070 102),(R Z6762 u52 52),(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u71 Z745 71),Z4502,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5446,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2449 u107 107),Z6887,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3574,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u78 Z798 78),Z4628,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u126 Z1541 126),Z5492,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2524 57),Z6925,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3832,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1008 84),Z4801,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z1744 102),Z5648,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u84 Z2711 84),Z7208,(R u84 Z2711 84),(R u84 Z2711 84)⟩⟩,⟨⟨(R u1 Z398 1),Z4223,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1148 7),Z5220,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u102 Z1960 102),Z5850,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2923,(R (R Z7595 u28 28) u52 52),Z2923,Z2923⟩⟩,⟨⟨(R Z598 u108 108),(R Z4387 u107 107),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1340 u122 122),Z5350,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6801,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3617,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z853 65),Z4668,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u127 Z1589 127),Z5529,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2590,Z6975,Z2590,Z2590⟩⟩,⟨⟨(R u7 Z306 7),Z3907,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1030,Z4830,Z1030,Z1030⟩,⟨Z1791,Z5690,Z1791,Z1791⟩,⟨(R Z2769 u125 125),Z7298,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u78 Z478 78),Z4247,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1202,Z5245,Z1202,Z1202⟩,⟨(R u7 Z1992 7),(R Z6721 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),(R (R Z7695 u28 28) u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4435 u107 107),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1384,Z5390,Z1384,Z1384⟩,⟨(R u44 Z2261 44),Z6831,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3691,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z902 84),Z4704,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1635,Z5575,Z1635,Z1635⟩,⟨Z2646,(R Z7020 u52 52),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z328 71),Z3999,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1074,(R Z4873 u107 107),Z1074,Z1074⟩,⟨Z1831,(R Z5797 u107 107),Z1831,Z1831⟩,⟨Z2831,Z7364,Z2831,Z2831⟩⟩,⟨⟨Z519,Z4286,Z519,Z519⟩,⟨(R u84 Z1225 84),Z5286,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2047,(R Z6746 u52 52),Z2047,Z2047⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7769,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4462,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 Z1429 84),Z5415,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6860,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3470⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3786,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z947 84),Z4779,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u1 Z1672 1),(R Z5621 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2693,Z7173,Z2693,Z2693⟩⟩,⟨⟨(R u7 Z344 7),Z4041,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1121,Z4901,Z1121,Z1121⟩,⟨Z1871,Z5824,Z1871,Z1871⟩,⟨(R u127 Z2866 127),Z7505,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u44 Z559 44),Z4319,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u121 Z1279 121),Z5310,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2074,Z6772,Z2074,Z2074⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z751 71),(R Z4590 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1473 u61 61),Z5450,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u44 Z2461 44),(R Z6891 u28 28),(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z803,Z4642,Z803,Z803⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5504,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u121 Z2542 121),Z6939,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z270 u38 38),Z3841,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z1012 84),Z4811,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u102 Z1751 102),(R Z5674 u107 107),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2735,Z7232,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z422 65),Z4228,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1163 71),Z5228,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u102 Z1969 102),Z5858,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2929 u128 128),(R Z7616 u52 52),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R Z621 u14 14),Z4397,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1361,Z5357,Z1361,Z1361⟩,⟨(R u44 Z2194 44),Z6810,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z864,Z4679,Z864,Z864⟩,⟨(R u127 Z1594 127),(R Z5554 u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2611 u122 122),Z6983,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 Z315 7),Z3947,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1049,Z4841,Z1049,Z1049⟩,⟨Z1814,Z5699,Z1814,Z1814⟩,⟨(R u126 Z2803 126),Z7313,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u78 Z483 78),Z4262,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u84 Z1209 84),Z5252,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1997 7),Z6726,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3021 57),(R Z7716 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4443,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1390,Z5394,Z1390,Z1390⟩,⟨(R u46 Z2300 46),(R Z6837 u52 52),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3735,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z906 84),Z4716,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1643,Z5584,Z1643,Z1643⟩,⟨Z2652,Z7062,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z332 71),(R Z4016 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1079,Z4881,Z1079,Z1079⟩,⟨Z1847,(R Z5802 u107 107),Z1847,Z1847⟩,⟨(R Z2849 u63 63),Z7428,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R Z541 u107 107),Z4292,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1232,Z5290,Z1232,Z1232⟩,⟨(R u102 Z2057 102),Z6751,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z7800,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4480 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u84 Z1435 84),Z5425,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2402,Z6866,Z2402,Z2402⟩,Z3496⟩⟩,⟨⟨⟨Z185,Z3803,Z185,Z185⟩,⟨Z954,Z4785,Z954,Z954⟩,⟨(R u65 Z1695 65),Z5627,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2698,Z7181,Z2698,Z2698⟩⟩,⟨⟨(R u71 Z364 71),Z4191,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1126,Z5201,Z1126,Z1126⟩,⟨Z1897,Z5830,Z1897,Z1897⟩,⟨Z2878,Z7513,Z2878,Z2878⟩⟩,⟨⟨Z575,Z4340,Z575,Z575⟩,⟨Z1296,Z5325,Z1296,Z1296⟩,⟨Z2083,(R Z6783 u28 28),Z2083,Z2083⟩,Z3319⟩,⟨⟨(R Z779 u14 14),(R Z4599 u107 107),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1485,(R Z5474 u107 107),Z1485,Z1485⟩,⟨(R u46 Z2469 46),Z6895,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3563,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u78 Z787 78),(R Z4610 u107 107),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R Z1498 u125 125),Z5482,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z6903,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3824,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1000 84),Z4792,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u65 Z1704 65),Z5634,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2704,(R Z7192 u28 28),Z2704,Z2704⟩⟩,⟨⟨(R u71 Z369 71),Z4205,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1135 7),Z5206,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z1905 102),Z5839,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2903 u52 52) u64 64),Z7539,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z584,Z4356,Z584,Z584⟩,⟨Z1326,Z5340,Z1326,Z1326⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6791 u52 52),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3609,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z817 1),Z4652,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1564,Z5515,Z1564,Z1564⟩,⟨(R u121 Z2551 121),Z6953,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u78 Z290 78),Z3861,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u84 Z1017 84),Z4819,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 Z1757 102),Z5682,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2748,(R Z7254 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z431 65),Z4236,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1172 71),Z5235,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6713,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u57 Z2947 57),Z7653,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4411,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1369,(R Z5382 u107 107),Z1369,Z1369⟩,⟨(R u44 Z2248 44),Z6818,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z884,Z4687,Z884,Z884⟩,⟨Z1606,Z5564,Z1606,Z1606⟩,⟨(R Z2634 u52 52),(R Z6995 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z320 71),Z3987,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1060,Z4846,Z1060,Z1060⟩,⟨Z1819,(R Z5789 u107 107),Z1819,Z1819⟩,⟨(R u126 Z2813 126),Z7334,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z499,Z4268,Z499,Z499⟩,⟨Z1217,(R Z5278 u107 107),Z1217,Z1217⟩,⟨(R u71 Z2016 71),Z6735,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R (R Z7746 u28 28) u52 52),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4451,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u84 Z1422 84),Z5400,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2332,(R Z6843 u28 28),Z2332,Z2332⟩,Z3441⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3763,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z932,Z4770,Z932,Z932⟩,⟨(R Z1656 u128 128),Z5593,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2659,Z7121,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z337 7),Z4027,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4889,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1863,(R Z5812 u107 107),Z1863,Z1863⟩,⟨Z2854,Z7469,Z2854,Z2854⟩⟩,⟨⟨Z547,Z4303,Z547,Z547⟩,⟨(R u121 Z1265 121),Z5298,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u102 Z2067 102),Z6757,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u127 Z3254 127),Z7824,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u71 Z739 71),Z4492,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1443,Z5435,Z1443,Z1443⟩,⟨(R u127 Z2437 127),Z6884,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3569,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u78 Z795 78),Z4622,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u126 Z1535 126),Z5488,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2509 57),Z6918,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3828,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1005 84),Z4796,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u106 Z1740 106),Z5640,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u84 Z2708 84),Z7203,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4218 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1143 7),Z5214,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u102 Z1954 102),Z5845,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2914,Z7571,Z2914,Z2914⟩⟩,⟨⟨(R Z595 u108 108),Z4374,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1337 u122 122),Z5346,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z6798,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),Z4662,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u127 Z1583 127),Z5525,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6964,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z302 7),Z3868,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1021 84),Z4823,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1787,Z5687,Z1787,Z1787⟩,⟨Z2761,Z7275,Z2761,Z2761⟩⟩,⟨⟨(R u78 Z472 78),Z4243,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1182,Z5241,Z1182,Z1182⟩,⟨(R u7 Z1986 7),Z6717,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),Z7673,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4422,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1375,(R Z5386 u107 107),Z1375,Z1375⟩,⟨(R u44 Z2252 44),Z6824,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z894 84),Z4698,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5570,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2642,Z7016,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z325 71),Z3995,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1070,(R Z4870 u107 107),Z1070,Z1070⟩,⟨Z1825,(R Z5793 u107 107),Z1825,Z1825⟩,⟨Z2825,Z7347,Z2825,Z2825⟩⟩,⟨⟨Z514,Z4281,Z514,Z514⟩,⟨Z1222,(R Z5282 u107 107),Z1222,Z1222⟩,⟨(R u71 Z2022 71),Z6741,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z7761 u28 28) u52 52),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z707 7),Z4458,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1426,Z5410,Z1426,Z1426⟩,⟨(R (R Z2342 u110 110) u125 125),Z6856,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3447⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3780,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z942 u20 20),Z4776,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u1 Z1663 1),(R Z5618 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2663,Z7153,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z341 7),Z4036,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1108,Z4894,Z1108,Z1108⟩,⟨(R Z1868 u108 108),Z5820,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u127 Z2860 127),Z7494,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u44 Z553 44),Z4314,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u121 Z1274 121),Z5303,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u102 Z2071 102),Z6767,(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z746 71),Z4504,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5447,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2454,Z6888,Z2454,Z2454⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u78 Z799 78),Z4636,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5496,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u121 Z2535 121),Z6926,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z247,Z3833,Z247,Z247⟩,⟨(R u84 Z1009 84),(R Z4804 u107 107),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u106 Z1746 106),Z5650,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u84 Z2712 84),(R Z7217 u28 28),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u1 Z402 1),Z4224,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1149 7),Z5223,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u102 Z1962 102),Z5854,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2925 u128 128),Z7605,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z599,Z4392,Z599,Z599⟩,⟨Z1341,(R Z5354 u107 107),Z1341,Z1341⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z6806,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),Z4674,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1590,Z5530,Z1590,Z1590⟩,⟨Z2602,Z6976,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z308 7),Z3911,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1032,Z4832,Z1032,Z1032⟩,⟨Z1794,Z5691,Z1794,Z1794⟩,⟨(R Z2770 u125 125),Z7301,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4248,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R Z1203 u20 20),(R Z5249 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1993 7),Z6723,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7705,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4436 u107 107),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1387,Z5391,Z1387,Z1387⟩,⟨(R u44 Z2262 44),Z6832,(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3696,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z903 84),Z4711,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1637,Z5577,Z1637,Z1637⟩,⟨Z2647,Z7038,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z329 71),Z4002,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1075,(R Z4874 u107 107),Z1075,Z1075⟩,⟨(R u44 Z1833 44),(R Z5798 u107 107),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2832,(R Z7381 u52 52),Z2832,Z2832⟩⟩,⟨⟨Z522,Z4287,Z522,Z522⟩,⟨(R u84 Z1226 84),Z5287,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2049,Z6747,Z2049,Z2049⟩,⟨Z3106,(R Z7780 u52 52),Z3106,Z3106⟩⟩,⟨⟨(R u7 Z716 7),Z4463,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1430,Z5418,Z1430,Z1430⟩,⟨(R Z2347 u125 125),(R Z6861 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3471⟩⟩,⟨⟨⟨Z182,Z3787,Z182,Z182⟩,⟨(R u84 Z948 84),Z4781,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1689 65),(R Z5623 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2695,Z7176,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z361 71),Z4042,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1123,Z5196,Z1123,Z1123⟩,⟨(R Z1893 u38 38),Z5825,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2868 127),Z7506,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u44 Z561 44),Z4322,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u121 Z1280 121),Z5315,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2075,Z6779,Z2075,Z2075⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z758,(R Z4592 u107 107),Z758,Z758⟩,⟨Z1475,Z5451,Z1475,Z1475⟩,⟨Z2463,Z6892,Z2463,Z2463⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z804,Z4644,Z804,Z804⟩,⟨Z1553,Z5506,Z1553,Z1553⟩,⟨(R u121 Z2544 121),Z6947,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u78 Z284 78),Z3854,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u84 Z1013 84),Z4813,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u106 Z1752 106),(R Z5676 u107 107),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7238 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),Z4230,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1165 71),Z5229,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5860,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R Z2930 u128 128),Z7617,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z625,Z4399,Z625,Z625⟩,⟨(R Z1363 u28 28),Z5358,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2196 44),Z6811,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z869,Z4682,Z869,Z869⟩,⟨(R u127 Z1595 127),(R Z5556 u107 107),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2612 u122 122),Z6985,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u7 Z316 7),Z3982,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1051,Z4842,Z1051,Z1051⟩,⟨(R Z1815 u107 107),Z5700,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7314,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u106 (R u78 Z484 78) 106),Z4263,(R u106 (R u78 Z484 78) 106),(R u106 (R u78 Z484 78) 106)⟩,⟨Z1210,Z5253,Z1210,Z1210⟩,⟨(R u71 Z2007 71),Z6730,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3022 57),(R Z7734 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4446,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1391,Z5395,Z1391,Z1391⟩,⟨(R u46 Z2302 46),(R Z6839 u28 28),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3739,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z909,Z4722,Z909,Z909⟩,⟨Z1644,(R Z5589 u107 107),Z1644,Z1644⟩,⟨Z2655,(R Z7072 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z333 71),Z4020,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1082,Z4883,Z1082,Z1082⟩,⟨Z1850,(R Z5805 u107 107),Z1850,Z1850⟩,⟨(R Z2850 u63 63),Z7437,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R Z543 u107 107),Z4295,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1235,Z5292,Z1235,Z1235⟩,⟨(R u102 Z2058 102),Z6753,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7801 u52 52),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z723 7),Z4484,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1436,Z5428,Z1436,Z1436⟩,⟨(R Z2426 u63 63),(R Z6867 u52 52),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3498⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3805,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z958,Z4786,Z958,Z958⟩,⟨(R u65 Z1698 65),Z5628,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u84 Z2699 84),Z7182,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u71 Z365 71),Z4194,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1127,Z5202,Z1127,Z1127⟩,⟨(R u102 Z1899 102),Z5832,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2888,Z7515,Z2888,Z2888⟩⟩,⟨⟨Z577,Z4342,Z577,Z577⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5327,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2095 57),Z6784,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3321⟩,⟨⟨(R Z780 u14 14),(R Z4602 u107 107),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1487,(R Z5476 u107 107),Z1487,Z1487⟩,⟨(R u44 Z2472 44),Z6896,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3564,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u78 Z788 78),(R Z4612 u107 107),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R Z1499 u125 125),Z5484,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6905,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3825,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1001 84),Z4793,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1712,Z5636,Z1712,Z1712⟩,⟨(R u84 Z2705 84),Z7193,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u71 Z370 71),Z4206,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1137 7),Z5208,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1923,Z5840,Z1923,Z1923⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7547,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z586,Z4359,Z586,Z586⟩,⟨Z1328,(R Z5343 u107 107),Z1328,Z1328⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6794,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3611,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z823 1),Z4654,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1578 u63 63),Z5519,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2560,(R Z6957 u52 52),Z2560,Z2560⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z3862,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u84 Z1018 84),Z4820,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1765,Z5683,Z1765,Z1765⟩,⟨Z2749,(R (R Z7255 u28 28) u52 52),Z2749,Z2749⟩⟩,⟨⟨Z440,Z4238,Z440,Z440⟩,⟨(R u71 Z1174 71),(R Z5238 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1977,Z6714,Z1977,Z1977⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7660,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u78 Z635 78),Z4414,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1370,(R Z5383 u107 107),Z1370,Z1370⟩,⟨(R u44 Z2249 44),(R Z6819 u28 28),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z885 u20 20),Z4688,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1614,Z5566,Z1614,Z1614⟩,⟨(R Z2635 u52 52),(R (R Z6999 u28 28) u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z321 71),Z3988,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1062,Z4847,Z1062,Z1062⟩,⟨(R u44 Z1820 44),(R Z5790 u107 107),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7337,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨Z500,(R Z4278 u107 107),Z500,Z500⟩,⟨(R u84 Z1219 84),(R Z5279 u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2018 71),Z6737,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3046 121),(R Z7749 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4454,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1423,Z5401,Z1423,Z1423⟩,⟨Z2334,(R Z6845 u28 28),Z2334,Z2334⟩,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3775,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,Z4771,Z935,Z935⟩,⟨(R Z1657 u128 128),Z5594,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2660,(R Z7130 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R u7 Z338 7),Z4028,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4890,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1865 u108 108),(R Z5814 u107 107),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2855,(R Z7472 u52 52),Z2855,Z2855⟩⟩,⟨⟨Z548,Z4306,Z548,Z548⟩,⟨(R u121 Z1268 121),Z5299,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u102 Z2068 102),Z6759,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u127 Z3255 127),(R Z7825 u52 52),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u71 Z740 71),Z4494,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1447,Z5436,Z1447,Z1447⟩,⟨(R u127 Z2441 127),Z6885,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3570,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u78 Z796 78),Z4625,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5490,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u57 Z2512 57),Z6920,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3829,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1006 84),Z4797,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1741,Z5641,Z1741,Z1741⟩,⟨Z2709,Z7204,Z2709,Z2709⟩⟩,⟨⟨(R u1 Z392 1),(R Z4219 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1145 7),Z5215,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u102 Z1956 102),Z5847,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2916,Z7581,Z2916,Z2916⟩⟩,⟨⟨(R Z596 u108 108),Z4375,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1338 u122 122),Z5347,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z6799,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),Z4663,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u127 Z1586 127),Z5526,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6972 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z304 7),Z3875,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1022 84),Z4824,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1788,Z5688,Z1788,Z1788⟩,⟨(R Z2766 u125 125),(R Z7276 u52 52),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4245,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1191,Z5242,Z1191,Z1191⟩,⟨(R u7 Z1987 7),Z6719,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),(R Z7676 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4424,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1377,(R Z5387 u107 107),Z1377,Z1377⟩,⟨(R u44 Z2259 44),(R Z6829 u28 28),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3670,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z897,Z4699,Z897,Z897⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5573,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2644,Z7017,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z326 71),Z3996,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1072,(R Z4871 u107 107),Z1072,Z1072⟩,⟨(R u44 Z1827 44),(R Z5794 u107 107),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2826,(R Z7356 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z515,Z4284,Z515,Z515⟩,⟨Z1223,(R Z5283 u107 107),Z1223,Z1223⟩,⟨(R u71 Z2023 71),Z6743,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3059 121),(R (R Z7766 u28 28) u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4459,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1427,Z5412,Z1427,Z1427⟩,⟨(R (R Z2344 u110 110) u125 125),Z6857,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3449⟩⟩,⟨⟨⟨Z163,Z3783,Z163,Z163⟩,⟨Z943,Z4777,Z943,Z943⟩,⟨(R u1 Z1666 1),(R Z5619 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2664,Z7155,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z342 7),Z4038,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1116,Z4895,Z1116,Z1116⟩,⟨(R Z1869 u108 108),Z5821,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u127 Z2862 127),(R Z7502 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u44 Z555 44),Z4315,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u121 Z1276 121),Z5305,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u102 Z2072 102),Z6768,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z748 71),Z4506,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5448,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u46 Z2458 46),Z6889,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u78 Z800 78),Z4640,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u126 Z1544 126),Z5497,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2538 121),Z6927,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R Z268 u14 14),Z3835,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u84 Z1010 84),Z4806,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5672 u107 107),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2713,Z7220,Z2713,Z2713⟩⟩,⟨⟨(R u65 Z415 65),Z4226,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1158 71),(R Z5226 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z1963 102),Z5855,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z2926 u128 128),Z7612,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z615,Z4394,Z615,Z615⟩,⟨Z1355,Z5355,Z1355,Z1355⟩,⟨(R u44 Z2191 44),Z6807,(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),Z4675,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1591,(R Z5552 u107 107),Z1591,Z1591⟩,⟨(R Z2607 u122 122),Z6979,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u7 Z309 7),Z3923,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1044,Z4836,Z1044,Z1044⟩,⟨Z1797,Z5695,Z1797,Z1797⟩,⟨(R Z2771 u125 125),Z7308,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u106 Z481 106),Z4255,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R Z1205 u20 20),Z5250,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1995 7),Z6724,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3018,Z7712,Z3018,Z3018⟩⟩,⟨⟨(R u78 Z686 78),Z4438,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1388,Z5392,Z1388,Z1388⟩,⟨(R u44 (R Z2264 u42 42) 44),Z6833,(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3732,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z904 84),Z4714,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1638,Z5579,Z1638,Z1638⟩,⟨Z2649,(R Z7043 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z330 71),Z4004,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1076,Z4877,Z1076,Z1076⟩,⟨(R u44 Z1836 44),(R Z5799 u107 107),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2847 u63 63),Z7385,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z525,Z4288,Z525,Z525⟩,⟨(R u84 Z1227 84),Z5288,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2052 u38 38),Z6749,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),Z7797,(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4464,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 Z1431 84),Z5419,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6863,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3472⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3789,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z950 84),Z4782,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u65 Z1692 65),Z5625,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u84 Z2696 84),(R Z7178 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z362 71),Z4044,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1124,(R Z5199 u107 107),Z1124,Z1124⟩,⟨(R Z1894 u38 38),Z5826,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2869 127),(R Z7510 u52 52),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u44 Z564 44),(R Z4334 u107 107),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1282,Z5319,Z1282,Z1282⟩,⟨Z2076,Z6780,Z2076,Z2076⟩,Z3317⟩,⟨⟨Z775,(R Z4594 u107 107),Z775,Z775⟩,⟨Z1476,Z5452,Z1476,Z1476⟩,⟨(R u46 (R u44 Z2465 44) 46),Z6893,(R u46 (R u44 Z2465 44) 46),(R u46 (R u44 Z2465 44) 46)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z809,Z4649,Z809,Z809⟩,⟨Z1554,Z5509,Z1554,Z1554⟩,⟨(R u121 Z2547 121),(R Z6949 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u78 Z287 78),Z3858,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u84 Z1014 84),Z4814,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1754,(R Z5677 u107 107),Z1754,Z1754⟩,⟨(R (R Z2741 u54 54) u61 61),Z7241,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),Z4231,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1167 71),Z5230,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5864,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u57 Z2939 57),Z7634,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u78 Z628 78),Z4400,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1364 u28 28),Z5359,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2198 44),Z6813,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z873,Z4683,Z873,Z873⟩,⟨(R u127 Z1597 127),(R Z5557 u107 107),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2613,Z6987,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z317 7),Z3983,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1054,Z4843,Z1054,Z1054⟩,⟨(R Z1816 u107 107),Z5702,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u126 Z2807 126),Z7320,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4264,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1212,Z5255,Z1212,Z1212⟩,⟨(R u71 Z2010 71),Z6731,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3032 57),(R (R Z7739 u28 28) u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4447,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1392,Z5397,Z1392,Z1392⟩,⟨(R u46 Z2304 46),(R Z6840 u28 28),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3428⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3754,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z915,Z4723,Z915,Z915⟩,⟨Z1649,Z5590,Z1649,Z1649⟩,⟨Z2656,Z7075,Z2656,Z2656⟩⟩,⟨⟨Z334,Z4022,Z334,Z334⟩,⟨Z1088,Z4884,Z1088,Z1088⟩,⟨Z1854,(R Z5808 u107 107),Z1854,Z1854⟩,⟨(R Z2851 u63 63),(R Z7446 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z544 u107 107),Z4298,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u57 Z1239 57),Z5293,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u102 Z2059 102),(R Z6754 u28 28),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),Z7802,(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),Z4486,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u84 Z1437 84),Z5429,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2427 u63 63),Z6868,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3500⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3806,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z969,Z4787,Z969,Z969⟩,⟨(R u65 Z1700 65),Z5629,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u84 Z2701 84),Z7188,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z366 71),Z4195,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1128,Z5203,Z1128,Z1128⟩,⟨(R u102 Z1900 102),Z5833,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7520 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z578,Z4344,Z578,Z578⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5328,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2097 57),Z6785,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3323⟩,⟨⟨(R Z782 u14 14),(R Z4604 u107 107),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R Z1495 u125 125),(R Z5477 u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2489,Z6898,Z2489,Z2489⟩,Z3547⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31055 ok31055)
