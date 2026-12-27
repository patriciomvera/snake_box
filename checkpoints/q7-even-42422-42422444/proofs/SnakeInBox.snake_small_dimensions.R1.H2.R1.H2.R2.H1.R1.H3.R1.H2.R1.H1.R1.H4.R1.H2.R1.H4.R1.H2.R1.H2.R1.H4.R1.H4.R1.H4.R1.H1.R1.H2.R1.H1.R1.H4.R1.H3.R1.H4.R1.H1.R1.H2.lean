import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s25439 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 7896161319033439420456) (lf 155659) (lf 155659)) (node (lf 57727112241161) (lf 7305604282303086018568) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972615) (lf 7305766433879904206896) (lf 14966972615) (lf 14966972615)) (lf 3178765)) (node (node (lf 5435957261) (lf 8634103141776224976940) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 6124985642184786214924) (lf 7449468971) (lf 7449468971)) (lf 53332287332377) (lf 92365419511819)) (node (node (lf 2214797321) (lf 8633995060882726027318) (lf 2214797321) (lf 2214797321)) (node (lf 450585) (lf 7969930265536739541004) (lf 450585) (lf 450585)) (lf 1044961022799544484) (lf 8633832914803465977880)) (node (node (lf 14966579355) (lf 1053958868151566420) (lf 14966579355) (lf 14966579355)) (node (lf 7047159879) (lf 7674593220167616217120) (lf 7047159879) (lf 7047159879)) (lf 131407411994831) (lf 8634112137980363456536))) (node (node (node (lf 1613989) (lf 1026913080728879144) (lf 1613989) (lf 1613989)) (node (lf 128104984289445) (lf 7305649318299359805448) (lf 128104984289445) (lf 128104984289445)) (node (lf 14027423888) (lf 7674728344649111994430) (lf 14027423888) (lf 14027423888)) (lf 3195163)) (node (node (lf 7674638256168252833928) (lf 7822338320538517733428) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62125695672361) (lf 6051225687487578062860) (lf 62125695672361) (lf 62125695672361)) (lf 122610245001371) (lf 100063074762759)) (node (node (lf 972865490711134344) (lf 8412697182392592056374) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 102816283967642) (lf 8191147083631627206676) (lf 102816283967642) (lf 102816283967642)) (lf 128108608413863) (lf 8043591147639215128600)) (node (node (lf 88521156264080) (lf 8486529212276024311894) (lf 88521156264080) (lf 88521156264080)) (node (lf 58829979623499) (lf 7969885240535582031904) (lf 58829979623499) (lf 58829979623499)) (lf 974947) (lf 8412526031313100505116))) (node (node (node (lf 1155085) (lf 8043600165833586163756) (lf 1155085) (lf 1155085)) (node (lf 129205167038635) (lf 7305766411889671651336) (lf 129205167038635) (lf 129205167038635)) (node (lf 118761551708356) (lf 8781695118660283990078) (lf 118761551708356) (lf 118761551708356)) (lf 3350935)) (node (node (lf 12147957909) (lf 963869282746941492) (lf 12147957909) (lf 12147957909)) (node (lf 3557187619) (lf 7010510422517748121612) (lf 3557187619) (lf 3557187619)) (lf 122610245099727) (lf 119853210615819)) (node (node (lf 18143888236565) (lf 954875277631717452) (lf 18143888236565) (lf 18143888236565)) (node (lf 401441) (lf 7969741119849947774998) (lf 401441) (lf 401441)) (lf 7047258153) (lf 837753101091291160)) (node (node (lf 12148088997) (lf 1053967664244621408) (lf 12148088997) (lf 12148088997)) (node (lf 44535388872717) (lf 8560172045895129923620) (lf 44535388872717) (lf 44535388872717)) (lf 974903) (lf 6715389554328785485864))) (node (node (node (lf 253963) (lf 954857686519414828) (lf 253963) (lf 253963)) (node (lf 97318390292645) (lf 8781541966586139164680) (lf 97318390292645) (lf 97318390292645)) (node (lf 135804250415303) (lf 8560262136579375169606) (lf 135804250415303) (lf 135804250415303)) (lf 756688302966505483)) (node (node (lf 118209782161559) (lf 1026919678603984948) (lf 118209782161559) (lf 118209782161559)) (node (lf 12148048020) (lf 7969849200743446724620) (lf 12148048020) (lf 12148048020)) (lf 6913040483) (lf 7895909108658213191704)) (node (node (lf 2214846491) (lf 112157703012428) (lf 2214846491) (lf 2214846491)) (node (lf 125358554316997) (lf 8560262110191096102934) (lf 125358554316997) (lf 125358554316997)) (lf 131407411962027) (lf 963853889584152600)) (node (node (lf 127005875314855) (lf 7969624018563054534664) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436465223) (lf 7674728331454972461094) (lf 5436465223) (lf 5436465223)) (lf 7919747134) (lf 6863008542915004121128)))) (node (node (node (node (lf 548883) (lf 8486457129393218813992) (lf 548883) (lf 548883)) (node (lf 2751766537) (lf 6051252706886319079432) (lf 2751766537) (lf 2751766537)) (node (lf 1712209) (lf 7674728336952530599984) (lf 1712209) (lf 1712209)) (lf 3211535)) (node (node (lf 3288604689) (lf 6863008549512073887796) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 7231790286609372577804) (lf 11879702699) (lf 11879702699)) (lf 119311441764505) (lf 837764092583575563)) (node (node (lf 88520954929301) (lf 954863183003811894) (lf 88520954929301) (lf 88520954929301)) (node (lf 1405152774043533336) (lf 5903633724897170210836) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 61029942616135) (lf 7527046284777389129752)) (node (node (lf 1318945) (lf 8634112170965712289876) (lf 1318945) (lf 1318945)) (node (lf 7047094341) (lf 7969786161343779700768) (lf 7047094341) (lf 7047094341)) (lf 131407344681134) (lf 6641584557038233780252))) (node (node (node (lf 319495) (lf 1026913081534218280) (lf 319495) (lf 319495)) (node (lf 1044931881915957412) (lf 6494001586253917896712) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5704933443) (lf 7969885257028256448574) (lf 5704933443) (lf 5704933443)) (lf 3195173)) (node (node (lf 1220629) (lf 8412634130898297126964) (lf 1220629) (lf 1220629)) (node (lf 91882494582086001678942224) (lf 7231817308207136849932) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 122060489179290) (lf 1035930175722176523)) (node (node (lf 50031738740763) (lf 1026920777310273590) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341815) (lf 7969885233938512265236) (lf 4228341815) (lf 4228341815)) (lf 9076870068535266394278) (lf 8633886957998994522136)) (node (node (lf 6644129827) (lf 1035945569556414550) (lf 6644129827) (lf 6644129827)) (node (lf 120410416455883) (lf 8191327234213792120864) (lf 120410416455883) (lf 120410416455883)) (lf 811059) (lf 8412535038512355262492))) (node (node (node (lf 11611021453) (lf 819749697698054188) (lf 11611021453) (lf 11611021453)) (node (lf 1053944579064430763) (lf 8560145008904202862600) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 118761551593620) (lf 7969903274725300846660) (lf 118761551593620) (lf 118761551593620)) (lf 3342663)) (node (node (lf 14295474325) (lf 963869283820683316) (lf 14295474325) (lf 14295474325)) (node (lf 12550840499) (lf 8781397853597086302220) (lf 12550840499) (lf 12550840499)) (lf 122610177982622) (lf 126450683084807)) (node (node (lf 17594132414476) (lf 963882476886474828) (lf 17594132414476) (lf 17594132414476)) (node (lf 5033746499) (lf 7969849206241004863510) (lf 5033746499) (lf 5033746499)) (lf 128108608659625) (lf 8412634115505134338072)) (node (node (lf 125906229502117) (lf 128650377511008) (lf 125906229502117) (lf 125906229502117)) (node (lf 43985633050636) (lf 8191327236412815376420) (lf 43985633050636) (lf 43985633050636)) (lf 2023639) (lf 774711501327269928))) (node (node (node (lf 647215) (lf 8486466138791496826924) (lf 647215) (lf 647215)) (node (lf 792728653582860428) (lf 8191291192222633558024) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8191327264458147414166) (lf 8781695123058330501190) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 756690501989793803)) (node (node (lf 117659959279767) (lf 7822257256844736544822) (lf 117659959279767) (lf 117659959279767)) (node (lf 3691307031) (lf 7969876222341210996748) (lf 3691307031) (lf 3691307031)) (lf 15772459235) (lf 702645112269930520)) (node (node (lf 2080595991) (lf 1035940071998275660) (lf 2080595991) (lf 2080595991)) (node (lf 14362984647) (lf 7231844337501482516506) (lf 14362984647) (lf 14362984647)) (lf 130857656139946) (lf 963853890657894424)) (node (node (lf 1035927981531660455) (lf 5903624711100845686792) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 6375989323) (lf 7969930279830390702118) (lf 6375989323) (lf 6375989323)) (lf 3187075) (lf 819747497601056808)))) (node (node (node (node (lf 1220745) (lf 8412679160297501147176) (lf 1220745) (lf 1220745)) (node (lf 7046832169) (lf 7231844327605877866504) (lf 7046832169) (lf 7046832169)) (node (lf 7584096337) (lf 7969885249331675054128) (lf 7584096337) (lf 7584096337)) (lf 3326223)) (node (node (lf 11879456909) (lf 8043600170231632674868) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 7969660049559096819724) (lf 11745452199) (lf 11745452199)) (lf 1794139) (lf 819754091852234763)) (node (node (lf 119307280507017) (lf 954863184077553718) (lf 119307280507017) (lf 119307280507017)) (node (lf 34088820228122) (lf 7231817312605183361044) (lf 34088820228122) (lf 34088820228122)) (lf 61029808136231) (lf 8412490000317058220056)) (node (node (lf 2214797329) (lf 8412697199984778100822) (lf 2214797329) (lf 2214797329)) (node (lf 7046995977) (lf 7674701306558673305632) (lf 7046995977) (lf 7046995977)) (lf 62129856913457) (lf 6641602571436743295004))) (node (node (node (lf 9740061028098951421958) (lf 7896017206044386557996) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1400875) (lf 7674593206973476683784) (lf 1400875) (lf 1400875)) (node (lf 14698586323) (lf 8560199081786545356862) (lf 14698586323) (lf 14698586323)) (lf 3260711)) (node (node (lf 46732801155093) (lf 7896161325630509187124) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318457409704) (lf 6051252709085342334988) (lf 97318457409704) (lf 97318457409704)) (lf 53332690034775) (lf 112156629106699)) (node (node (lf 102815008792731) (lf 8486529194683838267446) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015844192430) (lf 8781695095570539806740) (lf 105015844192430) (lf 105015844192430)) (lf 9076870067985174806694) (lf 7896026202248525037592)) (node (node (lf 55528894308389) (lf 1053962166686449754) (lf 55528894308389) (lf 55528894308389)) (node (lf 119860593524939) (lf 7969759141945038684196) (lf 119860593524939) (lf 119860593524939)) (lf 2023603) (lf 963856088607408156))) (node (node (node (lf 11611119757) (lf 8633995055385167888428) (lf 11611119757) (lf 11611119757)) (node (lf 26941055131685) (lf 7969876220142187741192) (lf 26941055131685) (lf 26941055131685)) (node (lf 48934106488855) (lf 8560262135479863541828) (lf 48934106488855) (lf 48934106488855)) (lf 3342687)) (node (node (lf 1237015) (lf 8634058110177997701172) (lf 1237015) (lf 1237015)) (node (lf 3557187621) (lf 7453250294686092181516) (lf 3557187621) (lf 3557187621)) (lf 53332690018337) (lf 1035953265466703883)) (node (node (lf 88521223397517) (lf 981896875395989580) (lf 88521223397517) (lf 88521223397517)) (node (lf 5704884293) (lf 7674728322658879438870) (lf 5704884293) (lf 5704884293)) (lf 1925227) (lf 7896161310237346398232)) (node (node (lf 1368103) (lf 1053968764158951526) (lf 1368103) (lf 1368103)) (node (lf 114362968260804) (lf 7969786164642314584102) (lf 114362968260804) (lf 114362968260804)) (lf 16577650871) (lf 7822230227550390878248))) (node (node (node (lf 1695889) (lf 8412697176895033917484) (lf 1695889) (lf 1695889)) (node (lf 96768634421388) (lf 8560262102494514708488) (lf 96768634421388) (lf 96768634421388)) (node (lf 9076798001593970114710) (lf 8781623070961850581072) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 918820090991050763)) (node (node (lf 18143619768329) (lf 8412553067204515938358) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642742935) (lf 8191246158425383026700) (lf 105015642742935) (lf 105015642742935)) (lf 57181383442500) (lf 6862945483724127797272)) (node (node (lf 6375596055) (lf 8486466160781729382484) (lf 6375596055) (lf 6375596055)) (node (lf 126458200178887) (lf 7969849208440028119066) (lf 126458200178887) (lf 126458200178887)) (lf 62129856929895) (lf 981868289167409176)) (node (node (lf 2751782949) (lf 7010438362724686807048) (lf 2751782949) (lf 2751782949)) (node (lf 7449862223) (lf 7969786166841337839658) (lf 7449862223) (lf 7449862223)) (lf 3252619) (lf 7896044225443127574568)))) (node (node (node (node (lf 1351821) (lf 8412697174696010661928) (lf 1351821) (lf 1351821)) (node (lf 97318121824393) (lf 8191075019440519381000) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912791199888) (lf 8560262124484747264048) (lf 114912791199888) (lf 114912791199888)) (lf 3227927)) (node (node (lf 14026940553) (lf 8633895980591412068404) (lf 14026940553) (lf 14026940553)) (node (lf 16040452263) (lf 6272568601973985820684) (lf 16040452263) (lf 16040452263)) (lf 51683154018330) (lf 98963563118603)) (node (node (lf 119307817394313) (lf 8486466144289054965814) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015911211163) (lf 7231844334202947633172) (lf 105015911211163) (lf 105015911211163)) (lf 128108608643239) (lf 6862999526919656341528)) (node (node (lf 88521223381137) (lf 1026938369496318038) (lf 88521223381137) (lf 88521223381137)) (node (lf 7047159817) (lf 7305793446681575456800) (lf 7047159817) (lf 7047159817)) (lf 62129789796400) (lf 6715425576528734748700))) (node (node (node (lf 106507) (lf 810742498443296812) (lf 106507) (lf 106507)) (node (lf 90068884478223274941366282) (lf 7305703361494888349704) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48384216547396) (lf 8191327250706466537534) (lf 48384216547396) (lf 48384216547396)) (lf 3309867)) (node (node (lf 10182981059645553180693) (lf 8486457135990288580660) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 97318323159184) (lf 7969714092754625363980) (lf 97318323159184) (lf 97318323159184)) (lf 6510338127) (lf 1035944469373550603)) (node (node (lf 102265185861787) (lf 1035927977370370102) (lf 102265185861787) (lf 102265185861787)) (node (lf 860289795624386718) (lf 8191075027137100775446) (lf 860289795624386718) (lf 860289795624386718)) (lf 7584161895) (lf 8486322012608304431128)) (node (node (lf 10773348927599102173218) (lf 8634112174264247173210) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1679437) (lf 7674701308757696561188) (lf 1679437) (lf 1679437)) (lf 135255098540210) (lf 1035913683048071196))) (node (node (node (lf 918828892453732493) (lf 954857685445673004) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 26391299309604) (lf 7674737322161552801800) (lf 26391299309604) (lf 26391299309604)) (node (lf 4353854988144777674774) (lf 8191291226307494019142) (lf 4353854988144777674774) (lf 4353854988144777674774)) (lf 3342703)) (node (node (lf 84023517438318590189256710) (lf 1053941275965521972) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 99517816152213) (lf 8781415867995595816972) (lf 99517816152213) (lf 99517816152213)) (lf 53332622901280) (lf 6198808653873847435288)) (node (node (lf 87971467575436) (lf 981896876469731404) (lf 87971467575436) (lf 87971467575436)) (node (lf 125908377247941) (lf 8560181045397803286550) (lf 125908377247941) (lf 125908377247941)) (lf 60480320978986) (lf 8486457120597125791768)) (node (node (lf 88859811120685952419553286) (lf 6272523563778688778248) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 112713499443340) (lf 8191210143922015158310) (lf 112713499443340) (lf 112713499443340)) (lf 7986864223) (lf 8412526037910170271784))) (node (node (node (lf 113261375897744) (lf 1026915279752134700) (lf 113261375897744) (lf 113261375897744)) (node (lf 4228259887) (lf 5534689831825006821388) (lf 4228259887) (lf 4228259887)) (node (lf 6510288983) (lf 8560289168072744091736) (lf 6510288983) (lf 6510288983)) (lf 1053928081825431563)) (node (node (lf 48929945346057) (lf 8043699250522946633782) (lf 48929945346057) (lf 48929945346057)) (node (lf 1107986125593821334) (lf 7969903243938975268876) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 128108474425541) (lf 8043537104443686584344)) (node (node (lf 12819112095) (lf 8486484175180238897236) (lf 12819112095) (lf 12819112095)) (node (lf 4765294601) (lf 8191327230915257237530) (lf 4765294601) (lf 4765294601)) (lf 7584210991) (lf 83570400690200)) (node (node (lf 26940786663433) (lf 7969669054559328321544) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040730831) (lf 8560145027595900534826) (lf 16040730831) (lf 16040730831)) (lf 3211529) (lf 7896125290236420390952))))) (node (node (node (node (node (lf 286731) (lf 8043735271623384268840) (lf 286731) (lf 286731)) (node (lf 3288670245) (lf 7674539163777948139528) (lf 3288670245) (lf 3288670245)) (node (lf 16040714439) (lf 7969849220534656024624) (lf 16040714439) (lf 16040714439)) (lf 3195149)) (node (node (lf 2214731785) (lf 1026915280557473836) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 6272559594774731063308) (lf 4228243495) (lf 4228243495)) (lf 5973385241) (lf 1035920280117379083)) (node (node (lf 48930482233353) (lf 918834387058524214) (lf 48930482233353) (lf 48930482233353)) (node (lf 434217) (lf 8191327223218675843084) (lf 434217) (lf 434217)) (lf 125909249589412) (lf 756688307798474776)) (node (node (lf 12819095703) (lf 116555749523540) (lf 12819095703) (lf 12819095703)) (node (lf 5973270537) (lf 7969741125347505913888) (lf 5973270537) (lf 5973270537)) (lf 131407411994799) (lf 1035911484695953432))) (node (node (node (lf 882795696851353736) (lf 1035920280117837864) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 128104447385737) (lf 7674584199774221926408) (lf 128104447385737) (lf 128104447385737)) (node (lf 1728595) (lf 7969876249829001691198) (lf 1728595) (lf 1728595)) (lf 3277083)) (node (node (lf 1543675923) (lf 7896125296833490157620) (lf 1543675923) (lf 1543675923)) (node (lf 3288702993) (lf 6125012663782550487052) (lf 3288702993) (lf 3288702993)) (lf 120410684874907) (lf 100063074762763)) (node (node (lf 972865490711117960) (lf 8486484158687564480566) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1564735) (lf 7969849205141493235732) (lf 1564735) (lf 1564735)) (lf 127008828350631) (lf 810731502253277208)) (node (node (lf 2617548835) (lf 8634103164865969160278) (lf 2617548835) (lf 2617548835)) (node (lf 58829979607107) (lf 8560181050895361425440) (lf 58829979607107) (lf 58829979607107)) (lf 974931) (lf 8486313007608072929308))) (node (node (node (lf 42334217805837) (lf 819749696624312364) (lf 42334217805837) (lf 42334217805837)) (node (lf 129205167055019) (lf 7674701293364533772296) (lf 129205167055019) (lf 129205167055019)) (node (lf 118761551708308) (lf 7674737355146901635140) (lf 118761551708308) (lf 118761551708308)) (lf 3227975)) (node (node (lf 14295441557) (lf 8412679166894570913844) (lf 14295441557) (lf 14295441557)) (node (lf 3557187603) (lf 7305658327697637818380) (lf 3557187603) (lf 3557187603)) (lf 122610245099679) (lf 1035947767908483083)) (node (node (lf 18143888236557) (lf 8486457149184428113996) (lf 18143888236557) (lf 18143888236557)) (node (lf 4161142816) (lf 7010555464011580047382) (lf 4161142816) (lf 4161142816)) (lf 7584161833) (lf 7822338305145354944536)) (node (node (lf 125906229469349) (lf 125351842578528) (lf 125906229469349) (lf 125906229469349)) (node (lf 43985633099844) (lf 7674737337554715590692) (lf 43985633099844) (lf 43985633099844)) (lf 7986798679) (lf 7822194198753371848744))) (node (node (node (lf 385035) (lf 8043744281021662281772) (lf 385035) (lf 385035)) (node (lf 97318390292621) (lf 7674755336560062316552) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311441649815) (lf 8781623065464292442182) (lf 119311441649815) (lf 119311441649815)) (lf 837753097467133963)) (node (node (lf 100066162573463) (lf 8634112153373526245428) (lf 100066162573463) (lf 100066162573463)) (node (lf 1499191) (lf 8781505939988143390732) (lf 1499191) (lf 1499191)) (lf 7181475939) (lf 8412417942723020161048)) (node (node (lf 2214846487) (lf 8486529206778466173004) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 8781623039076013375510) (lf 1630279) (lf 1630279)) (lf 131407411765419) (lf 8412679151501408124952)) (node (node (lf 100067236446375) (lf 8190984947447971807240) (lf 100067236446375) (lf 100067236446375)) (node (lf 6376005711) (lf 7674737338654227218470) (lf 6376005711) (lf 6376005711)) (lf 7919616062) (lf 7822239234749645635624)))) (node (node (node (node (lf 548899) (lf 8634031081983163662376) (lf 548899) (lf 548899)) (node (lf 7046766629) (lf 6125039683181291503624) (lf 7046766629) (lf 7046766629)) (node (lf 6510223437) (lf 7969876242132420296752) (lf 6510223437) (lf 6510223437)) (lf 3244303)) (node (node (lf 5436088337) (lf 7527091336166825705524) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 7305577262904345001996) (lf 11879702695) (lf 11879702695)) (lf 14564384921) (lf 918828887084204043)) (node (node (lf 119307280507029) (lf 8412670160794827784246) (lf 119307280507029) (lf 119307280507029)) (node (lf 1531963) (lf 7010438369321756573716) (lf 1531963) (lf 1531963)) (lf 61029942616103) (lf 7822194189957278826520)) (node (node (lf 2214830105) (lf 1035944470044786772) (lf 2214830105) (lf 2214830105)) (node (lf 5436383241) (lf 8191147090228696973344) (lf 5436383241) (lf 5436383241)) (lf 131407076245678) (lf 7822176177757792567324))) (node (node (node (lf 581639) (lf 1053934679298490408) (lf 581639) (lf 581639)) (node (lf 1044928033423917192) (lf 7010510420318724866056) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5704933395) (lf 8191246185913173721150) (lf 5704933395) (lf 5704933395)) (lf 3162407)) (node (node (lf 46732801122323) (lf 8486421107193269551156) (lf 46732801122323) (lf 46732801122323)) (node (lf 97318524526761) (lf 7453178237092054122508) (lf 97318524526761) (lf 97318524526761)) (lf 120410617757850) (lf 1053944574500093963)) (node (node (lf 85231410240267290920763402) (lf 1035927976699232310) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911309487) (lf 7674755343157132083220) (lf 105015911309487) (lf 105015911309487)) (lf 8781695141208057757862) (lf 810731503327019032)) (node (node (lf 1351717) (lf 1053959968065929302) (lf 1351717) (lf 1351717)) (node (lf 129206509478091) (lf 8781695102167609573408) (lf 129206509478091) (lf 129206509478091)) (lf 64877763379250) (lf 819740901605031964))) (node (node (node (lf 95118293082253) (lf 7822338316140471222316) (lf 95118293082253) (lf 95118293082253)) (node (lf 128655344107691) (lf 7305793433487435923464) (lf 128655344107691) (lf 128655344107691)) (node (lf 1761367) (lf 7969930296323065118788) (lf 1761367) (lf 1761367)) (lf 3195211)) (node (node (lf 117110136348821) (lf 981883681256456244) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550856883) (lf 7010528436916257636364) (lf 12550856883) (lf 12550856883)) (lf 122610177917086) (lf 126450683084811)) (node (node (lf 15944663597068) (lf 8412679180088710447180) (lf 15944663597068) (lf 15944663597068)) (node (lf 1613893) (lf 8191210135125922136086) (lf 1613893) (lf 1613893)) (lf 15638257833) (lf 8486421091800106762264)) (node (node (lf 15369347237) (lf 8634112179761805312100) (lf 15369347237) (lf 15369347237)) (node (lf 114912724082885) (lf 8560262117887677497380) (lf 114912724082885) (lf 114912724082885)) (lf 2023607) (lf 8412490009113151242280))) (node (node (node (lf 81605370723245044590002182) (lf 8634040091381441675308) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96768634470564) (lf 8560226073697495678984) (lf 96768634470564) (lf 96768634470564)) (node (lf 9076798002144061571222) (lf 7969930299621600002122) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 810733698323546123)) (node (node (lf 1253401) (lf 7896044233139708969014) (lf 1253401) (lf 1253401)) (node (lf 7986405415) (lf 8560172032700990390284) (lf 7986405415) (lf 7986405415)) (lf 15772475619) (lf 6346436649659320827928)) (node (node (lf 4228112411) (lf 1053954470507790412) (lf 4228112411) (lf 4228112411)) (node (lf 15436726471) (lf 7969741122048971030554) (lf 15436726471) (lf 15436726471)) (lf 130857655943338) (lf 981868288093667352)) (node (node (lf 126456052433063) (lf 7010429355525432049672) (lf 126456052433063) (lf 126456052433063)) (node (lf 7449731147) (lf 8781623047872106397734) (lf 7449731147) (lf 7449731147)) (lf 3195139) (lf 8633895973994342301736)))) (node (node (node (node (lf 1351817) (lf 8486466136592473571368) (lf 1351817) (lf 1351817)) (node (lf 7046766601) (lf 7305631303900850290696) (lf 7046766601) (lf 7046766601)) (node (lf 6510223377) (lf 7969903263730184568880) (lf 6510223377) (lf 6510223377)) (lf 3195157)) (node (node (lf 14026940557) (lf 819754094670823476) (lf 14026940557) (lf 14026940557)) (node (lf 12819226795) (lf 8191020978444014092300) (lf 12819226795) (lf 12819226795)) (lf 52232909840411) (lf 981883680853491723)) (node (node (lf 88520954912905) (lf 8043744286519220420662) (lf 88520954912905) (lf 88520954912905)) (node (lf 32438948806682) (lf 6051252713483388846100) (lf 32438948806682) (lf 32438948806682)) (lf 4353927054535982596166) (lf 8633850929201975492632)) (node (node (lf 6509830169) (lf 8486484176279750525014) (lf 6509830169) (lf 6509830169)) (node (lf 7047159889) (lf 7969849211738563002400) (lf 7047159889) (lf 7047159889)) (lf 62129856716849) (lf 7822194192156302082076))) (node (node (node (lf 11342651529) (lf 8043591158634331406380) (lf 11342651529) (lf 11342651529)) (node (lf 58827026571307) (lf 7969741112153366380552) (lf 58827026571307) (lf 58827026571307)) (node (lf 14698602707) (lf 7969930293024530235454) (lf 14698602707) (lf 14698602707)) (lf 3309863)) (node (node (lf 46732801187861) (lf 8043735278220454035508) (lf 46732801187861) (lf 46732801187861)) (node (lf 797232803100295312) (lf 6125039685380314759180) (lf 797232803100295312) (lf 797232803100295312)) (lf 6510338139) (lf 1035940071326973963)) (node (node (lf 120407194837147) (lf 8634103147273783115830) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015844192414) (lf 7010483406417541988374) (lf 105015844192414) (lf 105015844192414)) (lf 1908841) (lf 8043600154838469885976)) (node (node (lf 55528894341157) (lf 119854284406874) (lf 55528894341157) (lf 55528894341157)) (node (lf 128656686547147) (lf 7674638258362913259556) (lf 128656686547147) (lf 128656686547147)) (lf 1859795) (lf 8634040082585348653084))) (node (node (node (lf 13758603405) (lf 918828889500385324) (lf 13758603405) (lf 13758603405)) (node (lf 26941055131661) (lf 8560172030501967134728) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232641372183) (lf 8781623064364780814404) (lf 52232641372183) (lf 52232641372183)) (lf 3342697)) (node (node (lf 47830836387863) (lf 981883682330198068) (lf 47830836387863) (lf 47830836387863)) (node (lf 3557187605) (lf 7969759128750899150860) (lf 3557187605) (lf 3557187605)) (lf 53332689952801) (lf 125351842578443)) (node (node (lf 86322065875085) (lf 8412697194487219961932) (lf 86322065875085) (lf 86322065875085)) (node (lf 6778626117) (lf 8560172038198548529174) (lf 6778626117) (lf 6778626117)) (lf 61030076801099) (lf 8043735262827291246616)) (node (node (lf 88858040197222780681601030) (lf 5460866824533992112136) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 936861435992506508) (lf 7231979452087373643814) (lf 936861435992506508) (lf 936861435992506508)) (lf 16577798361) (lf 7896017203845363302440))) (node (node (node (lf 1433759) (lf 8486484153190006341676) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 8781623031379431981064) (lf 1433647) (lf 1433647)) (node (lf 1777753) (lf 8560289163674697580624) (lf 1777753) (lf 1777753)) (lf 981870486713761803)) (node (node (lf 2214797335) (lf 8486340043499488362550) (lf 2214797335) (lf 2214797335)) (node (lf 855784546461073558) (lf 8560181039900245147660) (lf 855784546461073558) (lf 855784546461073558)) (lf 57181383442468) (lf 7527028270378879615000)) (node (node (lf 6375858207) (lf 8634040113371674230868) (lf 6375858207) (lf 6375858207)) (node (lf 5436399685) (lf 8560145018799807512602) (lf 5436399685) (lf 5436399685)) (lf 7584211051) (lf 1026904284635856920)) (node (node (lf 22542605918217) (lf 7231799291609604079624) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448523) (lf 7305766430581369323562) (lf 14027448523) (lf 14027448523)) (lf 3318163) (lf 8043618178033072422952)))) (node (node (node (node (lf 1613965) (lf 8486484150990983086120) (lf 1613965) (lf 1613965)) (node (lf 128104984289447) (lf 8560009900915381501960) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912791199888) (lf 8781623053369664536624) (lf 114912791199888) (lf 114912791199888)) (lf 3277079)) (node (node (lf 11879587985) (lf 819754095744565300) (lf 11879587985) (lf 11879587985)) (node (lf 16040583343) (lf 7231799293808627335180) (lf 16040583343) (lf 16040583343)) (lf 50033282596890) (lf 837769590141796363)) (node (node (lf 720660063086346376) (lf 8634040096878999814198) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 104466155454634) (lf 7969714097152671875092) (lf 104466155454634) (lf 104466155454634)) (lf 131407277777095) (lf 7527082313574408159256)) (node (node (lf 88521290514584) (lf 1035945568885276758) (lf 88521290514584) (lf 88521290514584)) (node (lf 468422745127436356) (lf 7674728328156437577760) (lf 468422745127436356) (lf 468422745127436356)) (lf 62129789599792) (lf 7896017197248293535772))) (node (node (node (lf 221195) (lf 6863008545114027376684) (lf 221195) (lf 221195)) (node (lf 90068884532267569981440010) (lf 7674638242969750470664) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48384216547348) (lf 8560262132181328658494) (lf 48384216547348) (lf 48384216547348)) (lf 3178801)) (node (node (lf 10537345173) (lf 8634031088580233429044) (lf 10537345173) (lf 10537345173)) (node (lf 1466419) (lf 7969732107153134878732) (lf 1466419) (lf 1466419)) (lf 6510338079) (lf 1035945568885194763)) (node (node (lf 119857371906203) (lf 1053942375879884854) (lf 119857371906203) (lf 119857371906203)) (node (lf 516145) (lf 8560009908611962896406) (lf 516145) (lf 516145)) (lf 62129454243881) (lf 8633895965198249279512)) (node (node (lf 99517413531813) (lf 1035947768579670106) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535388921925) (lf 7969849213937586257956) (lf 44535388921925) (lf 44535388921925)) (lf 2023543) (lf 1053928081825988636))) (node (node (node (lf 253969) (lf 8412670155297269645356) (lf 253969) (lf 253969)) (node (lf 26391299309580) (lf 7969885227341442498568) (lf 26391299309580) (lf 26391299309580)) (node (lf 119311441748167) (lf 8560226107782356140102) (lf 119311441748167) (lf 119311441748167)) (lf 3252619)) (node (node (lf 84023517546408279848181766) (lf 98963563479092) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12148162724) (lf 7969786150348663422988) (lf 12148162724) (lf 12148162724)) (lf 53332622835744) (lf 6346382606463792283672)) (node (node (lf 86321998758028) (lf 1026932871938179148) (lf 86321998758028) (lf 86321998758028)) (node (lf 14295867589) (lf 8781541974282720559126) (lf 14295867589) (lf 14295867589)) (lf 60480320782378) (lf 8634031073187070640152)) (node (node (lf 88859811120685952352403462) (lf 7231754255613330292744) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114362968211596) (lf 8560145025396877279270) (lf 114362968211596) (lf 114362968211596)) (lf 7986864191) (lf 8486313014205142695976))) (node (node (node (lf 1187857) (lf 1035922479141093420) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 5682263784414951669772) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348761) (lf 8781650096957661364312) (lf 53332287348761) (lf 53332287348761)) (lf 85769423388683)) (node (node (lf 5972893719) (lf 918834385984782390) (lf 5972893719) (lf 5972893719)) (node (lf 1107989974220062870) (lf 8191264172823892541452) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 128108474179749) (lf 756688306724732952)) (node (node (lf 14966595743) (lf 8634058127770183745620) (lf 14966595743) (lf 14966595743)) (node (lf 5973352519) (lf 6125057710773940551712) (lf 5973352519) (lf 5973352519)) (lf 7449960551) (lf 8486529178191163850776)) (node (node (lf 57727649128487) (lf 8191029983444245594120) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893198023) (lf 7969903260431649685546) (lf 13893198023) (lf 13893198023)) (lf 3227913) (lf 918826689403387944))))) (node (node (node (node (node (lf 548875) (lf 954855486422417448) (lf 548875) (lf 548875)) (node (lf 26940786647049) (lf 7969687068957837836296) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040845519) (lf 8191210149419573297200) (lf 16040845519) (lf 16040845519)) (lf 3244301)) (node (node (lf 3288473609) (lf 8634112148975479734316) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 6493920523659648335884) (lf 7449468967) (lf 7449468967)) (lf 6510288921) (lf 810742494416699403)) (node (node (lf 5972959257) (lf 7896161326730020814902) (lf 5972959257) (lf 5972959257)) (node (lf 434201) (lf 8560289126291302236172) (lf 434201) (lf 434201)) (lf 127558718357668) (lf 6641602569237720039448)) (node (node (lf 14966579351) (lf 8634103163766457532500) (lf 14966579351) (lf 14966579351)) (node (lf 7047012361) (lf 7010555469509138186272) (lf 7047012361) (lf 7047012361)) (lf 131407344877774) (lf 1053925883205468184))) (node (node (node (lf 73735) (lf 1053934678895755304) (lf 73735) (lf 73735)) (node (lf 128104984289417) (lf 7969732104954111623176) (lf 128104984289417) (lf 128104984289417)) (node (lf 5839167571) (lf 7453376422963449479230) (lf 5839167571) (lf 5839167571)) (lf 3178785)) (node (node (lf 1812111379) (lf 8043699249423435006004) (lf 1812111379) (lf 1812111379)) (node (lf 7583703085) (lf 6272586616372495335436) (lf 7583703085) (lf 7583703085)) (lf 122060489244874) (lf 918836583665713163)) (node (node (lf 1269787) (lf 8634058111277509328950) (lf 1269787) (lf 1269787)) (node (lf 516155) (lf 7674728321559367811092) (lf 516155) (lf 516155)) (lf 131407143297191) (lf 8412526029114077249560)) (node (node (lf 2885984291) (lf 1026938370301657174) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 8560226086891635212320) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 974899) (lf 810733702350274588))) (node (node (node (lf 9887652997286160605194) (lf 8412535047308448284716) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 102266259734699) (lf 7969849198544423469064) (lf 102266259734699) (lf 102266259734699)) (node (lf 972894631594852500) (lf 7969885260326791331908) (lf 972894631594852500) (lf 972894631594852500)) (lf 3260743)) (node (node (lf 117110136316053) (lf 8486466143189543338036) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959873587) (lf 7453232280287582666764) (lf 3959873587) (lf 3959873587)) (lf 122610177982670) (lf 125351037239303)) (node (node (lf 15944730714125) (lf 8634031101774372962380) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 7969786155846221561878) (lf 4765294659) (lf 4765294659)) (lf 13282160193960349040680) (lf 7896125281440327368728)) (node (node (lf 15369314469) (lf 1053968763756265568) (lf 15369314469) (lf 15369314469)) (node (lf 43985633099788) (lf 7969885242734605287460) (lf 43985633099788) (lf 43985633099788)) (lf 7986667575) (lf 7895981175048344272936))) (node (node (node (lf 385055) (lf 963864884700430380) (lf 385055) (lf 385055)) (node (lf 95119232770189) (lf 8560199052099731406856) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609976533143) (lf 8560289158177139441734) (lf 122609976533143) (lf 122609976533143)) (lf 83569326358539)) (node (node (lf 117658348617879) (lf 1035926877858742324) (lf 117658348617879) (lf 117658348617879)) (node (lf 4228309031) (lf 7453367388276404027404) (lf 4228309031) (lf 4228309031)) (lf 7181492323) (lf 8486204919017992585240)) (node (node (lf 4228128799) (lf 8634103159368411021388) (lf 4228128799) (lf 4228128799)) (node (lf 6912925767) (lf 6051252716781923729434) (lf 6912925767) (lf 6912925767)) (lf 129207851638955) (lf 8486466127796380549144)) (node (node (lf 126455515512999) (lf 5534689829625983565832) (lf 126455515512999) (lf 126455515512999)) (node (lf 7449747535) (lf 7969885243834116915238) (lf 7449747535) (lf 7449747535)) (lf 7382745150) (lf 7896026211044618059816)))) (node (node (node (node (lf 9518817198302440800262) (lf 954855487496159272) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 57727112224777) (lf 6493974564656153624584) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583965261) (lf 8560172052492199690288) (lf 7583965261) (lf 7583965261)) (lf 3260687)) (node (node (lf 5436219409) (lf 7822239241346715402292) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 7453151215494289850380) (lf 12819243183) (lf 12819243183)) (lf 14564368537) (lf 1035922479140667403)) (node (node (lf 88520954929289) (lf 8486457137089800208438) (lf 88520954929289) (lf 88520954929289)) (node (lf 34088820293674) (lf 6051225691885624573972) (lf 34088820293674) (lf 34088820293674)) (lf 57731273252903) (lf 8043555118842196099096)) (node (node (lf 53328528777241) (lf 1053958868554301524) (lf 53328528777241) (lf 53328528777241)) (node (lf 7047159877) (lf 7231979448788838760480) (lf 7047159877) (lf 7047159877)) (lf 1076488969238724782) (lf 7895963154052764991516))) (node (node (node (lf 1122313) (lf 6715425585324827770924) (lf 1122313) (lf 1122313)) (node (lf 1044931881915957384) (lf 7231871349203642138632) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6107619411) (lf 8560181067388035842110) (lf 6107619411) (lf 6107619411)) (lf 3211559)) (node (node (lf 29139004497941) (lf 8633995059783214399540) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318390276241) (lf 8191048000041778364428) (lf 97318390276241) (lf 97318390276241)) (lf 999919527894007962) (lf 102262098051083)) (node (node (lf 85232590831888008332066826) (lf 1053942375477149750) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911309471) (lf 7969930269934786052116) (lf 105015911309471) (lf 105015911309471)) (lf 9076843046387410583718) (lf 6863008534118911098904)) (node (node (lf 29140078370853) (lf 1026940568519573594) (lf 29140078370853) (lf 29140078370853)) (node (lf 129207314784459) (lf 6494001601647080685604) (lf 129207314784459) (lf 129207314784459)) (lf 2023651) (lf 8412670146501176623132))) (node (node (node (lf 112710479126669) (lf 7896125292435443646508) (lf 112710479126669) (lf 112710479126669)) (node (lf 128655344124075) (lf 7453367386077380771848) (lf 128655344124075) (lf 128655344124075)) (node (lf 52232775721031) (lf 8560226106682844512324) (lf 52232775721031) (lf 52232775721031)) (lf 3342673)) (node (node (lf 14295670933) (lf 8412697181293080428596) (lf 14295670933) (lf 14295670933)) (node (lf 102266796671155) (lf 7231889365801174908940) (lf 102266796671155) (lf 102266796671155)) (lf 122609909481630) (lf 128649974775819)) (node (node (lf 17594132365324) (lf 8634040108973627719756) (lf 17594132365324) (lf 17594132365324)) (node (lf 5704818755) (lf 7305793441184017317910) (lf 5704818755) (lf 5704818755)) (lf 15638241449) (lf 8633995044390051610648)) (node (node (lf 15369412773) (lf 1035953266137808996) (lf 15369412773) (lf 15369412773)) (node (lf 114912724082829) (lf 8781623046772594769956) (lf 114912724082829) (lf 114912724082829)) (lf 16577781975) (lf 774711502401011752))) (node (node (node (lf 1302673) (lf 963864885774172204) (lf 1302673) (lf 1302673)) (node (lf 96768634470540) (lf 8781587002582412951560) (lf 96768634470540) (lf 96768634470540)) (node (lf 9076770979996205891734) (lf 8191327260602071187536) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 819740897712504843)) (node (node (lf 18143619768341) (lf 8043618185729653817398) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638307581975) (lf 7453376395475658784780) (lf 34638307581975) (lf 34638307581975)) (lf 1876069) (lf 6641584554839210524696)) (node (node (lf 6375596059) (lf 963886874932985940) (lf 6375596059) (lf 6375596059)) (node (lf 15436792007) (lf 7453250302382673575962) (lf 15436792007) (lf 15436792007)) (lf 129207784521898) (lf 8412697165899917639704)) (node (node (lf 1384489) (lf 7969660047360073564168) (lf 1384489) (lf 1384489)) (node (lf 6375989319) (lf 8560289140584953397286) (lf 6375989319) (lf 6375989319)) (lf 3219847) (lf 819747498674798632)))) (node (node (node (node (lf 1613961) (lf 963862686750916648) (lf 1613961) (lf 1613961)) (node (lf 97318121824421) (lf 7674566185375712411656) (lf 97318121824421) (lf 97318121824421)) (node (lf 101553901350691461298487312) (lf 7969930285327948841008) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3162391)) (node (node (lf 10805715081) (lf 8412535051706494795828) (lf 10805715081) (lf 10805715081)) (node (lf 16040452267) (lf 8559955859918876213260) (lf 16040452267) (lf 16040452267)) (lf 51683154083914) (lf 1035926877187244043)) (node (node (lf 119307817394325) (lf 963870382258569270) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015911276715) (lf 6125039689778361270292) (lf 105015911276715) (lf 105015911276715)) (lf 4353927054535982596134) (lf 774702706307989528)) (node (node (lf 87046200935750735069642768) (lf 8634058128869695373398) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5973352457) (lf 8191210140623480274976) (lf 5973352457) (lf 5973352457)) (lf 62129454063665) (lf 8486276978811053899804))) (node (node (node (lf 92919001391241) (lf 810742497369554988) (lf 92919001391241) (lf 92919001391241)) (node (lf 58826892337187) (lf 8191102041038283653128) (lf 58826892337187) (lf 58826892337187)) (node (lf 1744981) (lf 8191291221909447508030) (lf 1744981) (lf 1744981)) (lf 3326247)) (node (node (lf 10182836931263069331474) (lf 954862083492184116) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 97318457409680) (lf 7231844329804901122060) (lf 97318457409680) (lf 97318457409680)) (lf 53332690034719) (lf 1053954470104891403)) (node (node (lf 120409073885339) (lf 1026920778115612726) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015844126878) (lf 7231844335302459260950) (lf 105015844126878) (lf 105015844126878)) (lf 62129454243941) (lf 819738701508034584)) (node (node (lf 10773132750418941878306) (lf 8634103167064992415834) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 128657491853515) (lf 7969786163542802956324) (lf 128657491853515) (lf 128657491853515)) (lf 1859763) (lf 963856089681149980))) (node (node (node (lf 13758734477) (lf 7896161321232462676012) (lf 13758734477) (lf 13758734477)) (node (lf 24741897609229) (lf 8781532959386884407304) (lf 24741897609229) (lf 24741897609229)) (node (lf 4353854988144777773126) (lf 8560199086184591867974) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3285391)) (node (node (lf 47832447000599) (lf 1026919677798645812) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557072917) (lf 8191120057635816423436) (lf 3557072917) (lf 3557072917)) (lf 53332287299617) (lf 1053968763756265483)) (node (node (lf 88521223348365) (lf 8486484170782192386124) (lf 88521223348365) (lf 88521223348365)) (node (lf 6778691653) (lf 7674737329858134196246) (lf 6778691653) (lf 6778691653)) (lf 61030076604459) (lf 954846690329395224)) (node (node (lf 88859811084653856798556166) (lf 5682227753418909384712) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 936861435992506508) (lf 7305766428382346068006) (lf 936861435992506508) (lf 936861435992506508)) (lf 1908953) (lf 8043591156435308150824))) (node (node (node (lf 1695903) (lf 8634058105779951190060) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 8560289124092278980616) (lf 3288719403) (lf 3288719403)) (node (lf 53332287348821) (lf 8781650092559614853200) (lf 53332287348821) (lf 53332287348821)) (lf 85768349646859)) (node (node (lf 48930482233367) (lf 837769593765707830) (lf 48930482233367) (lf 48930482233367)) (node (lf 1107989974220161190) (lf 8781541968785162420236) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 55531914428452) (lf 7822176175558769311768)) (node (node (lf 10805829787) (lf 963886876006727764) (lf 10805829787) (lf 10805829787)) (node (lf 5973270597) (lf 7969876230037792391194) (lf 5973270597) (lf 5973270597)) (lf 7584211047) (lf 1035911484024815640)) (node (node (lf 57727112241189) (lf 7305586267904576503816) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027448519) (lf 7674701312056231444522) (lf 14027448519) (lf 14027448519)) (lf 3350935) (lf 837761896110571560)))) (node (node (node (node (lf 1351829) (lf 8634058103580927934504) (lf 1351829) (lf 1351829)) (node (lf 128104447402121) (lf 6125057697579801018376) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912791199888) (lf 8781650074967428808752) (lf 114912791199888) (lf 114912791199888)) (lf 3293463)) (node (node (lf 14027071633) (lf 8043618184630142189620) (lf 14027071633) (lf 14027071633)) (node (lf 1450033) (lf 7453160222693544607756) (lf 1450033) (lf 1450033)) (lf 423388398255423514) (lf 981884780365135883)) (node (node (lf 972865490711134356) (lf 963870383332311094) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 104466155454618) (lf 8191093040436098662420) (lf 104466155454618) (lf 104466155454618)) (lf 131407277777063) (lf 7822230218754297856024)) (node (node (lf 88521290514576) (lf 1053959967663194198) (lf 88521290514576) (lf 88521290514576)) (node (lf 468422745127419912) (lf 8560172043696106668064) (lf 468422745127419912) (lf 468422745127419912)) (lf 508967238012370992) (lf 8043591149838238384156))) (node (node (node (lf 352267) (lf 7822239236948668891180) (lf 352267) (lf 352267)) (node (lf 102816082665643) (lf 7969786148149640167432) (lf 102816082665643) (lf 102816082665643)) (node (lf 46734747664404) (lf 8781623061066245931070) (lf 46734747664404) (lf 46734747664404)) (lf 3211577)) (node (node (lf 99516339658901) (lf 954862084565925940) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691421747) (lf 8560027917512914272268) (lf 3691421747) (lf 3691421747)) (lf 6376087639) (lf 117655261069319)) (node (node (lf 119859250970779) (lf 954865383100809274) (lf 119859250970779) (lf 119859250970779)) (node (lf 516129) (lf 7010510428015306260502) (lf 516129) (lf 516129)) (lf 7584161893) (lf 819738702581776408)) (node (node (lf 11611218085) (lf 1053962167089184858) (lf 11611218085) (lf 11611218085)) (node (lf 44535388921869) (lf 7674728330355460833316) (lf 44535388921869) (lf 44535388921869)) (lf 974951) (lf 8486529180390187106332))) (node (node (node (lf 385041) (lf 8486457131592242069548) (lf 385041) (lf 385041)) (node (lf 24741830492172) (lf 8191246156226359771144) (lf 24741830492172) (lf 24741830492172)) (node (lf 122610110881991) (lf 8781587036667273412678) (lf 122610110881991) (lf 122610110881991)) (lf 3187075)) (node (node (lf 84023517546408279781031942) (lf 8486529193584326639668) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148162708) (lf 7453340366678639755276) (lf 12148162708) (lf 12148162708)) (lf 53332220182560) (lf 6641530511643681980440)) (node (node (lf 87971467526284) (lf 1035940071327137868) (lf 87971467526284) (lf 87971467526284)) (node (lf 15369609413) (lf 7674755344256643710998) (lf 15369609413) (lf 15369609413)) (lf 58830449360938) (lf 954846691403137048)) (node (node (lf 100617059377319) (lf 7453115184498247565320) (lf 100617059377319) (lf 100617059377319)) (node (lf 1695823) (lf 8781505954281794551846) (lf 1695823) (lf 1695823)) (lf 7449862207) (lf 8633886966795087544360))) (node (node (node (lf 1140957193) (lf 1053936877919010860) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 5903624713299868942348) (lf 3154468903) (lf 3154468903)) (node (lf 5973401625) (lf 8781695136252470034526) (lf 5973401625) (lf 5973401625)) (lf 774711497837576203)) (node (node (lf 2214797333) (lf 8412634131997808754742) (lf 2214797333) (lf 2214797333)) (node (lf 450613) (lf 8560199054298754662412) (lf 450613) (lf 450613)) (lf 127558718603460) (lf 8412471985918548705304)) (node (node (lf 10671579287) (lf 1026937269984690260) (lf 10671579287) (lf 10671579287)) (node (lf 7047094343) (lf 6493992592248802672672) (lf 7047094343) (lf 7047094343)) (lf 7449960527) (lf 8634103130781108699160)) (node (node (lf 2751782921) (lf 8559964864919107715080) (lf 2751782921) (lf 2751782921)) (node (lf 14966972619) (lf 7969930282029413957674) (lf 14966972619) (lf 14966972619)) (lf 3260681) (lf 8412634124301227360296))))) (node (node (node (node (node (lf 286739) (lf 8412670153098246389800) (lf 286739) (lf 286739)) (node (lf 57727649128485) (lf 8559982879317617229832) (lf 57727649128485) (lf 57727649128485)) (node (lf 8781650092566125297862) (lf 7305793455477668479024) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3162383)) (node (node (lf 5435957257) (lf 1035922479812231212) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 7010429357724455305228) (lf 7449600047) (lf 7449600047)) (lf 14564384981) (lf 819749693805658123)) (node (node (lf 5972893705) (lf 8043735279319965663286) (lf 5972893705) (lf 5972893705)) (node (lf 335897) (lf 8781695091172493295628) (lf 335897) (lf 335897)) (lf 1892455) (lf 6715389545532692463640)) (node (node (lf 14966841503) (lf 1026937270790029396) (lf 14966841503) (lf 14966841503)) (node (lf 5973352517) (lf 7305703374689027883040) (lf 5973352517) (lf 5973352517)) (lf 131407344877742) (lf 6346436651858344083484))) (node (node (node (lf 188423) (lf 92366493712424) (lf 188423) (lf 188423)) (node (lf 792726454291169416) (lf 8191093033839028895752) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6107603027) (lf 7674737351848366751806) (lf 6107603027) (lf 6107603027)) (lf 3178789)) (node (node (lf 1812127763) (lf 918833286473154612) (lf 1812127763) (lf 1812127763)) (node (lf 7583703081) (lf 7010456379322219577356) (lf 7583703081) (lf 7583703081)) (lf 122060489244826) (lf 963872580610506763)) (node (node (lf 50031738724379) (lf 981884781841825846) (lf 50031738724379) (lf 50031738724379)) (node (lf 516151) (lf 8560172037099036901396) (lf 516151) (lf 516151)) (lf 9076870068535266394310) (lf 8486313005409049673752)) (node (node (lf 2886000675) (lf 8634112172065223917654) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385855918090) (lf 8781587015776552484896) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 811091) (lf 8043600157037493141532))) (node (node (node (lf 9887797112474236461066) (lf 8633895976193365557292) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 128654538801323) (lf 8191210127429340741640) (lf 128654538801323) (lf 128654538801323)) (node (lf 117112082825364) (lf 8560181070686570725444) (lf 117112082825364) (lf 117112082825364)) (lf 3293511)) (node (node (lf 12147990677) (lf 8634040095779488186420) (lf 12147990677) (lf 12147990677)) (node (lf 12282405043) (lf 8560036924712169029644) (lf 12282405043) (lf 12282405043)) (lf 1004422578034032798) (lf 125351037239307)) (node (node (lf 18143888187405) (lf 954875278705459276) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033730115) (lf 7305766419586253045782) (lf 5033730115) (lf 5033730115)) (lf 15638257893) (lf 918817893310365720)) (node (node (lf 12148121765) (lf 126451354222688) (lf 12148121765) (lf 12148121765)) (node (lf 42336164282380) (lf 7969930278730879074340) (lf 42336164282380) (lf 42336164282380)) (lf 2023655) (lf 8043555127638289121320))) (node (node (node (lf 647199) (lf 8412679162496524402732) (lf 647199) (lf 647199)) (node (lf 97318390243469) (lf 7969930263337716285448) (lf 97318390243469) (lf 97318390243469)) (node (lf 9076798002144061571270) (lf 8781650087062056714310) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1035911484024225803)) (node (node (lf 117659959230615) (lf 1053941276368257076) (lf 117659959230615) (lf 117659959230615)) (node (lf 4228309015) (lf 7674728317161321299980) (lf 4228309015) (lf 4228309015)) (lf 15504023779) (lf 8633778871607937433624)) (node (node (lf 6375612447) (lf 1026932872743518284) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768159698950) (lf 6125039693076896153626) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 130857656139978) (lf 8634040080386325397528)) (node (node (lf 126456052383911) (lf 5682263782215928414216) (lf 126456052383911) (lf 126456052383911)) (node (lf 5302214727) (lf 8191246172719034187814) (lf 5302214727) (lf 5302214727)) (lf 3162371) (lf 8043600163634562908200)))) (node (node (node (node (lf 1155209) (lf 963862685677174824) (lf 1155209) (lf 1155209)) (node (lf 3288670217) (lf 7010483398720960593928) (lf 3288670217) (lf 3288670217)) (node (lf 62128917192781) (lf 7674737344151785357360) (lf 62128917192781) (lf 62128917192781)) (lf 3293455)) (node (node (lf 10805715085) (lf 7896026217641687826484) (lf 10805715085) (lf 10805715085)) (node (lf 16040468655) (lf 7674512144379207122956) (lf 16040468655) (lf 16040468655)) (lf 119311374647448) (lf 94565516541963)) (node (node (lf 119307817394327) (lf 8634031089679745056822) (lf 119307817394327) (lf 119307817394327)) (node (lf 34088820293658) (lf 6125012668180596998164) (lf 34088820293658) (lf 34088820293658)) (lf 61029808365607) (lf 774702705234247704)) (node (node (lf 6509830173) (lf 981902372954128470) (lf 6509830173) (lf 6509830173)) (node (lf 5973254153) (lf 7305766425083811184672) (lf 5973254153) (lf 5973254153)) (lf 62129856913489) (lf 756690505747988508))) (node (node (node (lf 2751602697) (lf 7822230229749414133804) (lf 2751602697) (lf 2751602697)) (node (lf 1044931881915941000) (lf 7305658325498614562824) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14430150867) (lf 8781541996272953114686) (lf 14430150867) (lf 14430150867)) (lf 3227943)) (node (node (lf 46731190542357) (lf 918833287546896436) (lf 46731190542357) (lf 46731190542357)) (node (lf 797232803100295312) (lf 8781343810401557757964) (lf 797232803100295312) (lf 797232803100295312)) (lf 1826911) (lf 981896874993221643)) (node (node (lf 85232590957989897410068490) (lf 100063075106870) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 860289795624386718) (lf 8191327227616722354196) (lf 860289795624386718) (lf 860289795624386718)) (lf 9076870068535266164902) (lf 7822239225953552613400)) (node (node (lf 55528357437477) (lf 1035947767908532314) (lf 55528357437477) (lf 55528357437477)) (node (lf 129207314800843) (lf 8191102056431446442020) (lf 129207314800843) (lf 129207314800843)) (lf 2023635) (lf 954848890426392604))) (node (node (node (lf 112711552868493) (lf 918828888426643500) (lf 112711552868493) (lf 112711552868493)) (node (lf 1417261) (lf 7674728314962298044424) (lf 1417261) (lf 1417261)) (node (lf 52232775720983) (lf 8191327254005001420868) (lf 52232775720983) (lf 52232775720983)) (lf 3318163)) (node (node (lf 954862087519273109) (lf 8486484157588052852788) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1482805) (lf 7305676342096147333132) (lf 1482805) (lf 1482805)) (lf 53332690018385) (lf 7516979211)) (node (node (lf 88521223397525) (lf 963882477960216652) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042021443) (lf 7453367393773962166294) (lf 55531042021443) (lf 55531042021443)) (lf 128108541542568) (lf 918817894384107544)) (node (node (lf 1026919682631073957) (lf 1053967664647323748) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 114912724033677) (lf 8781695104366632828964) (lf 114912724033677) (lf 114912724033677)) (lf 16577781943) (lf 6715425583125804515368))) (node (node (node (lf 1433745) (lf 981879283209945132) (lf 1433745) (lf 1433745)) (node (lf 95119165653132) (lf 8191327221019652587528) (lf 95119165653132) (lf 95119165653132)) (node (lf 9076798002144061472918) (lf 8560262142076933308496) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 837755296490422283)) (node (node (lf 1677910037) (lf 837769592691966006) (lf 1677910037) (lf 1677910037)) (node (lf 105015642841255) (lf 7969885229540465754124) (lf 105015642841255) (lf 105015642841255)) (lf 57731139018789) (lf 6715371531134182948888)) (node (node (lf 4228112407) (lf 8412679184486756958292) (lf 4228112407) (lf 4228112407)) (node (lf 126458200178887) (lf 7969786158045244817434) (lf 126458200178887) (lf 126458200178887)) (lf 1957999) (lf 8634058094784834912280)) (node (node (lf 26940786663461) (lf 5903633718300100444168) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731143) (lf 8781650069469870669862) (lf 7449731143) (lf 7449731143)) (lf 3227907) (lf 7822257249148155150376)))) (node (node (node (node (lf 1220749) (lf 981877084186689576) (lf 1220749) (lf 1220749)) (node (lf 128104447402149) (lf 7969714090555602108424) (lf 128104447402149) (lf 128104447402149)) (node (lf 14027440332) (lf 8191327243009885143088) (lf 14027440332) (lf 14027440332)) (lf 3211543)) (node (node (lf 11879456905) (lf 8486322028001467220020) (lf 11879456905) (lf 11879456905)) (node (lf 12819226791) (lf 8781316788803793485836) (lf 12819226791) (lf 12819226791)) (lf 51683154083866) (lf 98963563118599)) (node (node (lf 119307280490633) (lf 8412679167994082541622) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015911276699) (lf 7010483405318030360596) (lf 105015911276699) (lf 105015911276699)) (lf 128108608643271) (lf 6715425574329711493144)) (node (node (lf 88521357631641) (lf 981902374027870294) (lf 88521357631641) (lf 88521357631641)) (node (lf 7047094281) (lf 8781505950983259668512) (lf 7047094281) (lf 7047094281)) (lf 62129789796432) (lf 774704905331245084))) (node (node (node (lf 92369178460297) (lf 8412526040109193527340) (lf 92369178460297) (lf 92369178460297)) (node (lf 58827831877675) (lf 7231916385199915925512) (lf 58827831877675) (lf 58827831877675)) (node (lf 46734814781461) (lf 8560226103384309628990) (lf 46734814781461) (lf 46734814781461)) (lf 3195179)) (node (node (lf 10182981059645284720658) (lf 8412670159695316156468) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 97318457376912) (lf 7453205258689818394636) (lf 97318457376912) (lf 97318457376912)) (lf 6510338135) (lf 112157702848523)) (node (node (lf 120409073901723) (lf 8634112154473037873206) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015575691422) (lf 7969714098252183502870) (lf 105015575691422) (lf 105015575691422)) (lf 7047274597) (lf 8412535036313332006936)) (node (node (lf 10773348923201055662114) (lf 1026940569324912730) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 128657491869899) (lf 8191147092427720228900) (lf 128657491869899) (lf 128657491869899)) (lf 1728691) (lf 1026906483659112476))) (node (node (node (lf 112711552966797) (lf 8043735273822407524396) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055082509) (lf 7453376393276635529224) (lf 26941055082509) (lf 26941055082509)) (node (lf 4353854988144777773078) (lf 7969930297422576746566) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3309935)) (node (node (lf 84022336846697872777953286) (lf 1035926877187604532) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 29140413874196) (lf 8560054939110678544396) (lf 29140413874196) (lf 29140413874196)) (lf 53332622901328) (lf 126451354222603)) (node (node (lf 87971467575444) (lf 8634058123372137234508) (lf 87971467575444) (lf 87971467575444)) (node (lf 55531042086981) (lf 7969885235038023893014) (lf 55531042086981) (lf 55531042086981)) (lf 60480320979018) (lf 8412670144302153367576)) (node (node (lf 88859811120682653817520134) (lf 5903588682303826657288) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114362968260748) (lf 7969849215037097885734) (lf 114362968260748) (lf 114362968260748)) (lf 16510681304) (lf 810740298346299432))) (node (node (node (lf 1695919) (lf 981879284283686956) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 8781695088973470040072) (lf 3288719399) (lf 3288719399)) (node (lf 5973401685) (lf 8781695128555888640080) (lf 5973401685) (lf 5973401685)) (lf 1035913683047514123)) (node (node (lf 1677910025) (lf 7822338321638029361206) (lf 1677910025) (lf 1677910025)) (node (lf 1107989974220161174) (lf 7674755338759085572108) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 57181383196708) (lf 7895963151853741735960)) (node (node (lf 10805829783) (lf 981901273442500692) (lf 10805829783) (lf 10805829783)) (node (lf 7047012421) (lf 8560181047596826542106) (lf 7047012421) (lf 7047012421)) (lf 7584211023) (lf 1053925882802733080)) (node (node (lf 3288670247) (lf 7674521149379438624776) (lf 3288670247) (lf 3288670247)) (node (lf 14966989007) (lf 7969849217236121141290) (lf 14966989007) (lf 14966989007)) (lf 3178761) (lf 7822338313941447966760)))) (node (node (node (node (lf 1613973) (lf 981877085260431400) (lf 1613973) (lf 1613973)) (node (lf 97318121808009) (lf 6493992579054663139336) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027440272) (lf 7305793463174249873470) (lf 14027440272) (lf 14027440272)) (lf 3326231)) (node (node (lf 14027202705) (lf 837768493180338228) (lf 14027202705) (lf 14027202705)) (node (lf 3288703017) (lf 7674521151578461880332) (lf 3288703017) (lf 3288703017)) (lf 122610245066907) (lf 100062001020939)) (node (node (lf 972861642219094152) (lf 981884780768084022) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 104466155389082) (lf 7010510426915794632724) (lf 104466155389082) (lf 104466155389082)) (lf 135805324288199) (lf 7896017195049270280216)) (node (node (lf 88521290481808) (lf 117655261151318) (lf 88521290481808) (lf 88521290481808)) (node (lf 1663051) (lf 7674737335355692335136) (lf 1663051) (lf 1663051)) (lf 62129386946608) (lf 810733701276532764))) (node (node (node (lf 614411) (lf 7896026213243641315372) (lf 614411) (lf 614411)) (node (lf 129204361732267) (lf 7231979435594699227144) (lf 129204361732267) (lf 129204361732267)) (node (lf 48384216432660) (lf 8560289153779092930622) (lf 48384216432660) (lf 48384216432660)) (lf 3277113)) (node (node (lf 117108525703317) (lf 8043744285419708792884) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959857203) (lf 6272640659568023879692) (lf 3959857203) (lf 3959857203)) (lf 105784551419033653416149022) (lf 117655261069323)) (node (node (lf 1286173) (lf 7896161338824648720460) (lf 1286173) (lf 1286173)) (node (lf 4228259873) (lf 7305658333195195957270) (lf 4228259873) (lf 4228259873)) (lf 62129454227497) (lf 8412553050711841521688)) (node (node (lf 125905692598437) (lf 1035953265466703968) (lf 125905692598437) (lf 125905692598437)) (node (lf 42336231399437) (lf 7969876235535350530084) (lf 42336231399437) (lf 42336231399437)) (lf 974935) (lf 6641602578033813061672))) (node (node (node (lf 647185) (lf 8634031084182186917932) (lf 647185) (lf 647185)) (node (lf 26391299260428) (lf 8560181037701221892104) (lf 26391299260428) (lf 26391299260428)) (node (lf 122610110881943) (lf 8191327255104513048646) (lf 122610110881943) (lf 122610110881943)) (lf 3219847)) (node (node (lf 100615985504407) (lf 8634103146174271488052) (lf 100615985504407) (lf 100615985504407)) (node (lf 99517749035156) (lf 7674701295563557027852) (lf 99517749035156) (lf 99517749035156)) (lf 1859683) (lf 6715317487938654404632)) (node (node (lf 1302559) (lf 1053954470105055308) (lf 1302559) (lf 1302559)) (node (lf 15369674949) (lf 8191327228716233981974) (lf 15369674949) (lf 15369674949)) (lf 131407411962059) (lf 8043744270026546003992)) (node (node (lf 127005338443943) (lf 7674476113383164837896) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436465227) (lf 7305793449980110340134) (lf 5436465227) (lf 5436465227)) (lf 7919747166) (lf 810740299420041256))) (node (node (node (lf 2214731789) (lf 94565516967980) (lf 2214731789) (lf 2214731789)) (node (lf 4228243499) (lf 6051198665889813790732) (lf 4228243499) (lf 4228243499)) (lf 6510288981) (lf 819747494782369803)) (node (node (lf 1677893641) (lf 8486421108292781178934) (lf 1677893641) (lf 1677893641)) (node (lf 450601) (lf 8781559983183671934988) (lf 450601) (lf 450601)) (lf 127558718603428) (lf 8486258962213521129496)) (node (node (lf 12819095707) (lf 1035944469373648980) (lf 12819095707) (lf 12819095707)) (node (lf 5436399625) (lf 7010510433512864399392) (lf 5436399625) (lf 5436399625)) (lf 110620845065368920025317422) (lf 1026904285441196056)) (node (node (lf 7046766631) (lf 5903651732698609958920) (lf 7046766631) (lf 7046766631)) (node (lf 16040714443) (lf 7231979457584931782704) (lf 16040714443) (lf 16040714443)) (lf 3293449) (lf 8486421100596199784488))))))
set_option maxRecDepth 524288 in
private def p25439 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x108c218849b0d85365601d803f1afd364e14983349b2303242234d8f886212926c6c2a504b5362e12085689b1313a427f431385920c6a15fc2bf0625361e01f80390789361606582e0878b103c1e24d83807600e40c781489b03138c2ae4d7f884e126a19cc29306320ce26bec0290c8e190c2f98d01000607526bdc03f07d6194a6bcc08f00f135de0bd809d0c0903b6013807f1aee03b430a86009aef051c0224d7589d6159a6b9caff0a222bb26b8c4c11adf10cc2524d6d82fa04e26b5c4eb0b110ace11082b29ad30b9c06b4d67859204e26b2c0e301d2117c0914d6382ea053c09c4d6182ee067a6afc179033d357614682b49ab705e419a4d59834633a431281d29aaf0b1c16d4d55813e0ada6a9c18501c5354617480d69a9f13a427e4d1d84fa069c01e80291a02183c31786391a3932a60c38ca89a9b101469e4ca9853632a21a7c34f0371352e30d81d89a930fdc2664d4788020da26a2c2e90c41350e15f830c9a830f040234afd95da143457e4d3f88ba0da265bc2770a16164465b81d49a7b0a6c2c5432f85c60cba68ec1d31a3a08ea69dc40306d534e620180789a3f0a6c19a4d1d85c60c2c1974cfb81fe00c2670c03119ce188266ec29b066d0bee20683c285e703c4310416d85e616c417d412d82da04b265cc02919c11e8e01487a29967058c66e4c9f87d233ea32fc5331971197604d8c9e81db058c076465982c6347a319c1630c65195e1ca8cb280630094018412b807604aa0e9c02903a508e601e8238825f00ec0974045807201121b3c02b06cd075e01481d683b700a40ed41d5805207520ecc02903b1037601380dc81b3009c06c40db804e036a06bc02701ad0e9601f83a4874f00fc1d340478072011a32ac40f078508ee01e823a8ca7197468e45e78cba179a320c6410cb1194632086528c9f1904328464d8c82193231fc64f0cad18a632a863e801b197c00645eb8cbe18a2006c5eb0019179e2f3800c99bf00a466f4621814e009c3104d378132325a69ac09d194104260bb810901c5340e0428d029a6705dc08680e29a2705ac01482ed1a25346e0fc8d1a9a63132c26684330955346e0428d1a9a5f05a4675c2e90bfd181e25b8862832b022401f8ceb09aa065430340ed814603b406b4d2d83021862306c17700f101ae306806a99d70f7c6754d2b813e196e1fa80788c33027c302c3f700f117be00685ef0c09182e012806b004a181c305865d0cb617dc30c803101ae07b417181e28f471e8c0354cdf84fa337a694c09f1a4d192e32f864a9a4f0a2403c4ced80d633b406c4d25851601e2691c2ed0bfd143e28785aa9a4301c415b45ef8cb617ba68fc02501e2036268ec60700d5338667081d49a3703dc2ff47e1864a1f82674c02503e600c2319c0f1010607e413b85ff804a17fc327863303a6001c67445ff804a17fc01847a38f4607622f4c00d00d617a42f546398c9e18e268cc077083d345e22f80e48c93190432446098c1201aa309c613016934562fd86049a27029c06b4d11885a12c424b4d0f82fe343614683348beb17d43264d0b8516078a307c60f00d534262df84b70bc50ce60bf83389a0f0b14194830e8c27184c32f85f89a0b0fe403c462f8cb618ba2fdc65b0bf5340e01481f9006133f6013806b19da0372675c08d00d51ef604e819e8c7701d419c46038cbe180a154c63b055118de32f86368f4733ac3174795805233f2308c7950f4606cc3de45f580d617d43084d018c1601aa321c65b0c8533fe319864f0c8d33f60d381d499f70d24229836699f3009c042820f19ef03dc3154cf587e601e2679cced00d53396672806a99e3196c30c4cef8ae61c0a676c61919d7196c3054ce58c1a147c06b46158cba1852096c02702593376013808301e218ae018806b19ba17da311c6550c451896672862a8c4305a406b45f18cba18aa2f6c65f0c4117a632f8608832b17a43128194825b029c03586070c12182c2f485ed0be218943108619032a04b425880d88c37186c32a863099d3035c0188ce78c2a339632e85f699c7197c30945f38be618ca670c63300d617cc3074cdf834e074a31dc06b0c76337632e860699b70a5c0f14333852e0792198c33300e60cc266cc0e105f1013602683da8b87170c1b2845499af0b1c16e4cd580ee1332441c2a71105333e2178487199d334e2e085e299a302f46664ccf8196110a666c2c905b9332e2178489017e110a157c09b055d091e123831e99930a4c1224cc78522091a210c3ad07a1105e20b80710841331623b8cc3884a10e2660cae904ae302a65fc31d064232f6149824699770fec1db4cb99972299c1be8a5a997332cc535838114b132de154862b0cba18ea65ac06d00e2132a659c39306f6297a658c6450a3f195430d451787f60dac28b851f0b7132be16482da995b0fec1b54cab87f60da2654c40500f1329e2d685b308d5131e0bd84c6994b171c2eb4ca387be10520d0c4b309b5066e0d0806d033532861fb841e993f0adc64ec0730339326e04d82b499330a3c2c5446f87f60ec2234c46f0b5e11a2264c3f7083e01b426544c5899201d42624c9787ea107a64ac3f506d5324e1fa836899230e8424a4c8f8742156a646c5b70b5e078417c4c8b8742126a644c0c705b9321e2928c82990b0a942cf4c83852207aa640c4b1085a125263fc2a504b1) (q (ReplayFast.packedGroup 6 0xc2740c4a3027939fe04a80369cfb040404180309cf70ff425084ca8b0f060c19b45858b0a01dc2c34e7984360a2c0f241b98346074c0dc85eb0c59394e04b8e529cef0af42d54e4b8a22392a73ac427087139760d18e5c9ce70b8c19c4cb199620d9a738c17101b3114c06c4e6f9cde0e2c1c88c5a9cdf310c1cb8c469cdb051c03f80469cd716cc2234e69942228541b98a1293ef0dcc4fb4e5786fa395a2fac4e709f910562fa84149ccf15d42894e658aea0c9c6f04e63810a07e413b862a9cc30e0c1bf838518dd397e0d38cb88f2b09f43ca4d5983e635626fbc5d11bed39760f78e4e93bf298c1df89de9cb72e641bf8b9a9cb339641ca839718c1396662b839918b5191632286430a3e340400080d89caf0ddc5274e5589ce13fa635c5b30b5a11b2297c2831a4514ae29785ad0a5527fe30a80d693d30eb42b349e780ae0f6a4ebc16918d527564ea89e913a6050c4f349d593aa275c0a289fe93ab051c0a089d49ad706cc27b4c7d86fe317a633c52d1ad614ba5f7c0fb13dd279607989e497db27bc07789e89613040407f80f7161103760ed861b01b92f9e6338bed17ce14245f74c6798fa31942858c6698fb14342888c7c9c370c9c70d4dcd8392373416d4e53844a00da728c5630aca149a727c277197133ae07b8cea9c9b068c725c28503a939262908dec9c8f16042758526893f127c09e4e4582d2029c06e4e4384fa076a720c3a91ae13836706857e8abf0ffc2af83b29c7f10bc2e885b89c7b0d5471dc4e309e138e607085d11c6f10cc2528cad08e138d60bc8d969c6712542d38556886f169c21b84f49c63056400b81569c5f0eb41ec4e2d8a6e38ae27084f09c53010c1e44e278ba2119a712c5731c47138c2ab449589661252710c05704d9387e14e85989c3b10342cb4a9f89c216aa54dce1d153e0eec54d4e1d877a0efc5a84e1b96960ba45ec4e198822165a70bc54b03d5385620784d69be3169c17080a908790b1616283291be1384e2b785e09c2316d416d4e0f8152056a706c63f0c1d382e589814314fd382627184f29c0f1204702c4270875380e591814515c1184e03e86130061380625984969bff2dc45c9814315c137f614881e49bf7339c06b4df9851608540f247f7900e0d4c3fb4df781c210bc235846d1beb10041b54df38af637826f8c237061937be01e82750c1d37b610b81e49bd700a40d185e69bd30fac1a4851106cd31ae0538c6a9bcf0a0c0b98d009bcb030417040f981f2036a6f1c17f063204e26f0c5bd0bc1377e04d817900f1377604d817b00f1376e201836e9baf0a2413082449bab10cc6cd4dd389c613d26e5c3bd07762a226dbca9101f229e25adc09d011e2a3a5accb5916b6142c59f4da38a4a07aa6cec06f033d04ae0b480a70255345668a80449b2f0a4c03c4cf38ad232ea676c0a3014e29ea635c02719d9304e2e785b8847309d40d2825104712ff603b81e497f705f40744b6d88ba2cb6200836e95d3058c67980da8daf0c6466446d58ab20c8c118831a857316842ef42b1857201bc15846cb80ae0572361c2e716811aee27084f28d73109423a843a8cef0c9c6694667817a0b722adc433094d09962b985e084c7098c01c82650cee00ec0a484730d960634333848d09161ae435d84b7084a33142ad84d68d5316cc27e426584ca1aa4361455b88e6156a354c6cb0d1b00ec01f8d988ab716fc1b9845484cb1b5c01c803d04ca363434642659b461aa409a86cb0dae099401d803f007200f42ad8aa5048236a436a4ab985260cda368c43108811ace2438dc684cb1b5c01d803d04ca056c09a8da10d51099636586b30d1a015c13246b3807200f46c6455b807e00f40a9855b007600fc01e86b3075a12ac2548b6d0b66159c14a84050b151ace36b8265807e00e41e286b284c71b2c13286b904c602a423f8d950d861b5c2088d9d0072137426b818f095e12dc33b84a7094a1aec0a985c91602119c1f9836a84cb09946cb84408d2b015c138468383560b6a132c01f04c7098c6e586b90d9611fc01c826500361b5c2088b01079b0f2c20b426584c6372c35c86cb08fe00fc6eb86b30816105c63542639b961ae43658db708fe00fc01e8ae906aa0d4436886b3079a2fec1ec826504c6141460986d70a9a0a9c34143cd9b961ae4365847f1b6e2ba46ea83510d6600e41e683db07e6107c04e815d1572063c33b43cd80ae0f3433b803d17fa2cb413280b30d292ba66e586b90d9611fc01f803918922ba436b841118960f3420b4db78d961a346db86d10dae374615284111b9f14f42cf4db79b961ae4365868d08fe373c6e88ddb1b6e374a6edc5330a9a1b5c3418dd988220a842cf4dd1807e00f46e84dd7807e00e457c83cf18d6375620886d69ba700e455d801b0a09373e01f803d0356373c27f8dd189d2156e36a855b0ae61b5a6e7c1ab0a9a1a0c0d686949b9b16d42814dcb9b2e110a6e4c4b309b1371e21884428d2b0b8434a449d897a12726e2c431088d370e16482de9b83015c6dfc13502b536f62e882f6888b10bc2224dbb8b6636e627f8db7804213f26dac42f088536ce00e85029b6304d46d7c3ad095536b61ac85029b5709041904da98ae6156a6d3c04f07ad369627485669b4700ec01e8da1864a0c426cfc3ad09493676211843a9b3704d42534d99896612626cbc03b007e) (ReplayFast.packedGroup 6 0x14c1ae8f48a04f15cc7994fc19f822632812c37f1821408e1fe84cca0430da4295501f81ca05b2354c35f0d51324621684bd1921407627285710ab1406e296852703be162280cc0cb05b9405e24284790e3d31d6208857318ea405625b84b3117d404e45788d311ce40461d08494a01f3424464500d811e0c740bc815689ab403461a84d51729403626884cf1721402e5c98c3309a630e2804c4111909126e688849b0ece0e843a2408f82ae056c047819e9e933d241ec500787b2024c20f5005923e322c47d500386be3faa800c4b708f213627bec4851ef93ffe25b847909ad3ff619e85e28dab13942bd86d51bc13fee25b8e9a8d5303243544ff9881e3f227fbc5a30646156424b8f8b84623e2a7fac5470bad3da61d08f689fab0bf448f459b881a166a647c5730742323c7ea855704620c8c2d3831f024a322a7f9cf3111f53fc62e5848d0bad3fbe7bc84fc8d53112422385d50d513fb62f1855d12593fae217848708813fa629685291f4f100c1b44d9980e6061c123455d86463f1a24ac4b31b32125409285a70b4615742f182311f4d3f9e497891f0ae636a47ea855704620c8c2d3831f024a126a24ecda91faa08c41918f8b09393f9617e892e9edf0b2c7b74fe38ae616fc2f04fe185fa0c1439a449d864e247c24e89149f7712347dd4fdf860a1dd27eac5730aae16842f04e0f8a663f5216bc2d704ba01047074fdd89163f6e2a58ca49fb314cc2eb4fd788e6135a7eac47319493f4e2d98eec9fa308c463f4fcf8a9a175a7e6c3050f093f2e2ba8fc9854a166a7e3c2cb0b963dba7e2c575054a3f0e208859a9f8325ec7de898896fb0a940c58b7c9f7f0d947334f878b7a15d47c34fbd89663c727ddc0bf08913ee62058eb69e8b12cc7a24fb7864e34227dac1b303621f227d9c5a905ad3dbe7b7831a9f6312cc33b4faf866e091a7d6c05307b53eae20584d69c7f0b2c71f4fa9824a3e9e191831e9f4b0e4c1c6838118853e8e25e89989f4316d418d4f9d88623e727cfc1b306a6374a7cec441003e371a7cdc2cb0b9616e27ccc2fd12113e5e17e89249f2b137c27e4f9388fe0d5421c4f9181520b5a7c7c57b0b7a177a7b3c1e11ecd3e3616985aa9f17049418f4f89836638227c3c4b70bbd3e162e582f49f070d742824f81860a1d6a7bfc3050ead3df60c984dc8cbf16fc21284b70cbd3dee2db8cbe9ef316d465f4f7785963dd62e782f8997b04d475284a70b6e32f418e4f738ba203842354ec783663b1a7b8c3030f953dbe6638e9c9edb063c0c587229ed73da442e4e8b86ae36041e382551d153da6272857b0aad3d9e2e78e9c9ecb06cc7454f63881613727b0c40b07853d7e0c78f5d896e13627adc3fb07653d666198c2906e6308a7abc5b51dc53d5625985e29ea72a9c55785dd15593d461f9841e9e9f063c0c587729e9b16fc25e85e29e97152c2eb4f49876e0fcc1ed4f4780ea0cda373c18f0dcd3d1625b89909e8714f427b4f4186b6364279fc17f06693cf6181881c9e7701d409e4f3388223cca79cc3230bc53cde23f83551e6b10fc21c82d5086d3cce153859a9e63170419385e09e5f065c03c4f2d852a093278cc8b31e3222ea795c32711313ca604e841e9e4f0ffc2c44f258a8e139c789414d831e0532791c4e10a6a13c2790c54d037e14122fac5470be93c7e20884dc9e3b16f478dc5750bbd3c6645e8e3311693c3e787898c9e2f0cb417b4f15845a09841154f138b8e149a788c35509ed3c3e2ba89889e1b0c0c17e87ec9e1715cc2bd89c69e1315cc2bd898a9e0f109c24a465f887211541b984d68caf197c32b4f05897a266a781c2fd12513c0618188289dff09c477ec28904993bee07481209df3129c2db831d1bbe00741384ef78606202a77ac073033d3bce192830c9de30c946844eef86aa3312776c3690a613bae05986b89dd30bf44964ee780420f6a772c5bf0bc53b8e1ae8ee18396140a76fcd09118d3b7617e89349db715d46f04ed982ea01e276bc35d07b53b561ed8ed3804209c2574c02715d13b4623985d69d9f072c1384ecd8a7a3b2e153859e9d9313943934ec786aa374a762c303100d3b0e2d384389d8314f471e4ebf8822167a75ec47912dd3aee23c89729d73064c36e4eb7831e137275ac29104993ace17e89109d630a542c44d65830a3592697c1fd1a5d399e2de8e6699d707f46754eaf86a638b26f3c0291bcd37de2448df6996f07ec65b4d1b84ee346a72cc4091cb1395e1c28e569c6715cc7194d41810235026efc28d1bbd3ab60bd84cc8567027c1594d6982de35a224ec42d0939327e0158c9e868f0f7c1a34e7f823239fa73dc1811cf53aae29a86ba9b470a646d1449f8302127a28cc5191cf13aa614882449d4f04d42544ea5826a129c2db83209d470a5403c4ea1880234fa74fc13507493a7616582f49d3716fc2ef4e9985d23a3274bc5b50a593a56078852e8c4b076431280309d2716dc17c4e9185920c72747c2151a153a360d181f103a5390e0d38e429d170d5c6e94e039c062dc2744ce890ba2173c5964e89880216e41b4836b0a463a22133c09104ce0ad272cc37f1cdd197e72c865e9cc3087c538c097056d195e72c8a6b0cae29c272cce611cb13a262e8846505f13a1e30d80da9d0b068c14181d2874b10c42534347868e0eec1d24e838a3634ea68ac07d1a2a))) (q (q (ReplayFast.packedGroup 6 0x4ac09289910aa63d1468889a30ae640f45bc49918aa63d144da8c1d1321265618288cc90c704ac0928d991f62218c79589731a22380424b897508461c1a4b9cf2b19a2234c4cb85bf05fa3ce4493486392e6181c802860710c6307443a4973932a12cc6888e01092e108c2d187070bbe15cc4b9499599a2388c33b900f132a244c2b9903d9f8e0c8c2f2500f8b7e34242ef83230ae63f1c4924e23854a12dc80a8995036615cc12f8dd31c463f24020834b073e0f4a7d8c12b024a36647d8900f10da344443b500f8c0e1c34802cd1110d615cc33b85e50aba20fa7f9cfc7108d1c36303870d1f5e218a7d8c12b024a366476f8f2b0cee3ec46888497123a168c79ccf391f8d3ec63b889971f5f064c23d84d89e5712cc25b89969dbf367433b8e9b1a22125c2d185e30bbe0c8c2b98fc712353a6e74d819309b231d423d8ff29d371d7c60e876e9b3b188c0c98c75060a405263dc5730bbd31d615283431f62401463f4c1d8ae63a6a5bccf4516f2178c19385df0ae624d25bcc5bf0b82245a16bc1b305ad04ae828812a8c0f12cc3034707817e091e24684428257154c0958d99197e0b2c16490491b3a0c8c18f8247198e0a240378073033e056400c903c825704ac65f85b10596403c18282fd0bae1cec38385331f112d7e1138e17045d188e25984b70ebd04ae65f82c905963664262901502560c8c18f824705120a547958327105a307444d412b9b3232fc16490150596039c262813f06163b7c807901718ea2d7c61c8b791f5e009c0958169053600ec037807704e6188c63d819f083e15f45d48c6d011601aa807ccbf0b6e3d042474c759dbe1314039806d00ea0ad420f8589201e31d441c500fa02a403c60ec573054a307281ec00f044e3dea81bc157011e01cc0bc82469b3b3d146ce4f7b860a0bf418186ee9b3b3b9481e4d99826a40dc09a8d991baa130c65f82cb00a63ebc8288d9d02b1366609a8f7b1b31414605d805302b5366609a84ab1b360ea46cc84cca09f06bc376504d860a1dfa825c4111ef9412644a83010e49411e20884d687a710241e95045882214f42cb504389c61562820c2fd0e6540f63b18301122d40e617e88fca04f2344182876ea00b06ac6574ff98ebe3fce18288be9fdf0bf44824fc58b8a16aa7e0c0a908e610ea65ec0710999154e2a98135197a40e42a946a9826a1aa27dec09d033e107603a841c9f630c8c11883129f2f207c18387709ef312047854f6b824a3802748c12506463a4278cc34b07a126ee7fe84d892bb103464246a9859232fa2a9cf4912ba154c35489bb114d1aa6354895d0aa63c644dd88a09e3325742a98f191376229278cc95d0aa626ec2598677205a0b2c4454f0b8326136276bc47709061d82768c479090a1d424aec6a90aa625744ddc2c9018e073416f495f81520b724aec95d11b2232c64788da92bb0ee44ae88d11066102c7b4901292bb40ac45d83a11e3123fe15387c690af006c0ad45d988163df22a9c8570aa604d4785455390ae154c354895d0bb2171c76b8f4911fe25542b98f3110823fe447c495585fa249a47fc95f092a12cc09283a11da2251c81d88f68bb325742a98f490bb223fc4aa89bb12463cce2b98f3092ab15ec79888411f8a249a47fc49509660e847c7867711fd176635482cb0bb20494799895508161b544dd88731ed315cc7e44f33892a12cc70083a11f1e250a4afc4951c0212cc1d0867711ed257642b85530d52257c2e38ed7121e25740928f971da33b447f74ed789ce36ec7cd495f9dae0bf44af4ed7859632fc09286a91f8238044de89b91f8a21d24aec90f1c023e5a487c97b1f62243a42bced7207225742a685330aa6215c78685731c31215e3548ed712ba151c2a685330aa60b2c42b81250bb1215e42b8f691ef1215e7998f6b10960e8442b4ed79e9204d465eccbd00a63b5c69a815895730c8455c831c9ef3380443b90270f8d3da636a8e011376206c2b98ee89e671b54784898b12c30a942cc495d8a8e257465e84af1e6604d42ec495d8a8e153429985530d523f044ae81250bb22584193895e9e6719dc49bc93b1e3a24da4b0c96110ea3ec4423496192be334c25990091379257e492893b1f7a24da4aece01137a26e440e85751e65154e4af855312ba2584785cf791b712586299854d0a8e3c2c4b08cbd095e3e3c4e3882310f63ba614f859892c33c2c4b08599054a213c647886e92c326cc4b08f69138d304e206859e92bf154c7748f49197a12bc2ec8f8f1826257c2a385df0b8224aa774c87d13920a9460985330a8e2714645c5750b31304e1ae8fee92bf3c2c1ae85f492bb154c77485d9859632fa2cdc4771339154e09a81250d5240f44af89770aa6176443789b312a20a942b9859a8bb30b2c2138c8b0daa257460985471b75154e7ea84271afe322c24b90051fe617642a9503f85120c6a4bbc9771282323c4c1495f930226c421384971dd221f44af89c9054a0b2c2cd89c9136212f44ce856f0aea27142a38c131e4a116c652503d826a3d22768c34b1da239d22a9c5531ced40ee2b985c10bbd40e609a9037997a32fc2db84ab206b0ff41d9503386a23312818c321198e33624aac6d512a914062738500a05f0d4421c502b88fe40aa816d0291c0140ae1a88e74a053049465f4c1389ce304a700c4271c013b5e0298ed69e93) (ReplayFast.packedGroup 6 0xb747e085d6893b0b2416d81ab07a70f4c71243a3859226cc16d81ab0746070440b43a38a7e382215ecd9902561c2415e83a31f8e0c8c24e8f4d10ca23047cf8948893b232c43781b30d06374a1d1c12b1b321c2415e83a30efa0bf447d8c9112290e8e465889311820c9c7a642bd82561c246cc82bd07463f1c191849c8b470c143bc449d8e9a12747a688650366374c1a58fbb0edd12764608fe311b50e8e271849d106a21bc43283a3108512762ec871309390e8e2df842d1ced0af63848d9909c604ac15e85a305760b2c2ec83a303660f4c17e8fe6857b04ac437885910ca12f415e85bf1e71168e0958d990e12168c7e38cbf064604943a687eb084e35fc24b84bd1182267c0d983d28fd725b47f189828e9b263c7f189b28b47168c2ec877d197e04943a6477d9faa232a3b7c3050ec11d366bf871387a606cc386cf3311251c2616486a185820b6a341c35312a1176649782fd11b50af641a886f1086219421382bc8b473e6445a449580a605721d1c8cb1126230445a84271f890af615e8fc4858712bc2f142b988fe411a12ec4871b6904ae2a98d990256097416184b30572404444089cf081e3c7426b8c851c1e272a15cc4b312ca19dc47e82cb0b4608c415c857312cd0ae615c8558858721c44da8953136e103c7b4425d8256366412e849505860e8c2ec9011096619dc2e4901312760b2c2d18cc719b23f322ecc96b10a617244578f89060a14cc3a7849b8916175a1d1c3a30966404433b89ab1a120c8c7e3893a874712cc33b894f0746240a161cd9904ba265c24a825d1b3225cc795867705863f1c1918d091ff1125612e812b19a2125424d8ccf09661a0c2ec901120561d6a341cf3d0e86109c7c9455d87423a2a24dccd109361a0c25990110ece19dc684855d0e751a0e0c984b309b211ec80889aa893712cc66886830e8a16fc216849b1d22178a341c4b30326136423d894e892b366412e890e85871ccc7d789128583007416e425d825609741618495096625ec3418851081e136c0c987130cee332c42382c110bd1a0e25985c90cee1a0c0d98c7f0462168c1658937060a0c0c39d87eb09163d2a2d1c4b306360c8419181250bc6168c24b468389663c7415288ad081e135c2cf84730a661a0a24ac4b3092a25ec43585bf0bc60c8c1938ff2892b12cc152897b0cee3c7424a840f09ae167c23985330d0606cc12c82310d4232944d346a19a223ea46844683994a238a24ac94d12020e8e2ae8d08858736640958875054a388c4ab840f1b9d09760958d9919a20974667876f0586388c4288713081e064c0d042c3859225ec63a81930e9a1d6c213835712be10f212eccd10256366416184b307461254428886b0e26103c12e4495896638cc1d087091f5e21321d1ccd1059240a476f42c38e1a367474d42a3881e137212ec47b09ad04ae6cc85530256097415189b709660b0c4708677126a0c143bf8ccb1c0e3dac4c342c399a2333c3bf8f79130d0a8e12e8553025617246cc82c30916332c34182a31102125442d42a38966122c2e483a3130a19dc70082a312651a0e43889b5074715cc15288b285870b0c12e85531b320b5c4c88d9904ba0b0c095855305ae15cc1d189b90bdf3dfc45b42d7932a1db2161c25d0aa604ac6cc8cd1199e0b0c16b84950efa12cc7bc44958ae60e8e25982b916f10b5e42d8985054a15cc7e142c390e21db40c98c7484bb04ac1dc8d990d06265c4de8ef719960974473898d05fa24ec160c2a31c010976665848b09661724431825d0cee380442482a3824a381a12ec4e3096604fc24a8b79007e0e8c2aa8e010cee0494703889b0d4206cc16b825904ba0b0c16082a30bde011a431c8bd10c6218277bcd9902561a0c4cb84b31dee1e1479ec1931e793bde6cc812b0d06265c4de84b31dee3e047bc87149f03138c259849516f215547008677024a32fc15d82cb05ae226a79ec48509b13bde4dc88bd060a1d724dec12b199e33446cc8683132e12cc4de87851ef226324dec12b199e33441648d990d06265c25985c91f1e40b43ae898b03260c1c26c880d08e63d2a4cbc5c910ee26f448788d3060a1dc42458862921f0b246688f970ea7070416d468382561d4c2598683121e19dc42382cb137240b442f490f92f61d4a341c75309661a0c0958d99054a19dc78e897b1322332c4878e01024a381c44c81b318fe097c1188041132d381e2e482cb2061243e2e489891176243c1658cd903c23bda4c8c4b30cee04ac4dc89911c02049481b8cbf01520b2c703873a9373121c0648db493233e0445d497b8966138c2b985e51fee177a3a9cd9910ea1a0c09585c91b320a943a9848b199625ec76088d103660bf4755892513720b2c66c81e11e7925ee4bd85731167175c29985988ea71a0c0958d990ea63b0481347538b921d4c24385d70a6640223a9c753060a22ca341c12b1b323344667876f09661a0c4c88e231ef21c4a4c8ce2310bd1a0e66882c918ea06240c9868313223802341c75b1c661a0c1e9476f8ede21d671188748edf3e2c63a81931d821dba7c5c97b1c4715cc8224b7989661794700855906463e2a1e9c39f054a097c0208c7f1ba615541a583d31f91265e190815b05763e424c8c1250642056411880411b19218e7ec8f88825704ac0928d990aa6218c4c889b71a2226924c8c8631b32)) (q (ReplayFast.packedGroup 6 0x14f470e500b882223227dac7d711aa06bc41a41ad9f6a21e40d68820a00b07ac1134ff9813609c27fbc09102b93fce27585689fdf0ab41384e3f853a38fa5e1c45d1955288e5118383178513fe0df84fe9fdb0e2c6054fe786b21102700c4051c013f8e10484f69d4f0eb47534bf183022fc27ecc43307613f563e182a710c13f362e880e108d93f1e00f84409f8b038408f4e058ae615625b4c2951c092a8e0a3814115452c6614181d891d716bc4754b1587ea0dba55ac35309e12aa6554814502822ad2554caa9028e2da2587cb0f15012c46588814316312c3e587814316293f0e5448375151521167e18895035a21127e1c1b1035e20b27e0c29b0b1104160798101020a27e27d8c51d03c93ebe102803093cb03f40c48b0913c93a2e01e803b15491ee61748e8a8dcb1ee40c986e49f531c8c25b871e9ac302546b04f9f8132107c007841707e60f6226ac4d520153e66273854709fd3e5e14881e29f2b025c14582b6811f023c0bb81569f230b5407e81470db93e2e04a819e9f030fec1b842c1858e0b02005c005001632e27bfc4b70dc3064c0c786e09a430a3c6908c988a3314646fc85029e97139c7a541e9853207a27bcc0e102413dae25884d89ecb16d427f4f6383be01e27a6c0cb19ad11ae2db85b108d53d2e2a484fe9c7f138c71f84f2831b063426e4f419aee0fd42334f39848608f40954f3382ea027467a4f2f82ea04e277bc52106d53bd604c81870c093b8e14880789dbf158c7584ed189d215a2763c4eb1b153a6e16582f89d230e7c2b343b38ac60eca22ac42508a93a2e1738bd49cef0de46264e638b6a16b417c4e3fa08606ac118826a9c4f362c1208fa09c4b14944ab4d1b85d2346a711c05707b138462b18f2c99cb009c672412d807604b2322c0270c89383e1728e8499ff14446f48cff03b1275e01d89d69c0f06ec16d4e05813a3412700c28f1bb916ae0c784d885a710ec21c82d306963e542d54cd38966334a4afc07300ea16220e1c1c312bd374e00d82709b9f173c0f08fe88ed71dac6018341172536f62da85ad05ed36ce0ba819e8e5b0c943964d9d830e0cd26ccc87102b934be25284ab1ae2060403c4cd98b9e14b2667cd9302f205fc0ac4cc783ca05b2660c06f1de932460ba813c991f00740ae4c8d859613d263ac4b709ad314e0bc8ab8981f007c6d94ba7974e308a602c01f05c12fc60c3831c97632aec5f88adb04aa2ed255dcabb04a2095c5694abb9576094c5d84b0397922c0c12b8c1690770c9c192883a861f0c941874ba7989e17746294b8b8b9a40825bcc289051e15a220ec06d08392d460be80e4969b13a46dc49f382fa038a4e0c4d10bba133c5d349bd852609324dac0cb088e26c62db82dc933b0be417a818301c9265e2b78568932b038427a83331b79264681184aa931f114c4eb498d81ee34ba4c2ca3b18120de4607497b80f225de2618133094d1f8619387e092e7359408d496b98062eec1288bf692cb01bc036833492bf384427f441987ee10624abc29903c9054e0a881530245254e0148e6292a3064c7b1494d864a178a4a4c47f08f222c249bc0e106d611a2499c05707ad24b6070816c921f02f417049019c4e1744475c5b705e922ce192832711d522b639084bd0e3d220602882708ed70cec19e8b888c47188c3b584bd0ec121fe23f8ed090fb21f419d8341172921f6602833d171521d67bd87cf06021bb2438c07100ea067a437c1991e5d21ae0bd818102b121961928eda90b7102c42d4863848215a42b683ff0761217e17f889a90b70d4423f8c4a90a713a4771485187663a9a427cfef1161213621384968b9b1734294484796a227cc1bf8b4c904b11b46a984668fd704d4255477d81921dbe1ad84488e9b01bc03683368e2708b400982288dab0a3419b46a986aa3d0a341ccc1177d157629a857107a5154e054834b089113d62e88cd8893b15cc29f83d39c1216641289042874702342c9827b05510af61818820825704ac2a982bd138636644d683a312520f4c4be82bd0256154c165901911aa27042b985cb10f20a942cc8533060a175c246877287a704ac2a982bd138627042b985cb059621e415284270b3214cc1e988d5093a0c142eb848b0ee5127615e812b0aa615744cc43d38b961c4a1d1c2bd0256154c1d18cd106021dca1d1c2fd11a90af609582bd10fa0e8c46c81b31b320bf449683d3130212747f58e3f0696137c27a455d9f8e0c8c7a643d387a6272224ec12b057a0e8c46c8d99136226742df84bd05fa3fb21e9c9b10366109c17e892d1d5631fc16589c504620c6c1908323024a3d3424b899d060a0c0c2578777093a20921d1c2c920320af409586a91362272443e8cd10eee0b244c0842718ea0b74054810508750af61e983a3057a366409589b90aba21bc4278c8f10fd157634186d50aba3b1c45346d591963d944a8468392823e7c45a43d387460af46cc812b199e0b242e482db05ba06ac0548e091ba614cc2eb84730d0638144bb43a387460af409583d3106a21fc760885919960c1438743d3874604ac15e83d311b63b1c4c18ccb0b450f4e1d182bd02560f4c2178f4087a70f4c0d98ec11169127624580e1191a3dca1d1c2bd1b3204ac66783a310fe3b0442c43a3999e334416485c9074612743bc8983084e1b544e3874d060e209a3a6c54b0e27) (ReplayFast.packedGroup 6 0x541c48a88877f352c06d42918522076a0dcc119002a004c729850103722a1c0bc8f8a8373005408c80131ca62a542778a89012e034419184b5151606e401b844b043232ac649816d07aa0efc47e44b58232394c20cd05d152906e67298a95002629fc1058097037200dc30e82190be63a145404415995a2a320dcc16f1c8a036c53d80f301ee29f44e9906d002a2a4c07b89d301e629f404a80eb006e07b40098a7f02ea10545428219044a2a0454a828309de0c140dc4415853a177454b84031a763a0c03c81df04510abe20180951c6a0a5454380790c1a0a0c0ba8a7914f60bb420a861d0be63a3453f8239043e098415744159c8a112c7d34347844a08e619d8a8483b702540bc81db151607bc54b829b00f1076e04a8e351506004c53f8347044a2a1413e81a303da07440ed81d30c5a18dc11c8e83152e1554546854b19590d1e04a8e35150609f40098a7f034600dc73f8015021a2a445448a791bbe0ba40f88a8504d2074c128862d1f8617ac1b481b7088a0d543e1429185222a0410e852117f90a461fd83f5151e10041ee8e83152e0a445428015044a41ea148c285002629fc0d181d100522a3401f8a93151e07dc0468593002a2a246e581db03a618b431a862f0c9619346808347096a328a0edc2e315020ba46998a7882d30cfc53e40dd952e164c1f2808d0a0e09cc03b844b207a29e4013816f00062a041488523150637bc31f857f0aaa17745468a9319e611740b4400382de009c17680031a0233f4317800703b5000e000800301b90aa601e81a71cba32dc7274169840e2a5c2258507007a09cc0378465094229e453d802702d20aa45428415083240d454785510b26023470644158a0e128453d82a9150a2a4401e827300de0ee420a8ca1151d0aa6139828b051a2a0454381a705da0aa220ac169004e164c0468415090a275a154c1db0c363912103ca9700de0f941f88a8f19422a4a0caca7905e22a1a015c03d0a4a2a2c015851d152a01ec038806d00de06544e98099012a38045478a7d150a0f842ca827504a2081c15481671526345c1bd8a90832b14940ca41f3834a09f40f981d4a0ff01ec04b89d3013629f483f8a8101e2058c038806f21062a2c0f281eb03da0b8c01885f70c2a036c2258370a107025c4e9809f21030dfc547507f82c609f4675507d81d603c40718a78a0cf112c2299066893f185424f82e305e229e407b80da893f321c6418195951614741c28a9481eb0c6424f81870802365c03d80f5150a025c4e981951a7f33ac54041959d520ab47cb8dfd0b9e0bbc29185b881eb0c640c380f5151a128409e40f5880203d469f8a9081eb009c07a8195027e378a83dce7f151241e61c38a909d33112c142907900263a6453f50798c62147c17480daa093004c82450778a4241665fe836a9c03025c03c427f807a09fc68043df87c20f7c1f183e515162a345498a971f02380482c8a84a0eb0da4545507387162a22838c3dd01c2037c1b48a8b07da13345494d2984ee09f45428d29150541be19e8a7ca0db04640bd8f8a9a2f057c0b18a790222345a7d8c27304ee09ec5408a97043a3ec2835ca7902222a42834d05f16b5419e0748a78a0cb2a0c53f8a8504d2094410387ca898f414453e41ef898e2a140f781190c8f2a4400a83751511131e00a8225151239fc1ba8a9083df025400a8a89098e004c53f81ef1502087401b41ef83de40b428886470be63932830ce531509131e22584c720c229e2263c453098e2a4c1fb9063a0be2a3a830c177021a0392263c44b08a2114c5488a93023200542638dc5091d417600a905ca0bf41541bf89d28b1b0a541ff85630b1941761bb8a88a0b70a4472fc06d056d332601e8e5e997f00f401f8a83151a0fcc6cb4cb983de32de0fc8a7f0026274a124c08902ce0922320c099195116462c88a830f2a18d4320857f0aa2155454684a11975164620081870526365c18c809514fa058c53c8d6d166e0912124c5910a1607ec13b8cb9007a00ec0018a8314f632dc0ea83190526093c31a82490c8215442bf4cb984ee00a465c860f0552069c31f824f150615fc36b8cc90aa20c5465f505982f6100428d8a9520b235dc03c8a8f012a0e5c4e94d1b9a3629e282cc29b20af0cec5434d2394f236dc691505586e6414e00a8a88a0a30d04542504983e229fa821c34114f940f68148368a06f177454350318b1e16445478a85051a34aa816c511068a0fbc1b3502988ca2fbe2ee8a92966f012c0ae48f391e629441bf8c4a91e70dcc1bc8a6691e32374182877a8f270c9c19288f088c30c9c19288f288b7118422d85b88f231e4450b80f7166d1e460838bee8db71b6c814879301621e42814c0ad015e20ba36dc70b0db602cc3824b358a4a376a595c10101ee2cd21dfd02916560efc547502987820eec546502781e2036a810c011023940660518ce4a02737f46fc826e97db0c840bf831a96132fb45844e9783261cba737c325064e23ba5f6c19303161e3a584c6fb031e1b624f2cb0913ca2fb2529c37f06e6294a735c38918ad382e6dc836085a7109416945278b6216d42934b6583c208b2589c533070a39ba586c5cb0bad2ac67058b0c828b2ac45b2814516252ace0a28ab28a9316c474b44ef94fe13bc544453189ce149c29885491f2d36b61ac8e6b1b5940461af8ee0a01f)))) (q (q (ReplayFast.packedGroup 6 0x41ba130cdd7000a2a04176828302be09845fe8a7d010633aa130c005150218742f981fd000a2a0417680d9152a057c039852f1d0a337c0428a7f041b2a0c54281ef84c20aca06cc0051502080406c808314fa05dc0bc8a79150e0bb46eb8bfd0c3a147c2f985fd1a96141c58c40d99bae036207cc179030629f40788a7881b303e454680051502080406c8a9303de00c401f8005150217dc2fd86151bce2a1c0c1817f14f2351453d41ef800a2a04100805f01b22a4c1f48a8d01f30e4454483cb083903660028a8102be06140c3817b14f22a1c74a8a7c800b001406c8a7d037205dc65889d281b303e41068101000b001430a80d9150e07bc837452380ea01b420f41ef82ee07bc5fe42f3811202140edca7d0372274a06cc0050c2a0bcc07c818301b229e454581db1b462a5a06cc15f030605fc0c38a7919da0364549400581f217dc002852313a5001607c8005152a086c10b8a8514fe15fe0428fae800b03e40028d4b1cfa29f41c28177151629e429281db152d0bce2bf89d301f2078417180050c9a2a1410d8a951a9617dc30a82f31945352e0188087070a2a3c679cc951515328e54382e30c2a41bc5fec17702ea29e43108a7a8c9b15fc4e982e3000a021401885f70c2a415c179c179030605fc53e82f314f1163e0dc84c68aff03e4291c1b90b1e29f207cc0f902ee29f4128c1830ca103e61288dcb01f1094603685230c9a0942291cddf1a9509466a58523152e29e4128857f1515094603981038a42079207cca79000a057c4e98dd704a2020c5fe8a91020603e428f85fd0061148e53c80050a46328c07b89d2994729e40dc80f314f9094653e8179150e05ec54980050a4609425fec9d3000a03c45fe8523152d2ff64e9860b01e200146e5808302be2ff401880011bf52ff66eb8025000a057c0418dcb19c218ac53d828702fe2a1a081c9d3000a2a44081844f152606040bd8a7b14fa020c6e58ce08503047401b400980ea0da2002c07303da078c0f68281000a00245fe8a78850303ac14089d3002629fc1058203166b418454a4281994600260f682810012274c07b8004850307b46a54009801207b403682810a3a148454b8a8b0afe193607580368aff0fbc00a8a8905c60dcc547857f05222a1a140c0d1152a0bbc017c211150900260f6807303c9001603989d31c1a2a540028ded0c9900167068a950a3a2a5c0028a790306061467940059c1a2a5428e8a970a422a2c1f789d31a960014549818702f62cd453e40059516114c54b850702be0b8c06d861f0c920d9c01780050012339413d8281150a416c5414e0d8426274a291c07303ca147454a8e25151638342918a95002a004c28084ef0df9383654a852300e6078c06f8ddf83720bbc2634103952236dc081817714f9375e0808a7d02ee32c607b8a78994729e40bb8bef820229f2305c3ef07e20fac5458a9317862a320edc1db02f229f430580f1041b163c4e941db950e076c10646478bee18546b4420d93a603dc543820d14fa05ec5f7420d950e083454a821b1961182e2c7818715260fc40bf8a7b19da057c03989d30106182c13d8ca30c8d372e1718d4b80e6078a69bc2e7150d2cd64e98b350c9932de3228ae9007a001454183670a0e37f259ac20d152a274c0398e4915160de465b420d93a6084c54382e7041a2a5c4e9808302be33840188a7b0bee060430a8a93204e112c2298b35151534ce1c28a8a85e70bcc53d4cfd867e2a1a106c9d30106083453d818119e72fbc543420d950e274c6798a7f041a0b9c6704cf393a60e4465bc021151132c619f8a84994701d403689d300ba0a04143827b15062a1c5428e35030605fc0c38a7d14f233b454980f1194629fc10680310bee185432c8e71089641d2651ce8f065a375a305c03b0c1500ae1408a9704ea2a14015907e8a470e144e942ef84320a2c0f28a950026005428080151512004c2778a7f14f206e453e821901e6082c37e811d07120ddc5478a8b0a4a324c2918a9708ba116c54982ef206d2ff60dc8a7d05e2194619e8a868c9b082453f460d81361832323ca9504362a122cac1b92085163e10c90508aff0a5c0dc8a7d02c6005477a8a8915260d140f284530a0e32c406d454585ce068c0f8828303a60e36318862f0a3e3404157c00101ad0a460dc906e847308741458d5483df0b9c53c41b9802a2a240dc8545151506e60dc857f150e02540f78a9302f61004692823883df06e42bf8a8703de09462ee8a9683df06e471281b90afe2a1c0edc219047106e60ed8a9515020a440f6838d03de2a4400a858f15160abc0098a8314fe13bc0d38d3b1f4e141c231879514f218b42f581b704a22a1417481b88b1f0054544854583b60ddc54a41ef83b607bc54a438d802a2a5c1c681db152a2a04285829103da004c53f84ef1c9a18d43288544871b2a240ed8a950b1e2a3c69b85948523076c54a8e7f152207be1c6905283b70a4454581db03de2a1a148c29115020d1e10e907685230a44543834705222a1c04a8e7f002a00dc5488a8901d6043453c8e8302de2a5c1c38a8f1d32324a0f7c647068e39fa0edc1ef152e15fc54081db07f2418a31fce8d14fd15fe00a863f043a15fc54a463f852e079431f8a950a42147454581ef152d18fe00a857f951215fc2cac377151515fe04a8179052e01e425ac3f5151e) (q (ReplayFast.packedGroup 6 0x3cc06d8a9307e2058c5458453002a1914544902d068a2a041b3821d0a0e32dc17181e697fb06e453e8ca3002a2a245fe8cb108c641e2658c01515120dcc5454bfd800a03940888a91037229f45fe8ca3951e0d0401bc03715092ff600a838715112db60b38a7c832b05c40b9819482070abc10d8102966b2db40ff4b19800a275c6924ae98426082454a8a7f0a3a37e24ebc06f13ae2a5410d81e493af027c1df498f94f205bc6914953870633ca031c0631501196665685668ca713a4281464d8c7e193420484c796b6131a327c51d0b1519361fc841e8c83346c4e9463f87f2140604f841e84030bc481b40d9800a112c22680e5021e2a42041c9d31a66274c1798a85051e2a5c1468a87010629f406c8201021e1402100c0052052039206cca7905e62a141458a8104020a3c54b850b051a2a1c0c08a8f00b603dc06c844b19250bbe177837915150bbe14581e305e200140818a9505de274c318cd2b077d147e09e8a7a82bf027c0af405f800a017c147861880bf29f45428cfd14fa274c3188a8107ba017c73d8a8d07ce2a2c2928d3c80bf00141ee84cd089603c402f8ced0cb2147c2fe820f006118c602f806700d233aa005c5111972002a30fc17119d5002e6be800b06cd18761fa8a8e8c3707f4540460f950e365c54145fb85d22a022f9ca9308ba07fa297cef71529146e20083fb1526124c546450187322a42277c1fd13a507ee00281fb04022a1470089d2897f2d6c04f84c6877f0e5c54742b3951e09fe82f8a8a84c30a1454b800507f234a211cca7d02c635a406b8a8705c61d32068c16f0bf6009c0c0827f150617dc06880010ca60a0c13c8a81150a08e44e982611bfa086c157c39715290a4619e809b14f90986292825186fe2a2a11cc2191bfa3e5c28e82ee841b0f941438d0083ff0e5454841f5880600141478e0083af2a040d18a8b1c9618d432481d703ea2a4c226845320d507d65408a8b0346392c318851f0c5e0fbc14280eb005206e453e80db151e06040ed8a910222345c53c8d0105d20aba0edc37b1515075e8169052806f027c112803701b62a4c002815f152e0054544801314fe08e454081a303ae2a2c695828d206d075e06d8a9320920dd47258a910c6a04443248a7908a640b20afc28f1a09036e1fb8099083d01ae20080051bea0da422e8a9100d62a042908a9507262a3c04c8f6301b503d6002827304f6057a06dca95000a026400a80131dc6349428084ef20c901ae6fa81b914fa01ac54780db03ae2a5428d8a97050a412407a41d781b601ac5478401037229f4002808901ea09cc13b815f9c022a1207acdf50a0e10041b4844b08ca29e40b180d9150e060466489d7150603d453d40db80d62a3c0dc8a7d08020da42328a7902c6112c6fa850700d20f9454b8e83152a022417483be81b30bb47438b18811307d406c406b837229f4200836908ca29e40b1844b1bea141c002809900c62a5c3208a8705da01e406d82950c3a2a0c2f98e4280c706e453e8a7902c63a62002c1ff13a606e453e80051526061c328400583fe274c0358a8f0302022454580051502057c03a83e303ae03ac0098a7f002a0dac54485070712018c72e8b3483af07fc4e981b914fa075c1288a7883af01ac54783e303fe274c0dc8a7d030202245458005150201d40eb817f150e0a0c17681db0a0e0dbc656844b151a00fc57441d7800a2a040ff89d3002629fc0d18a7b00d62a3c0dc8a7d09a60f8c0448a8b02be01d41748d4503e2187430f85f30c9e075c283836f195a112c5468493097d07fe0358a8f030202245458005150201d41ca839715222a541b583691d42141c28d844b08c62a4c54b8a7904c2375c142800313ae2a1c0bf8a7a83df3a0c54a41db800a2a040358a8f03020a0c0448a8b0006112c004406380d62a3c0c080891516001454080750076018c53d817d02fe29e4543800308960da20c0c0870116076a07cd055151d0226831806b800a2a040358a9503fe022206cc01314fd022607c806b152a03644e980051502004c53f8e0f03462a1c0c18a7905d202240eb40f981b2274c0dc8a7d000a2a04318851f01f229e40798d4514f605fc32840f983062a1c06c829113a50226283850d19e501ae06c89d3037229f40028a8101f22a1413b808900d503e603982251aa901ae06c89d3002629fc0dc8a7d000a2a0403580f314f2060c0be8185041a2a1c53d8a930c5e00ec1308de680d70014540818115260984035803b000229ec0be817f14f22a1c07c82ed03dd06060c0818514f106060c08a7b030e2a1c0028a8105da344c0f7c61b03dd09861f682b3151507be0028a8101b2274c009863e80d703644e9801314fe0014540802902be01ac307851f0be608340f78a78841b00145408183150e0b9474641ef81b2274c0098a7f000a2a04014815f01f233b40bf8545150d03e60028a8102be354206cc00515020984543818302fe03e453c8a7b01b2147c6a240d981b22a541308a87030e2a4c07c817f02f229f404181ef15160acc53d803b000a2a04014815f0bfa33a453f820d00d50ace1f88e83152d08360028a8100e609f413b820c83df0984543817f14f600ec0bc8a7d0106061c549818314f233b407c80d9152a0014540815f00e60fb47388953131e147c542827d0bfa2a0c67481ef14fd09861308a7902ee) (ReplayFast.packedGroup 6 0x9c4e981f905e6009400287a305c60bb4315809714f1036e54383f5000a05bc0b98a7915261194266400380162a2c6568507152e036c543800b151632ac069802905e600dc54082770896000c8148a7881b7002c54583f501a6009c4e98029006e2a0417980051b2e2a0c6498cad0a0e036c1548a89071e2a442318bc314f205c454940d381a606e454740d3832a2a4c0148037150209dc179802713a607e40698161131e2a1c1f28ca9152d06e600281b9152e0fac546820719e906e60ca8a93005200dc540827705e6009c4e981f901a605844c78ca9150d06560148037150209dc179802713a607e40698161131e2a1c00283e307e20fa45478a97151a0a6c67a416187ba058454983e3083e2a3a0b0c00b1d422a2a07ac0270716274a069c00b1516001407a80d301c903d60058a8b000a41c407480d388ca2a4c1f183f103222a3a005c02713a600141c18a910016034c17180f514f203a4071845f021e2db454940f581a600dc2fd40d38016417c547802713a600a401b8a8104ee07e43268a9706f22a2407a80d319fe2a341f980da81a703ac002844b01a6058207ac0371502417c54780f5004e274c01481f904ee07642f885f705e600c20c0c10f01c9002e01b8a8120be2a3c07a802904ee009c4e981f905e600140c0800b089603a407282e301d6189207ac5110321002e00583e707da2a3407a8a928017417c5478029006e2a0413b82f3001606463268a9681eb417c54783f7004e03d44e94181805200dc54080270c8105860728a78806f00dc14b8a8702070cec0144037800a00dc5478cf5151a05840818a8a82c300dc54780050cb5040e01b8a8f000a040c3028a92820700dc5478029004e274c002838507062a543268a91152e040c0ca816702e229f453c810f01c5040e13d834907ce00fc179802713a600940028d010c86040c64f836714f20804833410384f60bcc01389d3004a35ec2fb80050a0e37b453f8faf01d61ef45f74037804e274c01b82ae81070bc482b403784fe00a4179802713a6009400285211c922cd453f8a93040a0f8c01b8a9704f607ac1ca8195152232b4546803f19f2020c3154037800a34e2014c02713a62a140148161151e00dc540828b020500de01389d303fa00dc53f816100c72a3c01389d3004241ca01bc161151e2a140148063004e274c00280370bee17c40f98e4d15062a5c2018d26806f009c4e98181000a33a41ca80eb01ee00dc5484161950a325c01440f581b60de454440db8796106a014c2b30052107a06cc02709dd00a654580630052036403b82b681b301dc54a802713a600140f68221043629fc54080db152e393431a85f10c9217dc73e8a7d06fe2a3c30c83f315262a3464f8de901b229e206dc02701ea274a031c02713a6018c54080db151603e62888a9701eb193484040db8a0e036c64a8a8e81b7009c4e980631502141c0c080890802100c5498a97050a0db41ca8a9108c6187c53c40898a0e0daa041c0eb006f00dc53c406ba0fa29f2031c507005239e454a4029804e274c00280290a0e018c5408b1900d62a2c2848a9702be0efa035c28b004e274c081861c80c700a4002850b0a1a2a5c545828f1a7100a601389d3042600a454b8533004e00140358089150214ac0318d2700f22a0c041828d007a1e54543862f004e274c1cc8a911d42182c6f38a928113009c4e980891a65025e07580e28113009c4e9828b000a18c2035c02713a6018c1b58d3280c7009c4e9800500ee0e143188a8a8053009c4e9800502be0a3c547807908060942013c0291516009c20c402f851e0ada014c029152e07d42c74029804e2a54014802f0a0e1424545850b20b22a02017c027152a00bc82e8a8a805f009c54a84b5004e2a54031802f00c6009c54a8005012e34940448a8080c700140318a810b2a2a1404b8d2480c7018c549903707e2009c54a81b914fa00141248a85051a3802031c027152a03d40dc8a7d000a018c033816502c22a1c53d90310b21018e2c780f5000a025c6938e0115060a3454387950c5a18dc0d381b914fa0c9411d857d1992064403540298b2a2a1404b802903022a3c64b8595150a00140dc8a7d00c63804146865080c72a2c0f68595150a087c53f8219150200140138a9500520604547815f152e142c72686350c920fcc1fb8a8d152637a464f844b14f2075c07240298b2a2a1410c8a81004e2a540148261050a2a3c54b81f500c500a60138a95000a16545428029152e057c0fa8a8f00c70df45454029804e2a540028595150a018c70083dd04322a04014821f14fe07b40dc8a7d0a16393431780db1a02059c54983f71a2e100454781db1521036e54a8a810a1615bc01f8263151a0fec29540638b2a2a1410c8a8103da009c54a81b914fa09cc147828d05122a5c5438a830a16059466483e507e22a3c06d8a92806f118c0724027837229f4013822520a1009e2c781b914fa00dc547818117fa29e40b1802700c62a5c1f2801301e629fc07c8a8b20ee2a041748285071a3a3207cc03701f1018e01b8a8f03ea32c201bc0370c9a2a5c5fe8a79037229f404c80f301b62a4c1f8801314fe058c013800505e63ec41a28063043a2a041748e8d0a8a18bc5438cbf1a01018e3268a9717fa29e40dc8a7d01e6324c83b8062868b3ec4179864d152e2ff453c81b914fa))) (q (q (ReplayFast.packedGroup 6 0x1967f9826b0ade387a031cd9b0fd62fc48114061830e133202fc2410ad900de1d6856c8057071c06682de805316d42d682f4804f06fc7a5400b864e1cb2002c5850b160ffc2b64003875635d2000c00b14f2001469b800505c6017c5408037001629e401389d3005229f40788001000601ec0318e8f14fe00ac0188a830bee18540308ced0471018e01380290002018c0014005804e00a40008003000a018e54280a104f60642002c05f150200040058a790006009c4e98063150e0194541802b14fe0854002406580c62a1c01b800b14f2009c4e9802914fa03c4001807b00c2338453d40638006027c5478037001629e401389d3005229f4078800100d2019403d8287152e00c42fb80d113fd01866f18b370dad017e0148001050609f45438a8300be29ec0ae8de280bf002c53c82e9000600dc01389d3005229f4078807b19c100de01389d30c36000401389d3006e2a1c13c8287150a2ba454b4037804e01844e940298002000c01389d301362a1413b827915022a1c01b8205005229fa01bc00316b6009c4e9809b150a09440008279150e09d4541827b152e09dc5408065001629e4001807b00e2009c4e9852506e203dc2258031093e17da000c00b14f2000c03d802713a60004033803700be2d6a01bca7d00c62a1401b8003067e1d3454340638002019c0058a79000601ec01389d3013e2a3c02fc05f1a7d00de00080371516019c0058a79000601ec038806f004e274c1718063150201ac1f28a970106026c53e80f10bfe07ec0f7408380020b8c0318a8100d60f8c5498409006e2a2c033800b14f2000c03d802713a62a1405081f907be17fc22e8db680d7002c53c8003004e274c5478b5b013e29f43198a8480c7000c02f84bf151d017e01b8a8b004e274c1f183e515262a5c2928b34806f002c53c8003004e0f841f783ed151e2d6c54b805f152500a60f6802713a600841078a8905de2a12000c02713a600a401b8a81000201860f6820f04122a1453f800580420bbc5444001801629e401389d301ee020c0148063001629e4001807b00de009c4e98005007a00ec0308001150629ec01883190bee185419780d6806f009c4e9800b14f203dc06c8029006e01ac041c003001629e40b18a7d16b605c4549802713a6417c1ca8a8b1d422a42035c0d900c7000c03d802713a600943154037801629e4001807b004e274c01e803b00c22a0c53d8e730bfd00a60058a79000601ec01389d3150e00dc542809b14fa03c40148a8105da35640318a7e8053002c53c802713a6000c01b8a85013629f40788029150e01ec0358cb300620004323406b83da342a01bc0290106002c53c8a8702de009c4e98025000601ec67b8029150e002c53c802713a6000401b8a7f00422a24041806b0bee185407b8d688107000c037802713a607b40fc81e3150101ae001807b004e274c002838b00622d6c0354037950e009c4e9800b14f203dc01389d30002002c53c816f000601ec17380d28053002c53c8a8702de000c03d802713a60b8c01b8a81005200040448a89004229fc0418a8f16b6027c53e8a8501e2034a041c003004229fc0138409012e028401389d3000601c4834808281a7035c6738fae812f002c53c8003004e274c04d89d714fa0784078811b04121982044c003004e274c0448a85013e0e2c5474089800603d45ad81688053002c53c816f004e274c0148cf91509020e54583970a5d018e001809f00c500de00581d102d9002e0018037013e2a3c005802713a60e54548846304a100de00580371516118c548802713a60e545478a85000602748214037804e274c001837f098d002e00280e9006e2a1400580831501002e0058a8b004e274c07c8037150a09dc01389d303f2001407480e501d60b8c001807b0c4900de0058a8b2106000a014c2910005002e001807106d1000e01389d3000a002c5458003151e00a404484011526059c0b88a7d14f200dc0c081fe811300dc0059074806f00a40018a8f00162a2c01389d3006e29e40b885f2806f000c547800b1516009c4e9846303fd00a60448a8300062a3c069800b151600a401b8a8104ee009c4e982f3004a001404b8d01007e2a341fd8d9700f22a1c14a80db01ba32aa06dc00b151600fc20a409781122a0c0018a8f00162a2c0148005012e0dac6cb807906d22a1c14a80dc812f18bc01389d3004a00a417980d3006e2a0413b800b15160fec546803f0c1217b40fc807701122a0c0028103150e0cdc6c982e306160c640e98a7b000e146c097408981a6002c5458029006e2a0413b802713a607e41798025000a069c6648def0a0e18e46568d3b06d62a3454b80770aaa08ec1928d1d150d000e069800b151600a401b8a8104ee009c4e981f905e600141fa800300f20a5454180891992141c64a40898006002c54583f5000a01e414d80da8007002c54583f50112000c5468a9700162a2c1fa8005012e036c6cb8a830aaa00dc54081a701a600a413b802713a607e43ca862d0c6e192c11d830b08360ee41d384910252147a04bc003151a00fc0058a8b07ea034c0148037150209dc01389d303f20bcc00281611992025c3074161805200dc540827705e6000c546803f004e274c01280d300162a2c0fc80050a0e2c544a98a9108c618ac53c80eb01e21ef453e409781a600a401b8a8104ee) (ReplayFast.packedGroup 6 0x15a244ccd5b02d91b96372818b031e1dd20bfc17f1a3d21fe00a811e907b0d7c28247fd802a14123fbcc17067630e2388c07100ea0672021c6e30e92010c38840b3816610ea3eec5e30fba1fae7d189ac8fbb3d142f147d9886625da3dec06d19791eee0c7878c8f73043c17c476f81861dba374c2cb0dd20c723d1c26b003209b23cacfc708851e466a3852a8ea70e7c6c7472d897a0bd41918ee483b3173c146828f03b11ca6164875286530ca4669470b80ae05622f4c5730cb50f062c0858300f10eee2c08e4707f635d2119c2330bd106560378c9c8323064407b819513be0eec1e089dc8c73371c22485c5003618e2048c0150455023e4f9808e80b3024402c46e996a20bda373c0570d96279c7118f3302b51b5e21184a48d6713741a0859e8cc331fc279823109be15a232fc05704dd196e71f85988ca309047d0805e806f00dc18c8dae8c9b10146984037875a00dc2b584eb1a99192e6cf8ea70b661922322c0c70c8919261d680371bc612a2323ccad094919166e1813502dd190e18282788c83156c4f98e368c7332440ae451f8a3e090402f856b0b6a2fb40af463781360a2415b4195832a276a31ac37917c118ce4fe8101167518c607b80f3143518be212843a8c5b08240fe8bae8c570de45cf462598822f742868c2e8b7316e45a5461f8f722d1a30ec1f7143d186e0798a108c331ee45a382e5167d18564f485b31b3d183e2b4812a8c17114c5b146098b722d222e2c01f10ad0c7e1208dab063e16d4165818719ba362a157c5c5055d18161b88a6b1cee316a0b1c4b302c515b62b3856d052b0a5412243719cb20dc452f45ff995636922fdcc771bb6316a0d6c48b0b923f3a0a3cc41186215545fc4145835a3ed20a0cab1028a051c0a08aa0898f405426388ca81db2bac5ce80ed16a517ce1bb8e6a8bdb3144630837318dd170e01c803f155516e62dc8453089e30a22dccc2b08a230e22d2c33d06822d0a0c8ca9b03222a741e08b5c8b4305e40ce45959aaa01dc28045918396163e094801b0ca515f64e184b71349151682688e081df03dc07789ea8a5f2c2c07f89f08a3f0904136451b83760b821d9c3ff0765141e0bf8317027113be4a1835512c5131e25e88c087cf0f9c65344bf999a335c19844b5815a1ba4059872a893f21640f48860893700f401c8ace893309047684465889a113c5a3445f8b6216d4294441b875a35d220cc479085a12c42e144158b7a3d521f8c3f1090a120c45a43f18e4611fc38e4069890e01a21f7c40f0b3d0806211820080cf030c03343ed802a3e7a0dac5eb03690fae2088eb687d307946fe828b04d10f9e6fa8c6a87c715cc2cb429781420a5c159430f864a178c2d2830e87c30f8438183050fbd0f8618183070e550f7e46a818f0f410efe274854d09fd0ef610d8eb504d10e9e15582ad00f10a4614887bb03161dda1d1c779031e1ba21d0c3a10fb20c1437e43a1860e0c0c392439988be35b42ad438d8132089a128c5bd04a10dc61be8a5286cf122c7e2421984323e521a4c10d1ac1059e1ff8ede829f053c0b3434580723a2a0bec17d0279070e2a681c2867f10cc697432f87ca0e8a185c5c71dd90bce6558c9307ad0bbe2b3856d08063a8a129c0cf003e1b42022c25300890ace2d78e92812f025c479838306f60dd45274097812e0acc1c7838714b10ace62183951495025e04b8c448523064c373427991ce236414888c70566237c208853d1efa09e42cf872905de0a9c7ee87dc85df0acc46f8291118e239c47184e10a6a15d42de8f1d1cca3b6c2898515095e2264191836303a22402159c8e711b2104415988e3058314e40f942b391ce23642088291118e17242a382790bad0a4646c84b711ce411c160872911ce236415988d10522231c2e484730bae14cc2598f1d11c63f743ee82ed88223b2a160c48511b10ace14888c711b2121423f87291176030c35942af896e0ca42f142a98966135a148c47911b10a162e485d684ff00540914127824e125a13ec01b02b909ee2708ab484f311cc24584dd03261ca213ac4e10a6e144a04bc09718ad09ce059843e84c3006c1eb425189ca15ec28a42499a5e0ebc4bd423b8b923f642dc4239803e005c717421f8ada159c14a858a810715d4041421590fe3b5c3aa847d12d9081e04d819e840b172424d4201895e3dca0ffc2f706660be20fdc29703d507e607080f483eb10cc6cf41e98a6611fc242841108f21c2c42a81e91faa3f7442e81f38aea165a0f4c47f08f22154242870b082214cc0f4885d1fba1f0c17f883d060620bc0f7c0c119ad07a62ba859c83b7137c2d08e130ad10766014852883af0cf450841b986aa0d4c4a341a78a3a07a20caca4f077a29320c8ca9b169d06060c087fd06a21fda0c0c3550fed05c604a8e3482df007400c815a82d308dc80e416782ea04ea0b1c411081625620b0d00b118104be23c865e8253090413740af818e02ba082c0df05963c5a081c2c11aad03e616381c705b503d600e80b18026047a057c1c71b8502b605680af01621e92056c7af015a22f206ec4b3133d036e4c984b7135d036679589b281a706cc75540d181a22ce407b8a1881a3040407989fa814316bc2db82f6812f23cc1c58a5a81130e8424c40838a6a165a03dc09f194101ae082879080d310bc7f34067891236d2031c2cb00c5)) (q (ReplayFast.packedGroup 6 0x2c3a38b910b3e0e8a0c8c33101e606443c9846115261384733894684ab123c23180e300e607ac20b819b0c69070670382c903761d0c0e041c393b6010a0e0c24d04dd010e39489b3008626bc55083310336070c035800b1fb6070416d8c050b6e16c431f8825012e08542e68523049704e44c841c38d42039c07185b105b2258c0368658808726bc55089b301aa07040e183d50496123c2e482db180a16dc00b804307b609542388c9515622aaa12ac07b194208bc113806f1c2d010e24784730662066c20b861b08ba0e44005874717722b7c5fa8c21008609544254391882e186c7ad833101e606443c9883b072214cc2a58a9308c2251c2ae89448723105c30d822b01a214941c8465980e6193c55589ac87ab1a8407182d900e601b4327822f0a9626b21c8c00b154618c211cc07711cd035606a8e070376146c2db85b10b6a0b245508b19180a2a5400b826f04e208fc156839107aa066c035800b066216c42db8fdb0c7e209430d82150b9a08e420b463f86da37d423543d581ce038c41280751fb60daa1c8c19b091e23f41c8863f07aa328464a847087ab0f54656861a8c7f18fc1ed4391891e105c30d845d0722152c74186588723105c30d822b190e034620b833101a2002c3a38c21186e0e4452140d18662034431889f701e728ec08080f313e128ee59980f7141d27de3c9853d03722cac2ee8a5491fb038c29183db01c6148c2478463033628ec6418635866227dc31a879305ca0cf47348e5b06a623f251dc0e30a46123c231854b14752c664ed80d49547118429b87928c370cc44fb861b001503560e080d493e711e439a464f80e601b415a4245948a0de461440d59546301432982e1002232bc198819b048a039c247821500d6002c6118b9316921edc2e6823901a9173626286231871091660282e1002232bc19882db0b6a16c42db819b0b9a01bc0368071048a038c3278239082e27cc1b58b19082e186a4f9c417195e0cc40cd89f30016152c11585691b4627da4f9c54b045615a46d1861a8c9f132c2b484710b16368c2a5822a8b9b0cc40cd864f0472105c4f98b351676002c2e689ad00ee0dac4fb4b3b882e17344d6807706d6186a4d6c2b5200917361e0854b0b9a26b41174b3580e601d426182b5166a11c24f9c9f31aa6156a327c64f01c62cec03b82b516bd2cee265807908e22de459acaab06d5193e0398075048a0ad42b4822f0c9e089a58cc00b13ed2c4e5c28b970b262e42587c1e910f52c2e1228004932326442534b01875e35c24a0c1c712b123ce479898690970d4c1aa884a908f0d4c1aa89408c37211c30d4aab845e14841134a7798d22aac53b4a3b803e181251bc9d503fa25a24fac9f5160128c65188a37071e0e546044a3794760e1c51b4a31946228f2577c77f06aa1d72532c49314c927de57789f706f20e2c6134aef984228fc1bf8c1e95d30ec410f4acf87160dfc60347fb881a1fea55aca3d204a305251ac3690c0927de5208373148527d61ca837f15dd1d1e51a8779081a1d1a30dce690c3603cc4fb89f4946b102c208874e8c7f148c31f8cf51ae9275e0f88a34800b00142b448fd93ae23f2559ca25178e0dfc5e24a319fda3052517cab314620dec5174ab387060e545f14a2d945a07dc0fe8a3c945b28cc1078bd08d871b0c17482e516911b0e3618bd68c6728cc5f2837f17d118c631886328c6b18d45164ab187ea140251cc20f041207f45d64a2d946228b41b98a2e8c6b18d41c5837f17bd18d631a8be292a728dc1b98a388c0b254c302484781ee2ac4423461b8c36211a558c38b06f22d52555c37f18ed2a8e06682e09543004400982e09537105c04b40d99e5603624c0c5390ef503664cf84bd01b118ee03b863a8b37260423f859a93033aec4c04a97881a0d447144a959b9a07246024a9386aa3b0c278418d88220632548c6951dfa197a547c33b0b312a3627885a708792a2e06081c91eae0b7a544c199166d29e60e68a78950f104439a46cf8d9e360c33d4a85853e21b2541c6950c6e197a457c40b115d2a0677f826e94ff05dc07149b59b0a00844da44b5896a02b43ae43c9881a0f2253ec41112b529ee14581ea949f3db45274a79819a36b2535c4e11f7d139e03b8f4083b3139c1f3407d85160762022c07d0089170e01d85c2862b0c544de4a5f84263f8a52cc3511ec10926219824894a707344ac47b79e9e1b8c0c987b6949f3ae43cf4a4d8b5e3f4a3a1c1df0556089a027c04f1fdd03561aa835311ee1d0c06a893e877b005c00883bd044d287e0dd8055143309c4508c26f055609324ffc1df055608a24fecf2d0a55277e1aa83530e85276e066851a93af0d5447b49d3885e1e524d9c0cd135f070417049ad83be0ad2216c5731ff5049e21684bd024d264e77d81830241263e15287c292f707046f2458987f216223f5cf450fd525de0e3804904e104de09b8977095216dc5f84977826e12aa4b4cb0f15462acc5b340db81b612cc7824967838225624b1c5b71049256606382e092af061c0c1846892a72c4c72b8a4b07122962480c2370872169c2ac48f386a2259a473c0710569238e1568035045d231e6fe88c691bf0064647486f90de057246cc4e71fd12346049826c83ff16d40ff485b938e262c42d8968919707146c448c783ca0a2c13544fd86be13f245dcdfd12ae) (ReplayFast.packedGroup 6 0x10c586821b043a085c1b38a31002e03b471584f7161635ac12b88ab0792239216dcfdb08d6088611081b909120d541a988471f0e24fa110cb0d082e13b41b080430a660db416d8097001e089407685331c562c2c6b581179292235a076c683152638ac42e4059843e016424581e100860884069847301da14dc29e89a91986262a076c4ed06c20b8c1de8117001e0864009811902222c9c5758c0d1782095c076422183c211cc02185330442034e0dc848910960d541a980d3114108867158a93117235ac42e4059843e122c02c85cb044200cc1dec41709da0d841b68604844300cc116807d056a01c41b48c6680b314cc10f83bd008613b41b085d30a96016408b800f023204440b682f90646141c31e84ee80b3087c2a5853300b2089c0d583d480b3087c2e9854b0a660ef402c82210c1a0b2c17c810b0c2118f62448edb037118462768361004518363278059053a343409c816d0216043c30681b919161222306c04309da0d84277c9ad09ee38ac30843bd877a1754116822b0c9e00642e584ef05960be43dc810b02b913be686816d0216043c0ae43d589ee1aec244439187aa0e42244c4ed06a613ba1adc1890685087e061863d043e0d6c20b876f091221cc2c2848d1b8e131422481bd151e00cc00d811f024609c40ca860c90e712346e382470b662ba438880330245087e31e821e90af030c5ea476f891a3f6a10fc35b018612347ed8ff10a66010c6e38247089216cc1a5803302461c441d8821f0c7338ec27b8e2b04f206cc4424489891229b45074553886226421adc63d06b606f41ad8a89017e332c24687071fb6172c6e3863906da16cc20b84c510c604141da80510b0a09c413784071a4d0d6e1ad85331fe1125e2a9822a86b7125c1ad8fba8c7b12343b74553822205b224bc0bf199618f42a98bdb091a3eec3838fdb0696108c42b81251c5621cc06d84968c7b00847dd4553960611cc66580bf1b8e131422484430b6604fc21a80eb008607b4171885704fa006c0cc8c9102561ca42a98309098e18f467180b900022c7412b8b20960702fc665804317b613142468fbb0e0e3f6c2d9836d082e215c13e803300360664648812b0e522c0c26381b315652f6e05f8bd5891a371a5a7c1b3209d154e0d985531ad515b61d6856c8aa7154c5a746618ade19825e8c01104552f0e0618448977308ac11781dd175f0ad464d8ff689cf139c79444f586aa2032235c0e109ea0acc2358df51f992eb61aa8e2a973b06f434a4b8f8022112243fc01f10fd2dfe0f08b6d837a2d8a5b3c0331ef12d8e019822a96b706f40198b5a96bf06f402f4b5d89e238ac2d3843912852a2605f8a8896b70154061835b00452d5619a80a0892b007c24a4b5380a63b9a365c01f0d95251e4a38566826f36c42d98136969f3ecc2794b4787560fe41e84a9f819212520afc95f02be3c9c499464d801e0f6209bc3ad13d23a9c09a81370c990526020814885a30b4454f4af3835e0962563cac70a222bca5a1cc2d0a222f6a59dc1bd0ca30154094442186b6108202fc05504e100de1d6805f0ca216cc01b4b35802e2a02168c2d109e52cae1188ef296330c8c713464b836613ca01bc0370c95094e1298dc6962f08c46a187ee962306c441c4b0f86c611a2585cb0f110d2b7e4b28d5c84fb02ec13e42fb9c3a0bec567c56f1d212aae2d98d909553140c4638028951f0db41da840694fb10c412543bd822e0ef253dc7fd045d29b6070887e94c33ad44de82f494ab06141d24a49802a089a523c8b306ca118251fc1230e86047a51dc98b06ca25d250fc575151e3782508c39f0ade36920b4c7010dd61bfc38181690de1283e244844493fb1c0c20786f293ef3e046ed856a93eb11fc54949f186ae38aa4c2c2ff0e65254e29e8a928c57254c1a0862a92a726145678952831b12140c645998536258a186ca930b320c3449e49eb881a29f24edc4a7030a26424d9c5bf0b7a26824d7c1dd161526b65548b11000125ee1d8856a92cf07744b1cf3f1b3a129a021c103008514562708514928f101410f49458aea2582315ce691cb60e2c31548fd9c820eb410f48e99d6a27f2473c31b17da0cda42cc09f1aba40fc15a483b93ea2782412c82513d6040458b482581fe03f450741b5836a17e23a1c17701d11ca65bc82b4848b1d0c39482448e87307c51f838318451ca61c7837514811a865c78341180119663888f288c7f3d441ec463581d2046a30dc033044d17ce59982e916fd14be29e85370f0503be077852e8bdb0dbc04b45cd80ee3d1a021c9670085144e27085128abb104442c45259e123c3a28dc50b0a122f5222ec54b1e2510de21f843708710f5603780710b150ef6007811902b90e4614782b485b7025c1118254808725ec02142d985b20dec1ca8a6085b329b41c18c5c84ab0b647d28255189a0dec62342d98bda17cc625837d188909561c3837518b5070e04f82b4838308943b541bb949230dc1bf8c2c8323291c615837f1869041e192832711d103ee3f584d681ef08bc53d822a81ab03545a480f71489035607d810713e103466198a4506fe30a2021c0d50086381c0dd851b0b620b2400b80d10bae28441de40d18086146c0dd81c3002e381c1648aa101aa287c20b8a95180a0cc40cd8473091e07042c282550c360d8c22e8cad01a214cc1de829d0322))))) (q (q (q (ReplayFast.packedGroup 6 0xb440568059008603f418682750a7a14a42e984891e4509d63a287510c7a120413a430d808606e407e82d1090e10bc12b8441069638ec32140fd85a206e4056805900861d2c3a7846b0eba1e142978e3c815b01640218fdb0a9611cc243830d015a254c29e86430ae6196c2cb83d30ab902b602187510e8a11cc0f0805906aa2a4c79b843f086e39d446980ad01fa06ac7be845b0fb20244114837d08c6081c5cc430d861a125c4a98754892f14f4208895307c61d6a186c4ed0e561d745778f3485a306e4168860d00863f6c239830d060a09e42638f0b0e8a3074460430d80b2188c7ed8473061a17a43bc430d89b2160c19e81550bca15cc3b442d1861a0b42210c1e108b62d444ed83c38b96125a168c059091e3f6c1688420861b016422f84ef0786010c2cc830d060a405a186c30d0a7a184650f86ba861b055418645998c221812277c54b08b5117e5a88a550aa5116e0f082b39eee3dd40b682b30b32117a1e1c05900860f0c2478fdb09de10821e1c1b907860164021853d0bd2116c791834b0da211cc389864a8bd314f402c80431fb611cc38987230eee3e242f4870e8e273afc2e7c3411e3d160e0aa876688b71e04302842d0ec90f0e02c8769087a1de2186c305119106e61e180430b9e06e43a5830d08b614a6241895288b7080431e430d8ea20c1482588b48373173c1e185cb00b2010c0f08fdb0a9613ac239848719b214a422d84630ade160c15d82cb02da0c8c68f89651e7e356c29187131c620a7415a80cf037a2794048800f07b609bc118830d12a612d40dc843e861b1d4429e830c8ea30c1445e45cf8786016402185cf0e961d3c3a8868309da14dc5778e2a8ea31d5410b875c8e9f181429789f50eb11d2e24389d28b9f172c02c804303c23f6c2a584eb090e3364294845b08c6160c165816d1a3e259479f8d5b0a461c4c71882b5019e06f4048822b001e0f6c3a389df17362c945738f9117790f0e1e185cf05a11aee182815511890b4602c804309de1aec16883e70c210b461688745860a236a168c30505a2232235dc60507ce18f618288e489df13b431e84ef0d070d5479144ef886a2bbc3bc84ef0ed118f630283e70f050f0e2e784210786183631e804300b21834308804300b2183431e8217090a0c140c988d31ed6232231ec04300b2183429b863d0ef2192e53587608c7b016431e821708321da210bc537042d18f63b88f870ebd184629b8305118229ac46d460d8c0a036c79e87650f0611e4823442180b2010c2e98421060a22d445e8f871161174e3ac8305117110863aa87511f0e1d721e1c0590b9e010c21083c31d5e183418288a71146405c0aa43c38c0a174c205835307860e7c6c784af09ae11e424287648b47168c46d460d8a6e1d3c5358744884310c46cf87bd19421082302cfdf11ad174e45583050e95173e2a584eb1b9d144e19e8dc88a0f1e5424bc5b713390f9e1aa83e687a30d5427b82d515190b461aa84ee84eb14dc549421f882231d2100c5371759068623f843681db16f42f1405981da016410f81a104ea08041aa848b04ae0d2c16883d50a4a161424b897f03e610241b9838707a232b463144978a4a3862168c2d112fe12262de857503e60dcc28942d1842e1222100c0ed06aa09d424581a104ae016410f8043131622f42de849710c20f5429285df04020b4224bc98b077b13843254275834203b410f827506aa0ef2235c535143d0ef629e846b0a0d09d60768355077a068410f827513050ef60768355043e03b40d083bd0a7a125c283c97f14d625b224bc3bd0a7a125c8048854892f3e1c244c53d201221721dec35512ea10f44c142d189c20b4217dc39f19010b6e2128f8d0c5d068602c85cf03c23f747ed854b16da0bec16d8fe91cc600a400980df1a1a2d92076c21f00b206841de849701da122c12b83d5091238ec79189f51389122624582571c7638ac4e840ed80b206841de8489043e068402c83bd01d913be23f8cc2892f010c24b848b04ae13bc1f38f2311ae35ac43d44ef9c5623946b58886892f03b4244c3e70a7a38ac777899a87cf14f427885a71f250ef60f0854b16da152c7ed847303c20bec16d81ab086d0b6e1148adf092d068602c821f05b60ef40d08f2312fd0686208853d1c7611ac070848b010626241f3859f11fa0d040d0897888d710440418971087b11e40aa43d581c2122c58683c90566086c5af43c981c20f9c7b98fcd195a251a1dece2d131509d64c585bd147625d413a8ef11a1215bc2928b1912790b6e10f82db0a96078429e84f703562d8a17dc54b1fb607841658f671eee0cac0888b650456099c42c8ee685b73f6c2398fdd12ea08864c181558b7e12dc7fe8f5c80b3087c20b8059037205542448535108e085e20881f282ab07847ee854b06aa0d4c423853d127e104425b85bf18e6177c2b78790822f122c6468b0d0436087410b82711f8a05547bc4059843e016402180d3022e122c12b8e3b05f613dc79184f10442137c2d382db087a0b5423f88d685b70b6c4c442fb89da0d84715841710b5045e0768f43008614f47918e3b09e2137c2d382210b360b6c21e82d5022d0b6e17d8942844313c42d384df08722d7417d898881db38b44d48cc51315034e2a58b7e80b3087c02c80431fb60b6c069825701da088212bc533161903b620b84ed06c2) (q (ReplayFast.packedGroup 6 0x2c3424380cf08e6066c14881c50a0a3e0c048801505e227943a384dc873302842a68b0d091e02842a681c51079058e050816304a60a4614886e50b7a15ec128c33d0bc1058e050854d161a094423985cb02c60e6471b8323895e13620b1c0a10a9a2c3423984dd09b207147c1816284a715345a6425181421534586848f0a9a2c34239821b04a2094c0aa86e084a7136478f80d884a316cc22f8dbd12ce398a10dc54d09f9028601583a1015a028401583a11fb611cc056818d8f6e0632056c8d5060a1dca050c02b0f6e0284056874b031a11cc23f82570ba6287c4c3418d84961e841f588e0815b00ac3db821b00561edc2e5802b07a611cc05686e8814300ac3db80a10e9613bc125847f0f5a261c0c6875684970c1478f877e814300ac3db80a1043700ac0e8c21507a5028601587b707a611cc05080ad8646094c1cd40a180561edc1e98473161a02b4050821b0c9e407a056c21d11d6004422140a18b9600ac3db83d308e6141c01587b707a611cc12b819b03a202b405085230496273412889ce8497161458989c1024f104426d40a18056039403580a10496049a056c0ad0f2913be47088dd08b7104416043d389b23c7c2be43d188b607c41048a0a87470f4c31689d6824f1b8c3b1873f024e1db21cdc9b30fb907be499839f1e0d051637583050f7d03e60a280f883d30c0c13c414586060c1c39040f98df20c143ea405989de1b641828788805700ac0f7805880cb14fc402405981f200ac0a281e90736172c24585d70a6601641e8855d00b2122c2e585d70a660f44276854f0a7e172c24585d706060d542998e3d09ee13c413c81ab0b520e8c0328b2b113d0f4640283d10fad0e6e2e5802b03d2122c2eb80f9028a0e6c27a844908fe14cc54944f5828a00ac07c81e90916172c2eb839b0a660bb21d1c4eb07450e6e27680590a9e14cc1cd89f510190e8e646851d1b150e6e0708059074611fc1aa82b9082212bc587839a87471f4420885970b3e15bc2b9829d0676202c3d18ec7162d07a607c8059074613d42a0860703d23bbc163c303119107a60f482c68c0f13d42c184490bd311e410f4583860622c227ac0590b0611fc4a984f5198620522c1c059087a20022aec30311b514fe18188b488930c0c45e40f9805601640a280c3091a1124010801b002a09c41378637024500ae01580f9028914a618286f4805700ac02c852f07c214a42a0853f06060fc229fc303058e0c1c38e452987c214bc2f4852912a61f42294c30512a61bd21cec35503610b1e1aa84110363297c1ce402b83620514163802a89e70c1c393446388c61f4a24ec6110ab9125e53e807312c6331a231c3050ded0c3618190168363016429781b10a8201641f082ed0a5d09d6183871e836301640d8847313a616620d8c0590e9606c40aa87d283630c142ae41af8dfe0c143ed41a19046204c0978808828b06840f781a1028a06bc02c85cb0362122c2eb853300b209d418683031e2222d2186c0590a6609d415884ed039e0c0c17b8bb508fe3afc45e42f7854e0a7c41c427584ea3c444024275856213b40e7827508fe203480487c284eb2ed413a84f7054a13d20d8c30d0bae14cc0d883a305ee07a61818948836314cc1d18e090362166c27b84f503d219844b0430d861a0e8e1d1830311823bbc45a43a3900a3bbc407430d88e606c42a082f7860613cc0aa85a71f2622c20d8c275036214f41d141b189ee402427a41af8342172c24685d70a66051427b834b178505162e5805909da05140d882f70bae14cc0d7830d201207a2186c5cb0bae14cc23142f780b211cc0d7853d08c506c60d085cb00b212342eb8533056206bc42b806709da051426281b0835f06bc58887cc835f06bc0d987de8363402430382f7040606c460b847910610bde21e87c484eb11ac3e141a185ee09d418681a1060e1de43548754834313b418384970eba2bbc0d044978a7e0bb2186c27505ee01641868827100a14a437d430d861a121482583a389ea10dc406430d8dea0f9c381427580b20bdc2c18275061a0c1c3bc870f0a820a9c24e825909e625843bb823109be265a186c05904ea3d341838541061a0a7c80483a306860c943848740861b0bb438a42759e9a2c240cd82b104ea209c37d878f0f9214f41528b7d002628342cf838b09ed09d67a6860d161212143a582750a7a3d7440a42758c1a12145848e0912a2125c26c830d082212bc06c8275105518363818dd10dd5179618383030e09160e02c82f70b0617941f0830706061c741f889528bcb14bc2f285e987e20c1423f86f48bcb1794182846b0fa1179623586f48b070bdc3a5805907c20ac429784ed039e160c153830706063ea45db84110f7a32845d9458380b214bc2c18599a02e0c1423c86f68b0701641f0852f0aba064c78f455d82aa1bda297c52f060e0c0c391452f8df60c143eb44ef860e0c0c36e449789ba3dfc26b42f78356355c02c84ed05ee051482583e0891318fc20b446b86aa10da231c463035e06c4549882e88c7118c54981b30f85118e54987d087a718b451343c387860f4a22dcb7b03fa28221e9ca390c3a28721e1c20303e20824514430d9eba1fe217bcb4f0dd606c438242d183c200745e84275875a367c25485af0b6616dc5a8864905ed06e60a8826c81fb2d444c840ad8b6626bc1e140598372) (ReplayFast.packedGroup 6 0xd9a056c063005600342a280ad024e034c3a585ef08fe063407d88f0831b152c16881bd00a2056c0ae8271020b05d410340fb8aea16f412882a281a700ac05687b7054611fc3a585ee81570034031874b0156122c7ee83d501a6015c08b81bd1431034e5b381950e223ca449b817b1bba35e476a40ab805602b42f780ab00ae034c4388f2907b607bc49982d701f60eb40108a9081f7007c6e040d380ae1b2c64789e7009e1222055c0ad0bde11fc0c64063801a02ac01381bf03a2172c2a68f21077e13fc7f885d706da238c2c285b309be11cc7c184170066006c1158a1904de04141188ee3046a018c1a580d301f6253c4cf8fb90f6903ee661822081a7105c2c2834b01a6094c70289a681a7330c20b85850a4a29dc29c897f128612dc70a40ab81a600ac05582330056034c05581e1133225bc4a589eb08fe03ec52c84d7205e0e7c25786d683c300ac06980ab03c2256c819897c83c302ac0f04233934a23cc66289868157034c0e8876f091a00ac7ce823301562692119c4170466270c4e68419136d08ce119824b0fd63c72125c479137d08ce26287eb13d631b20f0c02b0495034e01581d1001a08cc06981e10056099c12580ab81562682133c0ab137d092e25b84110496135a119c00d16b607420f0c2b31385074600681e10466172c2a684ff0bae074424741e1805607840568545024e103c01580ad1ffe0f4a0f0c02b001a08cc05683d30a8a015c17981e11f0e23c20f0c02b07a6172c0f0854b0842152439682d6846708cc00685cb0a9a3c842eb825786be123a11ac4c5151d08ce01580ad07a61edc23c802b07a63d7405641f988c60c0c13a41af835e0c0c27941a98aea14e44b041a189d20012067c4791ebd0286274856c80b70dbc62f400d801a016c050855d104d028602d80a1001a06840d480cf03b30764224812f058d076640a812f101906a601581448343016c00680a100561234158814504363e746fb80d9098a0684163830308f20bdc60b41a1887a20520a2cf0111c1016e006802b00b601f410d81450a860c0c50f88d6828b02ac41140f9943e208a03ec2bd11a9016e03e80a100b6033e24580e103f2076443f850280b7016c03e800d0436033c06bc47f08f2160c40040cf819e40242a185390341033e2088c75019d016e03e800d0142172c24685d70a66151c6fb8f9d0822016c23c8c85019f20c418187c481673b1445b407d8056003420880a10b9601f424585d70a6632147b8883680fb00ac0068047887a230c1818810801b028407585cb05c6011c0d6854d01f23fc42eb847300fa00344e388db133e16fc4c188cb01662722006c0ab04c625fc4cd86c911ae003443d40ab8a72287a03ec0a1008e06b42a680f90b96175c7f8807d015502ce27282da815702ac4c5812f135102ae23980b3097212dc25d897511921af435f886d01ae104c0678389119610fc21c89ab0156169c214857b0ab208d411940d789ba0cf46f988cb1355033e25b840906da232c2c289ab0af600cc53b40b38b7a26ea03ec0a1008e06b42a680f90b96175c23984110e2614e426b84b710d23f242b988cb134d016e208807d0a72016a03ec1f300b7036c26b4047814200ac0238fdd0916095c02d89c3143e26fa02dc0a1008e122c5868fdd1bee095c015805b130e11fc01589cd0b7a01f44db84331c720f242578f8f139d01f62898f5480b710442cf85cf08fe0a9424f40478056028407582e3028a01f446a89c30d8a1b1c43c899912fa003623b8425016616fc152902f08720b6c317834d01560b5463f825f035200342f386170c02011c7368d4100b60d0c7e4859f01ae17741bb845880fb00ac133807d019e0ace4d2812f130d033e015824b0732033a03ec54b1fb60784159811116ca08ac03e8021056a01c404f8a348733092c20884d7096e3f2c4d042678056092c13381551349099e015824b082203ea125c47f1d790516050802b0ede3fc42998145138626fc4a28878828b02842468f9d0056051421e89a4828b1044050876f0056051423c89a11f96219a0a2c02b01f5033e0aa8866814300ac05083a1043614bc0a283e1019e150c29c81ae819f10446ec81f3035d028605080cf0a9a092a129c5750a7229da125c1c50a0a007c00a8bb883a30d7c55540cf814200ac05680cf0a963f6c23982d103a206240ae800f16ca2ee403e826683a33c7c2a240cf8056151405680cf0732151405681d107e23c7a0e8c54504a6121412540cf8e9600ac06781d087a7230c182876283a31514056839903a1033e0158545015a0e64067439b83261c921ccc19304a71dec4c08a1e824f1d2418288a8819f00ac05680cf09de092c2398f9c819f1fac09340a18142033c10dc54702c7395401085f481f3151c0e28e54819f028407c852f0c0a153458685a30aea058c24380cf0a72094c2c28b3112c21b6a0b1c0f90a5e02842a68b0d091e168c30285750a5e15340cd821b09d20db42c28539175631a41b2876103161ec207cc16300b20f8407c874b061b0fac1f8847f060614a20a2c5e5028903e60b18059031e058c1f080f90562172c067819b042a123c2eb8b1b171214cc36d82a1093903e62e580f908be10c418681ff1f3503e61788059031e03e2186c45f0862125a07ccdc901f10bc6186859882c702840b185cb0a9a0e646dc84e91ede))) (q (q (ReplayFast.packedGroup 6 0x380c0398d668413080c68581a71f2e08244b5826b041508261018d0b034e3e5c104800f041f09ac5d8820b8f7e0bf43e042099a16078c0f3806f00ee3294290841f06762ad2101c1e303ce004c0378077194a148420f81b58042025a0d2cbf7034a300c4b581b50afd069e68581a7005a083c1098c1903c6079c03780770a42107c55a41a78432069c105820318320d1c60883ed182a0dcc00a8208834f004c7cb8bb504222f2c0d38bcd176a003c1388abb07da2f1c2c982ff1091086651e8cdb06762912104c21914a2083c1048c0b1d1e2efa10cc013177e080c10c8c0a851f01ac0a0cf7b02810a26006890905fa0bfc45a8043100909f600682ff105909d606082dc84cf0c644de425789220eda123c0571c5e0eb44f4856b0b6608fc6d782471da508d609a82410469094e09b812a84a30bf43e8424d837a013a0afc24d051e057a126cf2d1c41092e0e28f8280cf019c0e5865e80cf072c4298f490d2a0a24033870b10a604d41264247926634b4252406780ce072c2a68a82846b0c7c7524233854e2bca025c04b1ff22cda0d0c2410341088625f80ee83bb003439882ff0ded00162c2829919060012068c0d10157077405540b3816618220ffc2fd0e5507e639280830e5507be29e853911b9079629c88bc83c31c9c0c988d683bb0e541c18c2683b728bc31941d9892213120e8c05307ad06de4a384a483333b446d2846f0a61065e2ba85c11db60b9428a40c5818a26c4123418d8b8e3fd20b6c64708cd058e2ff8f2482b711342298b60828b2acc511839506f628820a0c71705fe1bb2093c877053e207a08bc7d305fa1f92082cbe5089e2cfa081c01102b903ee2368469086632d2070c02100362a0206fc00d0599036e2d48b2b03b5035e2a18c1281a7140413840c380e6397a059c4650b7102b611f826e815729041bd8a42805700ac3e282a5102901f61cb837d148101660ae810502b5011e1038073008d0126629831c808f026c15b403590e23ca2015c2a7150900a66c98d0d04d9008e011829f1105008e3e582a5105100360818047001a058c01a800d005617442eb848b009100360158047001a008c01a854700b202ec014406587fa132a02cc0470a8e00d4024c52f07c2116c0d7402b808e00ac006804700b201f40248035004602ac03280ac815702ac006804700b2172c17a81cb1ec902ae00680350042231a02cc059009200340238023006a175405580ad051a0adc6aa8a7100e217b2056c00d008e008c0e58880815713ec4408065851a0adc0cc827c80c709bc31b827080b30034023803500b2072c5544059808e172c024800d004600d427c84fb06da231c00a88eb02da3a741ae80590baa02ec0914059882e037c38388c70332043c02c80630786348415b863700ee2de413784cd0b36054425383a301b2036c2b882d880c7035c0328477101d01660cc81890e0e231c02c8a2d056e18dc03b826f099a054425383a30606131a02cc06303b20a8c02c85750ffd018e41187f510ca209a02cc1d905463fec3fc4049808e172c02485f504ae3fd2024c0350a5e0f840fc8f87035d00c629986b28047011c011802b81560032011c059001a011c01a80230ba203840ff8c0f0053265416580e106ce122c0078a6d01620172011c5cb001a00d4023802b0046175c01480311d3a0cac024800f14e23b3a024c0ad0056008c1b68a9a806300340238059015a008c0158049082e00c4007801300bb194c54040318062048a024cc0f003a13a459a40318e2217b2014cdfd0a321e8a011c5cb006a00a4165805d05f200a42e580350596003402e8e9d0656011c1b68059006200ac05684170222042c0e5802300920adc315405d9bfa0ccc18d4029806a172c015800d008e00a40ff8ee08053017400c800d006a011c02c802b00c6037c2e585030ca616d40148a611a1a1e8a031cdfd03ca0a2c3d1405d80b2042c088802b001a011c0e580228063065408780b303ca3a6a015c5cb001a00d40238059003e00ac2eb84fb002a048c32e8dd28057003401a804700b2018c2e5803105960084463801b002a3a743dc826f1bc600aa018c03500b2007c0598031002a046a018c03500b202cc006804700c6044400d8d6d001a011c01a80c30057007c1a580eb049e00ac17181cb006201741e88303067a1e7c684879a80bb1e2c662878c806328dc4ea89690282068c0db86270bd617c42fc81d300ba00c2061c02107d102ce0ca810f03ca2262056c00d006a011c1ae81cb00aa2aa413883db051a3552031c0630186091a055c1cb1f31016601a852f00b20f84186803507c214bc208874b03f20bc463a407d83961412033c1cb1f05018e2d99010808f00d4015804700fa0e8403380b308fe00ac1d085d10916175c29981450e2601f2023c02b006a011c03e403580c600d40d6800d00c600d40558027037e17442a68f21077e3d942eb834b08e6121c00f8a7b00360ab450c80ad02ba36cc80640ad8b0a066c05685a30c0a15d429c8bab160e2f3c7c88b30815b02b414884dc815b1d1c20884b5087e1d42055c00d006a06fc2a68f82806b02ac0068063015a03842458fdd006a045c5b381970332034c1e48fcd1ee632b42008079074e3a2469881dd02a224b418a826c81a70a5c5aa40359fba122c5b381950e2224dc6ee817b033a35e401a8271003a) (ReplayFast.packedGroup 6 0x1caa016c02d0e561044391402d8e3e16fc395802d0e4a050c7d48f1b0e4d00b6395802f04f200b40418726805f1cac38f85bf004a15cc2718c7b0aae12bc3a988ac805b00b438f85bf0e463ea42ef856f083635d417d8720805b0524012c0250e4a1c74016871b06ae1cac206853d07e2054c0d886ec804b0fc4016871b0e560094017812d12ba1c12017c0250dda1c8c176872a804b1cac0128543005e1bb2012c72b005a1c6c0b585390e4e050c391802502ca38520b5c7050e3a00b438d872b152e1b72016c16b07e21c7401687250e461cac82282b90ade15cc25784b304f21854390402d8e3a1cac0b888530e0a00b43908e75069617d46a787270a6615342ba8ee90dd905c613c817100ce1c140958719046e1cac2b9871d12020d2c2ac85f51d9105c639586dd07d61c8a0b5c71d0e3e04bc3914165895e12cc6ea872082a713b438e872b0e460ee4207835703f21c9c2a58361082e14f462641498e461c6c205872b02821c7c80b8c7482871cac391871f1ff615bc2b9816304f105060a087210e4612cc78e8727090e3f6c03e4141890e3e72096c12d005f14e429e802e825b10340f98727004e1c941a98e3b04f213ac3918597159e1952081c30710e902e60068fe10172029c18087228173029c02180b905fe1bea05cc301014f003405380b91fc2224c18380430fd102e6053800d0172064c1828307016a0a142398f1f01ff1fb4021889a8173029c23d81931eb902de00683070fc502d644780430fc9029e053800d0e6a02d439884b70b7e02dc39d873d1e3a177c39c856f09d63c4c6558d74816f003405380b50e6216fc39a84b718f61cf205ac4870509022e2df84b7084a11d47ae862f18ea177c2f1816501160f94143901908ad029e00680a70e6e1cbc39a847f0e7a104475b845b1e3e1b7c39c818911be3e62053c00d0e5e1cd423f80a592a61cf2042c4f709e206ac6f84081911e12f4448407f83ba010c38f407d801a0502007c00f0205011e0dd807d184e0e14521404583fe1cf2012c0250e3100be39280270e4d00b62198d9f095e36bc0928723075a0c3c38c8137149e1b7426d840902920f5a012c0250e463bc438f402587e2009438d872b0e461c7478f8953149e1c940178067005a1c140228720804b1c8c38e83f100490116395871d0e46293c152804704be010402240478e46109c0d58f93201214e43928f9903c10116213818902ba0564054812508761344426402d949e064c012871b008a135c2578533086600b46cf839b04f23b04395404588221caa017c0250e362a4c39280670e0a4024395402d80ce1c142198d9f04f2092c7c182370dda06ac14f8258804b0d448178a591f5639d4211839f095e12943904019801a242a003c07f034a2f5c003814303e2004c5dd40079542005c03f8b23034a2f5c38482cf148a001c07f80251ada2dc401d80a5005a00bc6018d030bee17e467185eb016e006400d8bbb1846068c1a78dea805f05dc04d819c805b2c8c5b880a515c2380c3094007805a005c03f81a5005e050c59180ff000d00be00b82e1005a1c240d287e1145a071c1584007802e0b7415d813f005a1c24167807f034a1f845eb8b23004a05dc071802f180609dc68185f70bf217c43018ce3016a02e4003842b014a074c0ea8b7105d6054c5708d15008a093c5fb82950a1e30f2017c70903120a743f08342804b1b0c08f86ee802f1c2403f81a5004a1f845eb8011148a00bc084808101aa300c0238016805f1c2401287e100fe004452281a51726040400b80bd0dde1dac01786c2802f01fc38480250fc2005c0088a44802f01fc0d28709004a1f845eb8017180602043b540178e1200943f0829d06b601fc38480250fc2005c57080c3056204e41278dff1a29020604282770212358c5a4898d16e1011e05e8046805f030c0714025834a04b400883070e1201fc0d28143067a002c0b88109017a0cf40b88f2f004a06546aa4025867a05c404d802503e207f45128a05003200bc04089e0804b0cf40b8809b05fe0c1c5f48a3316d62d040438025007605ac3108cf1005e08345f5408182d600ec17f8307050607f453989f914ce0f94053808119c905c65c181fd142d050e5eb81fd148904b60088a2c823b004c516407f86621c240b881a70b9a04740c68d3d00fe21d481080110b0e08241498ed080ff173408e818d1a7a05c40d383310e9a069410781f70aea15dc2bc8573035e07a407584991da23574101800f0486365c19c82a115b6161c0c38b6f182e2e245a2807f028604b208ec1a7002205c40d38209023a069c0b88213034a08440fb42138e9a0a6c2c3828084230c0c10785750ade069c198874d05fe0a9c44b8ec7002635744228bb48413069c2e681a51f8208240fb81e90ae6083e786885e83ef2fac0f881f6841305c40d3811d90ea04742c38293041107de5e681f7051a39820b8c1a70b9a05c40bc833704130a3410441f797d607dc60d4209801e004c1348bb10407082c181827c834f0cc40d281a705260a6c1468a2d10ea080c0ca8209041604ac7688569039e16d45d8815306410826028826c8407069c0d2828d145a21d41498123003a005c10741a7866e161c0bc8121051d069666d8d0b034e3e5c1018209059e0c4c3f08bbb12d609ac3e083010dd606944878a450f0e003c00881e305be)) (q (ReplayFast.packedGroup 6 0xb401f803900a22bec01e8ad10482170c1338add026200a46688011009a01742458af90bba2bfc1fc858515ee3f74267814280bb004406c8237064e1a7a016c011001a01742e683b0805300b40148011076201446cc405d80ba0ed2056c039007a2b6456a85dd15950176713855f10c500b602880291b32014401c803f0b8600f4568831915ba04c41208011009900a6014802c809b00e401f803d15a23ac42658aff0097177457d402d80a2170c01f80390022053c55b803d15a20c6419e8adc8053004402883b5003a04a2008c051002204d46df823502b202ec43881350b8600ec01e8039154a08f4014885102b23ab409a90350ab500a609a81591b7e0ea4014817b1aee01e400f804c805304d40ac8ef91b7d00464a0801100a2012c0998029007e00e401e83ad1c5e091c1eb8ad116d21b2a014c011005a0144014402d807600f435582bf04f100a60af8067009604cc014803f007200f40168ae30ae63604369402d807e00f46d4802c809700ec01c803d0b862a941d68167199e2abc55385dd0bb6012c2b9802c80972534355401180a200ec01c803d04a600445528ccf154e00b46c382188023094c028803f007200f4099805d15a2364c56e8011041a361c016c3250d59004601f825300ba014401c8133007a2b446c98add067a2adc6b18011009600b202ece7b005a083a025c4a1007200fc01e805115a208fc19f8b0102662cdc025886f1f7a3e2c57b89dd07160084572402d802201440168249015a08fc009802101e2122c104402d802235bc580805100de03f40788565047600b402c897701bd00b65808d6f0476031c06f401180a2004403780710f7a00b42d984a501fa1594078402d80221ef4038806f00a2039425280fd01e20ecc0db8d63003a007c0fb805d055a067c7c09013005906de02880f1076601c4037804b039606f40cf8f81117600b62a7802c833f0c2c00681e281e309bc136801d00b103960288133005200fc01c84a315ba2bec06480f101ca03f605d886e81e300fc01c8a9d08a60da457640c9864a1a9a008c051026600a406480110b6616dc25182ef0ace0f041318039007e00f45688211007200fc56e81ff1f0a17547378107116611d457c401180a204cc00880bb01e203f42b48567047e0ebc43740fd807200f4275826301fa09bc13689f709362b646fc8511157d03f62758263007e00e411f856510de12942008d7304222b12078c03f007200f41e080f115a215840db40f1875e059c64c826c802304cc02880fd033e0574008801d007600fc01c80ad00f20ebc54e84a5156e277425780f1061e198a064c051137210c438382590266097c21880c9088e0084025425f833e03240ae425982b20e940bd855284a700ec01e8da1005d092e34f824385fa054a11bc03f1b0e1abc71986b484330c94352408980761ac436680890d81083e09a820e842705f423785c908e20ec403a8e8084230034641420f841a00ec01e8d871b421ab2106c03f007a1adc6d486b4841300e401e89d915a60e3c566420381020092016c263007200f40168203157e2b0c2c68509159100b613181ff007200f456b858d0059080e01c850b0a1a2bd42b1849a83ff00fc01c8afd158907f6006866c83f322e4021880883ef237c440418b803a08ba040c3010101040e3f1854b12190206182800d01021e64081818b01fe054c208848509b90206081800d0f9e03ac05385330a96153407f8897112a13840068edb1e3a13c419284af06960d54444888d1d3e3fac040410383da0034075810283e3015c24489e683d3027c24441e180de34620eec47d13e504ee219813a83ab0db432b40ab85ca02aa0e9c2e705d230a40fd8be4828b0b540a241cd93f229bc2298a5a838f003448241bb82e20c1c17f873c836328540fe8b80835f0a943e441a9802a004422241998b8e06620d3c2fd014d068e15383ee82db0094021812c82d312142418288825b064c050c171025a028437e86fb136a0f9c37a412d825a1bd405086fd02e20f9c37d412d801a1b643778171064e170437d83eb1eaa11cc7ce86f8814302842ea812c814304b423981a70dea05b40d4806702d21c046c48d4f0696007473a86f9034602820b4c16d0352019c375812d08e6069c37a855102561bc40b485f5069633bc48041a98db205c4096847307d61bea0b6c6f3034e1bd41a886fb02e236ec81586f902da12bc252839f0ca905b637d89fd1fae04b60b8816d025a1bda0b6c6fb034e1bd423f818d0822172426b84af09661be4219816c834f04b480186f6825b05c422586fb1f0e10b47fd86ff025a1c02031c06302b9068e6e0825282e303040b887de818300343f681a30182209c17081ab018a203423f81cd08d620a20d1c3010e05064e0068874830f00347f04171801a3c32001c581000505ae7e88ed081b70c9406d4165864e24aa0a9c8db02ca235c0a9800d11260c040a18fdb0e46009c239848d029223520b2c8db001a3994449415391b6054c46b81a91069054e0a988d511b6050c0b2814908e63f6a0b2c1430a961dbc05c415382a613ac2a38db882a7236c13c800d0e1905264a982888287050400687e905fa1f5a0a0c00d05fe0c0c44940d7854e035a017c00d028200bc3fa41418086227c17e88ee825b15bc0b1402f85fe23ba016cac7160d0096012802d0282) (ReplayFast.packedGroup 6 0x47600380c081fb001c40c40f1800e1f52001c4eb000615a47cb8b8a81cb001c0b840d98af6036206fc9cb0ae6273206cc575139d034e29a894480c301840a940cd8042374a064c0070325031e226860a817702cc045807f80fe1892057c1790da902b6350833b067a2e1a053c1950e223b640ce8049065a0c72045c0a70086022c46240a7800e204a045c00d05fa246203fc51b16850006000901880fb0004045406980020cba014c40f1f9200a42b781ab02d501962da827480c31044457405d8b9a0182003c2ff00ba0034497806500d2031402e81ed001a01f403f848b122211fc00b8ccd05c212fc47a81c9064a0ac4003876a80ff0174006891d00ca01a4062805d001a04bc488407d80ca01a4062805d03da0034488893508fe3bbc48e848b002e0b840d5846a80d307b402e800d03750196181805d001a226a02ec0ad001a0c0c02e8065091a03140c68141112e3e1c447842f06be1102032c3070176104405680a70a8e017418181ed001a01f439c8a5303361b7c7c3818f00fe121c03481a9082e079c0d8405d860602b40068065014e02ec2a38411015e0c1c39c84d71f0e12bc259807f00ba172432040af82d20322032c0ad0a860034063806508e60634057847f125615d44b08a95108502be056806508e606342a1800d051202bc48640658606150c032800d01ae0bb447d40c78606150c0068141111a11fc03281a3111502b62a1800d060602b40638065019a035c47d40cd815a150c38940c781760c1c208800d1d9a1cda056c303001a02b40ee80bb090a009403f80c7019311fc39740c7819a097205dc00d060e1cd2056c303015a02ec06281528177150c17640ad8a860bb41818543001a054c4948289010b0d540424065801a02b403280c70e2602ea063c00d018a332c0a983eb0f3101960568065018a0bb40a94065801a019405dc149125101960068065122e04bc4854065882200340328c75120902b600680ad14f212340348153111e06347c38896815b07b400680ad091606340d280bb1516005c158811d05c102ee0a98897015f10442ba82a70b3902b610d800d015a223c48c8a8b0aea258441f40ad801a02b41448f87121902b6056800d025e24aa056c00d1f0e054c545857512c2210a055c5431bb102265e482d5165d018e25984bd1229017617f800d00ba24841818891060e018c49380c5123e0194483405d801a0bfc1818891060e018c02e818d018a122c48f8907025e244a02ec2ff001a0c0c448805d0112072442089270a762512044c2ff001a0c0c4488caf11da0c9476d892680cb10442a1847f0739018e006898480bb003417f892280a300343f3404d801a2242025c8d3007f00344aa403d801a410201dc2a511fd00e62a78204806f026c693402d8b0a34f414d81a10c7500a620786531b120d2c29986551422165a008c1bf0b1d0006008800100520034343402980020044014868500860bfc33e40298022000400682fd0d0d000601c803d1b1a00040218699001a0bf43514001800200a4016818f0d0100b6014802d054a05c2016c00d005219fc1938342805300e401e829f04b50006000803b000200a2008c02d002200dc144800d0d3e0bf40a98301018a199201bcd950d8100b600880011b061a34339402985fa07f2008c02d1b0600b40088001007e00e401480370ce20f1433d403b8cd6010c334800d05fe19b2016c0110002094c01b85910d621b1c33a803b007e00e41e3814b06960d5c0548dc5051100a6000803b007a368433740118022000436740118002004433c8d830d99004601f803d1b5100060068011000200a400680110d1a092a014c69d05fa1a4a008c01105923222000c0110c8a00340088001025604dc12580290d16361c3474029807200f46c686a305fa1a62008c001007600f40088da10d11004601c803d002236343564011802200ec01e831080230c9c00683250d35000602580110002014401685c3005200fc01c8afb027a324420e8ab715ee134c129404b809600b402883d71c460084069404b80220004028802d1e76170a016c001002200b403b807507fe0cd4025402d805200040088051005a01341a28039007a05fc56580630cbe388402e813c80c700f401c834502fa2a6456a846f0426126c22980c880bb06f4061404d80a20d14000804d1a1e09b2026c051005202b2016c001002238440168d93009704f40148051007600e47a9402d805200047088051007600e40168ccf1ea601b4028817502ba007c0f8402d80220ec2014c05110d60044000805100ca04f42e1400180220144014802d00960194000404b805a00ec01c803d00ea04c45528241076d00060288011005200b401d8039007a00045528aad047a059c557800d066e177455340018052000418c8e21001a1b52000c029000201bc79c865f004207c2000c051002200a401680670096279c5a980af003e0054031865f0d2a04a402c8cbb001a00e4000804d09163f746418039028a20ec0ed80ab0d21013601c8001147e17540268b0515e20e144f1404d898e03643f5853d05aa2af2025c02d07961b9c0f4801d0d2900b601f8039007a0f5c56885c30a3e08f4133858915ba2bfc264804a805300340288039007e00b401e8ad10482170c1338add0262004401484af099602241fb820d15ee103c19386a28053)))) (q (q (ReplayFast.packedGroup 6 0xaa058c0bd0162243a054c80f08ee0a22051c1890086001c06280291542046c05480bd0232203c0b38288805f00bc09a802f0312010c00380cb027e04b2017c043000e00a401781a3005e010c014800701462cf408a8ccd05ba16dc175817f0fe20ca42f184af02a105fe0148d09005d045601780a300522ccc0218007019604b405e81150e22005c7568b4b018a010c25b847f100100be05180291666010c00380cb025a031440787e9051200bc08a8477002d00be2e08029199a0b742db82c3005e2d2c0d4815182fe000a051c0a30086001c065812d031204d409fc4731542048209ac1890086001c065812d018a00a4550811b015202f408c880f0c5e0a2208cc0431a121eea06ac18f0f15028e02180070052035409f80a30086001c065812d00521b0c17485f3023228ac08a87110e120b8416e8ead0b6e386c0d381a9026a00846558bd306f2187a09fc0a30086001c065812d018a00a409f85f30086001c065812d018a04fc3888ead1c36113c400847f101d04fe3f287e908ea1f8a051c043000e032c09680bd121e028c23980b08147010c0038029014603560d187e8814700a40218007019604b405e80d50146199c2db813f059e1b0c17485f3023228ac0dd8151026e07640d48bd88377184c56041a39a121f9206ac0c503462c7a065caa1005203ac06a80ef01e6066c065848e836f010c0f1419f897a067a0d8c37506f229120d5c709066106a602184bd0966203a09bc13700060ff47568972834f35b4797811a834b148c32c863480531c2400680430051068e17481a2827704ec55c41a3800e003402182cf016a1fa435c87e283432454732899e833f12cc3b04199815a0dd43b5419798b231b41c18a6881b7036c278419581821e520c9c07319a904c60988e131ae905fe0928d0682570e7c7838130815704c40558da7025503867f980e082f70d5413941298252000a0a2c17b028905f6531849314d105be19e8c2882db3b74470416b825205ba097cc49189e124c5ba412b825604bc03c416788ee18ba0afc12700a1056e53a8a65140d05660ac8b9f174a0e1450a415982b20dfc1be8a1a82b3284c1cb8ba2829f1d342e6841e829b0bf446e414b8182110a0a4c0c100a105060988140828b1244265413d892204f2001c4a7000505062548002826f12ac0014135895a000a099c3a9000504c61d68002825f1304001412b8986000a094c1350005049e2198002802f010c00b40118102004208ec00d034901160068044807b0bf401e4105800e33ea07ec007061103c624a8360808b020402240df8a6a065a03ec7e300fa1fa2063c0c701e2037c5ac40f18a12056a063c0c716b2113c63140e588ea31d206fc105089e142c63040d9837a0e9c02f40d796e630fc2498c3081a7036406f40c18862000a055c1f50005028602a83d680cf0aac11f81bd04d501462528002809b22dc021880680970bf439b404197fe0d045c6403f800e04b418087e880770cc405d88b31cde11842588be68053001c3f04011834e0092001c0030052004445f800d11223edc0a9401180520044466803b035a03c201dc029040500460088051002200a40264011807e00a4008803b025601044198279058a2272020c03f007600440958043000e1f1c3f982c5103900ee008803f064e0104021803b068625640c488de80830c9c2e08e130052234c01f883301a6233c19385c11fe608c42f18233098e00f47ee87d4807f00fc0218029008222744698153055e399445f88cf1fba00f2020c2e30082012c03385b51b1615bc798406784820c6c47385cd053625ea025c03f008600a402088a511a609e42b9900e808300a401f804311a60c9c2e08043037a19441328278807f0394003853d008200fc04288028083004419382e3005219dc4dc84c7018a032c55080e70442188a01fc02901e100f6003830102d900a617e800d0052241c01e8f37123d00a600680070fce00a40088ccb0ede244c48f89231f0e00fa01ec029002200f424687070b5e003400382fd0bae1f9c2a68920807b0bf40068921124e241c01480eb002200f4420806711f2247c03e8913035a035c3f3403d920e03ac48f807d122606b405587e680530b3c040803c8023000c02580290022000c00680070102010417e88ed0fce1ccc77889131fba06b44918217124101060018081000e00340148011113a22443ea80251de20102014c00302a60bf4006891e8023000c00882430052004417e80c080530044001802911a6028401285e9008322fc7ee8e65119d00a617e801181fa003448f80070fce00444928927000602043998029124210b44898fdd042e248a014c1ad085a244a008c0031122249c00387e701021ccc0208921002215340d688411a9e244c014807d11f20d644834041800e1f9c0208eab12461dbc79b8906808306ac16a81b3029a2104020812881fb0034001879d05fa1e9a060c00301e1028604080038086000c050847f000e205a050c0a1025d000e0508043023a010c001800712a60302001c003008603f2050c0c5001a010c00387e70602028201dc03b024d04be021811d800e200a001c00300860472001c003001a001c02187e70b820c9c2f0856f0ae615d440e81991035000e0068043000e03043f385c1064e39942f0881b0ade15cc2a3800310390146021800700a1) (q (ReplayFast.packedGroup 6 0xc045841f07e6068426e812d025100063618c5f17ca2d5c6088b2902e60a0c0468000826315342eb85ad1b7104b62cd8381028d04a66148c25185e2fcc2aa859a824304841c9837b1859048661d837d185102ee19880ba81b7001c06d411785fa2322069c58506e60e1c0698c62822b11dc23c8288818f3d640638c2706ea3082063c38706f6307a05dc0bb08c222cc0638be6807703a401d4107810201140128411030d0396737847f020d036e0b884110285033e0cb80cf14ba0dec53740cf872a31f2065c2fd122902d60cc80408157107c280838c80fb041c1aa879280c712cc4cc403180321eba013c4dd05fa3a5a001c07d0006032c018806305fa02ac05e801303ca009a055c0131fb63f7423988b118ea0a2203ec06305fa00c406580130e961dbc03e808b1ffe054a03ec06305fa004c0a98063064e004c17e80cb006200343b7848d0e9601f463a8c331192173469e857518e101f63a58479019d018e01880030196018c055807d017902ae006800300c60b04488407d801a3f6c7ee8473120a05541444067927238ac49a4063819612340068031032a1dbc06f874b03b2018c01880cb18da31641c1803314d100c600981430026000c06a874b1ffe00b6003800d022d009e00180cb002607cc45e874b091a037c464836518ae11e40a940038062004c01383270196003401685c9040a122c0a1847f09ae0aa461984af024e000c028833108ce0c5c28b402d8062001c00982fd004e1f4c23b8c750285009e01882fd002600b40338103001a032c009803105fa0c9c01385c90916054c23f84d7055230cc25781270b9a0dac2334067805a032c01882fd0026009c0f7815308fe254c0f988dc805b032c01882fd001a10d40098327004e06b42a68153129231d4464808b0aea14e44a28c77186e00b4418402780263f6c7ee854b08e6054c63a88c912a6230c0138b4d10623da413c4031802600340658031000e1f3c0338fdd035a036a033c0310026054c006800701ca02d2018c03100ce00a421a8007001a01f2033c03100ce02ac23b800d022a055408cc953125104562df854b08ee0b4a055c031001a019c23b80ab0a9a045422583650aea14e42fd40ab88ee0034055821f125104560aa892a8063019c065800d00620454160808b1fb611cc08c8953122d0466013883f1f9215bc2b981631235045603380cb00263f7410281ad0a66003405581f3020102ae04183e7125500c6003800d00261f94102814308fe00c2033c00702e200340658115123a3f7410281ad125e24e4299893508fe27c41de83551c76240c424893b1cea019c055411588ee00340aa892e8207238477788c881ab001c00680d4817b001c00680bc820300340a6893081f3004c0a140cb802600a401280c9001a0114065804b0022152c17e80830e7103ce2ea801180260042065c01301960322025c00d009503be1a3820506d9034e06983550a4901be03a807100ee0fdc03740df8e960db206dc8951136020c44b40cf91920b0404540198032033c14440d584a21f8a05ec90d05fa07e2026ceb31179010e02182fd117a399445c404392222434535890a8033001c02681c7009a006400687e28033013405e8019008606b4065c54d0021013605e82fd0602004c02687d1116206b401240c5930e25d40b881ad0eb9030e17e890d04f623da05ec013016f00340038081109e02dc488872f040a14cc50f8102816f001c01e82fd091622f43e88fdb01be22e2051c127014502c61aa8cc2815302043a340a3895e12cc09440858b7a16fc045403982b602141be8038810b297452b8493140101be67a814880cb401c20b404787e6095a01fc371072e0e241be8a4a807305f4501402f88221fea014c0130101005e68489a4802700340218007002600bc09682050a6605c400b80291042151c07c40298086001c00b80130e960a24017812d040a14cc0424017805206240098043000e00bc096848b0e962a840918017017a11fc06a4029800e010c009802f025a05c410285330e9600fc208847f0052151c0f98808805300fc23f80070086004c3a5802f025a05c42088029040a14cc3f183e310161c243f785c10072201c7aa80db0262060201fc0070086004c017812d091605c438483310052005c5c989b10b9210442738c32805f010c075803f00261d2c01784810e120cc40148aa1008e019407981891ac63724093832300050196075810901c6001c0b8852308222e440808a42808f2a840758709066200a44128a7f01dd00be18080b6802706ac0378523005e2a84014806f00ea0dbc02380130baa0912009c01301d2004c0bb807500e600bc1b68aa100ca03140038029008605c429180c30b16011c589854f09f6243c170810b023202a400b402f805e0194062801317f6001c0148043154201bc03a818502ee148c06180b1019604541b48361014606a40c840a380ea028a08ac0290081032e2e3854711b102c6009806f02ee0614032802f018a2fec1a585f50086030c03a8007030221f40d480a38282000c4af8a4c80df03a4009406581ce004a017c043002600ae0f1807301d1004e0038043019604b40178013023a078c0f38077053201941b485d51e25004e0218007019604b40178f97014600a423981b700de01cc0c9828b016206745ca8b8516660484227801304d6) (ReplayFast.packedGroup 6 0x4c02d840109aa3c0c0a9405b8812034400a80c680870014142844b001a102400081311fb6004c0218107014e012426a805b080a100461e80d11852144410e8bd680b7004c002800d000210240248fdb02620a142258107014e0dac0e080d0809300140098107001a10247ed85cd03f60dac4ab86d5009200cc04b404980422922021c0050e96010c00680130bb1010e208868305110016006800102623f6c0098005006e010c0a98fe5018a016c0248eda80b70e1c0514049867a0bf45d080df0161010e01b8409082200ec1b28479096e012402d833d0085016e2e6805d00b501265d08b2d1751010e0638b2d09a9001600681311fb6004c00280c5006f02dc17e892b082224e2002c013026200047ed800d0696028c1b68ba102de00340008013020e00544c94001801a010c1a580370e22000420b807100a61222000c043006e00040988fdb0006001478c8cad0756034a002c0050002010c033853302623f6c0098061009240e2033c35108160a22024c3550185010e01b871110e2173403b81311fb6004c0218049081202542058411010e019c1fd8403080224cc5d38c9b004207ac30d4067806e1c4400980491fb604c4000809508161044043840900861734033858507fe09845a3406780ce0ff40e8408780c20bf44814067880e2e9c1b08015026612cc0674049808606240988fdb0026137404a4043806e21c40008131002600142998fdb011a023c0538095000611fc69a83f3017a057c20a833b064e167c0334001801a021c01b85cd008600043a5800502623f6c00988710e2201247dd814b023e0d2c0ec821d011e1b0c2268e1a809321c405f87108087010c02480888087003404380370b9a00047ed80df0e9604c4009837f06f2000c0478d3506ca02cc02189388113003404380010e9604c47ed8013011227e41bd83750006023c69a844d13f502260068087006e17340008fdb01be1d2c09880130112000c69a80a9011e00ec02181b0815311440e64089801a00dc2e6801300023f6c06f874b0262102406280d1127210440b240019fb61d2c0988013000202241c3800d014702a404740899fb6037c01b807701120b8c2e6808703d61862044c03700060fe469a8fdb01be1d2c009800d0b9a021c04480b3185e022c2ba803a81130034000874b03da010c48e80ff08f23f92021c33b000a14cc2cf40019fb6037c01b800d0b9a30a400080031a6a0fe462f85dd18c500060028fdb01be003401b80870b9a30a400980810e960f743888871017e047c0a58225043a07640004037800a3f6c02180df0e9602bc00680370262004c7948ead0006022462f8195097a03740b084110195022604380df0e960dfc1b980c5011e02dc0e681130446052c25e8088810f1d2c3a14043815e003401b8fdb03da004c0218f290006021c1b1837f0176043408481b513da289416a8153016e104407f832701462912043cf29010e02dc1b580bb021a04240da8b2905aa2f12043cf29010e0dac05d810d021206d45948bc505aa054c1938c290147334c07683310e9a028c2d040879e520dac07580bb021a042452d81b51652021c0828bc50bfa0b5431480fc817717242368469028a049a021cf290086004c7ed8131001a02bc3a1836f000603145ab81d31fb604c40068043000602bc1b780ba818b0dcc1b2808e81773ab4058891d125e0d9425b8c5e816310441448915016224a2021c0af001a001429981311fb6004c04581010162010a05bc15308222392057c00d006e04c47ed80131e52000c1c380a7015311e404a40a7870e03ac0f6808f0e960254208847f016e031204ac1531fca0bf44948f231255023e045803b1e460142046c4770085014648b82fd118500ee08b891c806f003401b8f29000633040cd8fdb0e9604c402881eb007604240474051870e05a402887790eea3c8c3b94051882211fc3ae403b8076004c3618081150e011201bcfdb00260dbc794803719820854028817902ee00340f586c301021cc439e821f0e6901466608fdb040e3e2c04b800d03d600841134049802a2e3a01bcf29006e066a01dc74d1abd00de00180130efa02a2002c00510e23ca40028871050a3f6c0ea836f002a0952002c0490bae16bc58682851fb600140ea8b150a46352404e8f29013601dc1fc81eb007500162eb8049161a16c400280370b5e0a140988fdb012a044c221808d022a01440ec84bd18722a8c63c40518bae16bc586828502623f6c04d800300a204843c98461148e14dc630405199562cb4028408d80922c342eb85b1000a00dc2d782851fb6022c45981a1011a026c001836d0241026e2918d49083e0fcc028408d850a2c3402488b30bae16ec7aa4049961a175c2d88005006e3f6c18e831b02ea320c78a80331f1500de198874d0b9a38d405780490372029a002c5d70b5a2c34002803706621d342e68e350c1e168201bc0050022175c2d88b0d050a3f6c046831b063a320c5fd817501ea08a411c8036800b00442eb85ad161a3f6c1c88005006608b2046cb0d050a3f6c046864f0472026c6928ead01d20dbc05d408d961a0a14046874301ea0042046c0130022175c2d685af161a06240988fdb045e08a404a8349022603bc75484430ad204a4090808d1942000a094c79300fa118429b8638811b175c2d68569161a0a147ed81210166))) (q (q (ReplayFast.packedGroup 6 0xfc06d8011026e16cc705814120350046001803f0b8e004400d802104ae3944117826f09d61ca2008c03906fe0e5c62a8c6509262dda007c00501d201cc0f5400b81e60002003c023000a00040888010800b001c00281c5000a3e64003854d0ffa03da002c0010016003c2458005002e004c028801306aa023a00bc00500160004007848b010a004c23980170066054a00bc00108e612dc00b836508a9005e00084731dde087c4e64005800a0a24000800f0916004c239884f043e0132007c013005200940008473000a0bf439b80a50e5d0016000848d0052004c3a5800b000e041c02280030a4607846a480050182052403783cd088e07ac00e80aa800b067c002400b805a004c00584170006102c20880868017003c0058001091a005c01a8a9e802f000424680158026041c001400f801600b4003800f0812104400b84090a96009c01080150122007c00c81df175d009e2048fac8033152c5a9822e802f152c000805713ce24cc1cf802101e2033400f89ff009e17140c480591db2049424581331afe40044ba400f8016001c016800108e6003c02b8b9d055a07c400f815d03121372007c00303c2002c003854b0002070c00b848b006a003c46f822e802f000c0f081c30a46001c2a5802d000211cc649848f002e01e41fc845d0b660aa404d4017813202740c5811a801700b4003854b0026002c00b8019004e05b40188355008600042398013198600ea013c0070a9600b400c8001004e0044245805e804f004c01383df031e0bf43d44027800211cc26e4019807a000200bc001002610440b68017091a041a00bc4110062010c0098017107221b47758796802f0d540008473002610e421b842503660582005c02d004e012c00587930032104400b4019800e000c02980070a96009c0258003192607842c488e900ca0fcc070805507b1002e12780270096001c2a583310002011c246819b00c2000c2918c931a92018c02088e9003214f403283f300de012409c80d70c62002a032c50111a2107a031c053000d0186000848d0026041a023c24f005a018420484110062011c09580a0808f011c0204061849e012c01680070006014c020801900bf0004239801312a6135c25b884e80a7171c2a583bb049a107a025c0070a9600042458010804f093c003802d00022cec0208047000600640138053091600a4025405383c22cec2c4814f0a96324c22e85270b660c7409280531a22018c48b903b1345009e0038003000211cc75b814f167611cc02f874b09160f9c013405f8a7a07842c4854b1926117429385b3063a04940298d111c3215cc3d940538a46026c03880d88033006476e4047805a104476e84110033006417e87aa80330004239801302f60064246804480870004009848b00890106016800703da000423980130082104407f87a50d2e170419385ab031e178425d8069068501060098279005a0004239800303c216240208eb70f4901060018659029e004c2b9804107be22541938b96808314f41f1403d891a0042016c0070026054c0008473005a1dbc144803385fa0464497402d800e152c05c40238baa0002003c00108e6004c00380c90286122c016821f02e100060068001002600f40118001002600b407c80db096e11e40018523029e35243fb40238002008c3a580130286047423f80d4805f148c019402380820a142998001005e010c0298003008e008c0c68c95001a001c0a78171048a0cec2cf4023850a14cc3a580010026073c1e181710b3e06bc4c783e70045011e02980030002004c02383f5083e3ca40498271003a048c064404780a6000c20b80010026003400380c9029e09143f0805f1c421a54711816b0482011a02fc4170cb2048c00e805e808700041f68043000500be0008013005e0fb4019402f8002004c1428021008214cc1e18171005e014c00183cf04e23214006820a80a70004021c01301b501060008013007b1654019c0db000500be0178417000500060068000800b02040214001800200140a78002800300140018fdb0066148c0208c95007a038c000801f04fd010601980050006105c29182850b921d2c00081311fb60184020807107e60fdc244815f08ce014c09e8065048a089405a406581ca01f409740538b6e014c09d4041800a000c0008501083e1dac0cc80ad013201041c181d680c30fd46568064807b172407d8ca108d100ce0028003006602646508005000600047ed8b15007a02b43b58199026201840338451089a169459c40678026023a030c0050006016e29180e88067001400180010066148c77d4033807a00cc07380010ed600140018fdb162a02b41c1813100d6016c22885a513dd016e04580830ec500f60028003082e0014001809f007a107c1f98049802a193201ec033000a000c0008fdb0026148c77d80e900d600940c3803d008612dc3984043807a3c7439c4033802601140028003000204c47ed852300861d2c0198efa8087053c021893512720804488404385fa054c45e832708fe040c669876b0b92049c558807b08cd00160988fdb001a00143a580430092016c02ec28900ba0c9c341892880bb0c9c497405b800a10440068043050a14cc3a58131064e24d44fa89108093059420883271271010e009800d1fb600dc0248fdb00860dac02d40438086003420480010262) (ReplayFast.packedGroup 2 0xdc116822b01d201cc03a8183030a193c2c58be7037e01fc269805c8013003c00285c700220024295852d09d6257c0744009800a00240744011800a004c2a58016801f001400780110a9600aa00bc02f01d1004600785c700020014005810f021612345fd80070026055c6b280e9034a01b403a800306d2)) (q (ReplayFast.packedGroup 1 0x1400080030916001c29180e2800f0004001848b0029000e00085d50006016c0024003800a0004005800906da003c087848d000e004c001815901b6) (ReplayFast.packedGroup 0 0x1a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25439 : (runProg 6 (evenMask 217) (s25439,get4 s25439 0) p25439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h46 h54 h58 h63 h64 h66 h94 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u120 := (R u128 (R u126 (R u124 Z3301 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s25439 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z5148,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z980,Z6772,Z980,Z980⟩,⟨(R u71 Z2021 71),Z7698,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3372⟩,⟨⟨(R u7 Z338 7),Z5299,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),Z6888,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2255,(R Z4163 u112 112)⟩,⟨⟨(R u28 Z563 28),Z5460,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z7027,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,(R Z2610 u122 122),Z4764⟩,⟨⟨(R u71 Z746 71),(R Z5770 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1826 36),Z7418,(R u36 Z1826 36),(R u36 Z1826 36)⟩,Z2863,Z4894⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R Z5172 u112 112),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨Z1009,Z6799,Z1009,Z1009⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z7771,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3443⟩,⟨⟨Z386,Z5363,Z386,Z386⟩,⟨Z1195,Z6918,Z1195,Z1195⟩,Z2336,(R Z4357 u120 120)⟩,⟨⟨(R Z597 u92 92),Z5482,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7125,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2649,Z4791⟩,⟨⟨(R (R Z810 u96 96) u112 112),Z5802,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1879,Z7470,Z1879,Z1879⟩,(R u57 Z2939 57),Z4946⟩⟩,⟨⟨⟨Z247,Z5214,Z247,Z247⟩,⟨Z1058,Z6849,Z1058,Z1058⟩,⟨(R (R Z2183 u110 110) u122 122),Z7796,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3613⟩,⟨⟨(R u66 Z480 66),(R Z5383 u112 112),(R u66 Z480 66),(R u66 Z480 66)⟩,⟨(R u57 Z1244 57),Z6962,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2438,(R Z4623 u112 112)⟩,⟨⟨Z653,(R Z5710 u112 112),Z653,Z653⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7223,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R u36 Z2682 36),(R Z4823 u120 120)⟩,⟨⟨(R u66 Z904 66),(R Z5839 u112 112),(R u66 Z904 66),(R u66 Z904 66)⟩,⟨Z1937,Z7544,Z1937,Z1937⟩,(R u63 (R u57 Z3031 57) 63),Z5058⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z5274 u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1103,Z6868,Z1103,Z1103⟩,⟨Z2223,Z7828,Z2223,Z2223⟩,Z3979⟩,⟨⟨Z529,(R Z5405 u120 120),Z529,Z529⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z7005,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R u57 Z2509 57),Z4742⟩,⟨⟨(R u7 Z707 7),(R (R Z5735 u112 112) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1759 u97 97) u100 100),Z7288,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,Z2758,(R Z4869 u112 112)⟩,⟨⟨Z952,Z6727,Z952,Z952⟩,⟨(R u7 Z1984 7),Z7607,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z5088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5152,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 Z984 28),Z6779,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2030,Z7707,Z2030,Z2030⟩,Z3384⟩,⟨⟨(R u7 Z342 7),Z5313,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),Z6893,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2272,Z4199⟩,⟨⟨Z573,(R Z5466 u112 112),Z573,Z573⟩,⟨(R (R u28 Z1418 28) u60 60),Z7038,(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,Z2619,Z4773⟩,⟨⟨Z758,Z5779,Z758,Z758⟩,⟨(R u36 Z1830 36),Z7440,(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R (R Z2875 u120 120) u127 127),Z4905⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5180 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1018 u92 92),Z6807,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u57 Z2091 57),Z7778,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3489⟩,⟨⟨Z440,Z5367,Z440,Z440⟩,⟨Z1205,Z6924,Z1205,Z1205⟩,(R (R Z2345 u110 110) u125 125),Z4403⟩,⟨⟨Z615,(R Z5488 u112 112),Z615,Z615⟩,⟨(R u63 Z1566 63),Z7154,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2661,Z4795⟩,⟨⟨(R u1 Z830 1),(R Z5808 u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1899,Z7483,Z1899,Z1899⟩,(R u57 Z2946 57),Z4960⟩⟩,⟨⟨⟨(R u66 Z285 66),(R Z5219 u120 120),(R u66 Z285 66),(R u66 Z285 66)⟩,⟨(R Z1073 u69 69),Z6854,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7804,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3651⟩,⟨⟨(R u66 Z484 66),(R Z5387 u120 120),(R u66 Z484 66),(R u66 Z484 66)⟩,⟨(R u121 Z1268 121),Z6970,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2450 u112 112) u127 127),(R Z4653 u112 112)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5718 u112 112),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1672 1),Z7261,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2696,Z4853⟩,⟨⟨Z908,(R (R Z5847 u112 112) u120 120),Z908,Z908⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7561,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u124 (R u121 Z3047 121) 124),(R Z5066 u112 112)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5280,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1123 u94 94),Z6875,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2237,Z7832,Z2237,Z2237⟩,Z4051⟩,⟨⟨(R (R Z545 u67 67) u73 73),Z5421,(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,⟨(R u28 Z1349 28),Z7012,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u121 Z2538 121),(R Z4748 u120 120)⟩,⟨⟨(R u7 Z716 7),(R Z5744 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),Z7299,(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩,(R (R Z2767 u118 118) u125 125),(R Z4873 u120 120)⟩,⟨⟨(R Z968 u67 67),Z6733,(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R u7 Z1992 7),Z7623,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3318,(R Z5095 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z5159,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u28 Z988 28),Z6785,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u36 Z2047 36),Z7714,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3390⟩,⟨⟨(R u71 Z363 71),Z5319,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),Z6897,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2295,Z4255⟩,⟨⟨Z581,(R Z5470 u120 120),Z581,Z581⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z7060,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2632,Z4778⟩,⟨⟨(R u32 Z775 32),Z5790,(R u32 Z775 32),(R u32 Z775 32)⟩,⟨(R u36 Z1834 36),Z7456,(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z2885,Z4921⟩⟩,⟨⟨⟨(R Z162 u2 2),Z5199,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨Z1023,Z6813,Z1023,Z1023⟩,⟨(R u121 Z2115 121),Z7785,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3503⟩,⟨⟨Z456,Z5373,Z456,Z456⟩,⟨(R (R Z1230 u96 96) u120 120),Z6932,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,Z2402,(R Z4527 u112 112)⟩,⟨⟨Z628,Z5494,Z628,Z628⟩,⟨(R (R Z1601 u96 96) u127 127),Z7172,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,Z2665,Z4804⟩,⟨⟨Z879,(R Z5819 u112 112),Z879,Z879⟩,⟨(R (R Z1919 u69 69) u97 97),Z7508,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u121 Z2957 121),(R Z5022 u112 112)⟩⟩,⟨⟨⟨(R u66 Z290 66),Z5264,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨Z1077,Z6859,Z1077,Z1077⟩,⟨Z2198,Z7813,Z2198,Z2198⟩,Z3757⟩,⟨⟨Z493,Z5393,Z493,Z493⟩,⟨(R u28 Z1290 28),Z6976,(R u28 Z1290 28),(R u28 Z1290 28)⟩,Z2461,Z4675⟩,⟨⟨Z680,(R Z5725 u112 112),Z680,Z680⟩,⟨(R u36 Z1723 36),Z7267,(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2719,Z4859⟩,⟨⟨Z917,(R Z5863 u120 120),Z917,Z917⟩,⟨(R (R Z1971 u110 110) u118 118),Z7584,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u121 Z3060 121),Z5078⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5286,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6879,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2241,Z7845,Z2241,Z2241⟩,Z4079⟩,⟨⟨Z551,Z5425,Z551,Z551⟩,⟨Z1384,Z7019,Z1384,Z1384⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z4754⟩,⟨⟨(R u7 Z723 7),Z5756,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1817 u67 67) u97 97),Z7366,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,Z2826,(R Z4880 u120 120)⟩,⟨⟨(R u28 Z972 28),Z6755,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1997 7),Z7639,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3322,Z5106⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z5166,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1002,Z6790,Z1002,Z1002⟩,⟨(R (R Z2078 u100 100) u112 112),Z7728,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3425⟩,⟨⟨(R u71 Z367 71),Z5323,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1174 71),Z6905,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z4303 u120 120)⟩,⟨⟨Z590,Z5476,Z590,Z590⟩,⟨Z1487,Z7074,Z1487,Z1487⟩,Z2643,Z4785⟩,⟨⟨Z795,(R Z5796 u112 112),Z795,Z795⟩,⟨(R u36 Z1838 36),Z7461,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),Z4937⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5205 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,Z6832,Z1046,Z1046⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7791,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3524⟩,⟨⟨(R Z466 u2 2),Z5377,(R Z466 u2 2),(R Z466 u2 2)⟩,⟨(R (R Z1234 u96 96) u120 120),Z6942,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,(R u63 Z2409 63),Z4571⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R Z5500 u120 120),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨(R Z1605 u127 127),Z7199,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u36 Z2672 36),Z4808⟩,⟨⟨(R Z888 u2 2),Z5828,(R Z888 u2 2),(R Z888 u2 2)⟩,⟨Z1924,Z7534,Z1924,Z1924⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5037 u112 112)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z5270 u112 112),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6864,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R Z2214 u171 171),Z7824,(R Z2214 u171 171),(R Z2214 u171 171)⟩,Z3825⟩,⟨⟨Z515,(R Z5399 u112 112),Z515,Z515⟩,⟨Z1322,Z6981,Z1322,Z1322⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z4733⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5729 u120 120),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1755,Z7276,Z1755,Z1755⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z4863⟩,⟨⟨Z942,Z6719,Z942,Z942⟩,⟨(R (R Z1975 u110 110) u118 118),Z7602,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u63 Z3228 63),Z5082⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z5292 u112 112),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u7 Z1137 7),Z6884,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2247 36),Z7849,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z4107⟩,⟨⟨Z555,Z5456,Z555,Z555⟩,⟨(R Z1391 u92 92),Z7023,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2589,Z4760⟩,⟨⟨(R u71 Z739 71),Z5763,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u36 Z1822 36),Z7392,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u63 Z2834 63),(R (R Z4886 u112 112) u120 120)⟩,⟨⟨Z976,Z6760,Z976,Z976⟩,⟨(R u71 Z2013 71),Z7658,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3352,Z5139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5149,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u28 Z981 28),Z6774,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2022 71),Z7701,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3373⟩,⟨⟨(R u7 Z339 7),(R Z5300 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),Z6889,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u36 Z2257 36),Z4171⟩,⟨⟨Z564,(R Z5461 u120 120),Z564,Z564⟩,⟨(R u32 (R u28 Z1405 28) 32),Z7031,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,(R (R Z2611 u118 118) u122 122),(R Z4765 u120 120)⟩,⟨⟨(R u71 Z748 71),(R (R Z5771 u112 112) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1827 36),Z7419,(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2864,(R Z4895 u120 120)⟩⟩,⟨⟨⟨(R u66 Z87 66),(R Z5173 u112 112),(R u66 Z87 66),(R u66 Z87 66)⟩,⟨Z1012,Z6801,Z1012,Z1012⟩,⟨Z2083,Z7772,Z2083,Z2083⟩,Z3446⟩,⟨⟨(R u1 Z389 1),Z5364,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1196 32),Z6919,(R u32 Z1196 32),(R u32 Z1196 32)⟩,Z2339,(R Z4359 u120 120)⟩,⟨⟨(R Z598 u92 92),Z5483,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1553,Z7141,Z1553,Z1553⟩,Z2655,(R Z4792 u112 112)⟩,⟨⟨(R u1 Z814 1),Z5803,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1888,Z7472,Z1888,Z1888⟩,(R u57 Z2940 57),Z4947⟩⟩,⟨⟨⟨Z267,(R Z5215 u112 112),Z267,Z267⟩,⟨Z1064,Z6851,Z1064,Z1064⟩,⟨(R (R Z2185 u110 110) u122 122),Z7798,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3645⟩,⟨⟨(R u66 Z481 66),Z5384,(R u66 Z481 66),(R u66 Z481 66)⟩,⟨(R u57 Z1245 57),Z6964,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2440,Z4631⟩,⟨⟨Z654,Z5712,Z654,Z654⟩,⟨(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),Z7239,(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160)⟩,(R u36 Z2685 36),Z4849⟩,⟨⟨Z905,(R (R Z5840 u112 112) u120 120),Z905,Z905⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7547,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u57 Z3032 57),Z5063⟩⟩,⟨⟨⟨(R u7 Z309 7),Z5277,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1105,Z6869,Z1105,Z1105⟩,⟨Z2224,Z7829,Z2224,Z2224⟩,Z3995⟩,⟨⟨(R (R Z540 u67 67) u73 73),Z5408,(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,⟨Z1341,Z7008,Z1341,Z1341⟩,(R u57 Z2512 57),Z4745⟩,⟨⟨(R u7 Z710 7),Z5738,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1765,Z7289,Z1765,Z1765⟩,Z2761,Z4870⟩,⟨⟨(R (R Z964 u67 67) u81 81),Z6728,(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R u7 Z1986 7),Z7613,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z5092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5153,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z985 28),Z6780,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u36 Z2041 36),Z7708,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3385⟩,⟨⟨(R u7 Z343 7),Z5316,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),Z6894,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u124 Z2278 124),Z4211⟩,⟨⟨Z576,Z5467,Z576,Z576⟩,⟨Z1447,Z7044,Z1447,Z1447⟩,Z2620,Z4774⟩,⟨⟨(R u32 Z770 32),(R Z5780 u120 120),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u36 Z1831 36),Z7441,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R (R Z2876 u120 120) u127 127),Z4911⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5187 u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1020 u92 92),Z6809,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u57 Z2093 57),Z7779,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3498⟩,⟨⟨Z450,Z5368,Z450,Z450⟩,⟨Z1209,Z6926,Z1209,Z1209⟩,(R (R Z2346 u110 110) u125 125),Z4407⟩,⟨⟨Z620,(R Z5489 u112 112),Z620,Z620⟩,⟨Z1590,Z7158,Z1590,Z1590⟩,Z2662,(R Z4796 u120 120)⟩,⟨⟨Z864,(R Z5811 u120 120),Z864,Z864⟩,⟨Z1900,Z7488,Z1900,Z1900⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z4963 u120 120)⟩⟩,⟨⟨⟨Z287,Z5258,Z287,Z287⟩,⟨(R (R Z1074 u69 69) u81 81),Z6856,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨Z2189,Z7808,Z2189,Z2189⟩,Z3663⟩,⟨⟨Z485,(R Z5390 u112 112),Z485,Z485⟩,⟨(R u121 Z1274 121),Z6973,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2451 u112 112) u127 127),(R Z4655 u112 112)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5719,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1712,Z7262,Z1712,Z1712⟩,(R u124 Z2701 124),Z4854⟩,⟨⟨(R u66 Z909 66),Z5853,(R u66 Z909 66),(R u66 Z909 66)⟩,⟨Z1951,Z7562,Z1951,Z1951⟩,(R u124 (R u121 Z3048 121) 124),Z5067⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5281,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z6876,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2238,Z7833,Z2238,Z2238⟩,Z4059⟩,⟨⟨Z546,Z5422,Z546,Z546⟩,⟨(R u28 Z1350 28),Z7014,(R u28 Z1350 28),(R u28 Z1350 28)⟩,(R u121 Z2544 121),Z4751⟩,⟨⟨(R u7 Z719 7),(R Z5747 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),Z7328,(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩,(R (R Z2769 u118 118) u125 125),(R Z4876 u112 112)⟩,⟨⟨(R (R Z969 u67 67) u81 81),Z6739,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨(R u7 Z1993 7),Z7629,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3319,Z5098⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z5160,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R u28 Z990 28),Z6786,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u36 Z2048 36),Z7719,(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z3413⟩,⟨⟨(R u71 Z364 71),(R Z5320 u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),Z6898,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2310,Z4283⟩,⟨⟨Z583,Z5473,Z583,Z583⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z7068,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R Z2634 u179 179),Z4780⟩,⟨⟨(R u32 Z777 32),Z5791,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u36 Z1835 36),Z7457,(R u36 Z1835 36),(R u36 Z1835 36)⟩,Z2888,Z4927⟩⟩,⟨⟨⟨(R u66 Z181 66),Z5200,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨Z1027,Z6814,Z1027,Z1027⟩,⟨(R u121 Z2121 121),Z7787,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3505⟩,⟨⟨Z459,Z5374,Z459,Z459⟩,⟨(R Z1231 u120 120),Z6933,(R Z1231 u120 120),(R Z1231 u120 120)⟩,(R u63 Z2404 63),Z4535⟩,⟨⟨Z629,Z5495,Z629,Z629⟩,⟨(R (R Z1602 u96 96) u127 127),Z7193,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,Z2666,Z4805⟩,⟨⟨Z882,(R (R Z5820 u112 112) u120 120),Z882,Z882⟩,⟨(R (R Z1920 u69 69) u97 97),Z7517,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R u121 Z2961 121),Z5025⟩⟩,⟨⟨⟨(R u66 Z291 66),(R Z5265 u120 120),(R u66 Z291 66),(R u66 Z291 66)⟩,⟨Z1079,Z6861,Z1079,Z1079⟩,⟨Z2207,Z7814,Z2207,Z2207⟩,Z3800⟩,⟨⟨Z500,(R Z5394 u120 120),Z500,Z500⟩,⟨(R u28 Z1291 28),Z6978,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2463,(R Z4683 u120 120)⟩,⟨⟨Z683,Z5726,Z683,Z683⟩,⟨(R u36 Z1724 36),Z7270,(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2731,Z4860⟩,⟨⟨Z938,Z6713,Z938,Z938⟩,⟨(R Z1972 u110 110),Z7597,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u124 Z3105 124),Z5079⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5287,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1129,Z6880,Z1129,Z1129⟩,⟨Z2242,Z7846,Z2242,Z2242⟩,Z4091⟩,⟨⟨(R u28 Z552 28),Z5426,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1388 u92 92),Z7020,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4757⟩,⟨⟨(R u7 Z725 7),Z5757,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1819 36),Z7368,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u63 Z2827 63),(R Z4883 u112 112)⟩,⟨⟨Z973,Z6756,Z973,Z973⟩,⟨(R u71 Z2007 71),Z7653,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3326,Z5107⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z5167,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨Z1003,Z6791,Z1003,Z1003⟩,⟨(R (R Z2079 u100 100) u120 120),Z7729,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3427⟩,⟨⟨(R u71 Z368 71),(R Z5324 u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1175 71),Z6909,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z4315⟩,⟨⟨(R Z593 u92 92),Z5477,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7078,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2645,Z4788⟩,⟨⟨(R (R Z807 u96 96) u112 112),(R Z5797 u112 112),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨(R (R u36 Z1839 36) u164 164),Z7463,(R (R u36 Z1839 36) u164 164),(R (R u36 Z1839 36) u164 164)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),Z4943⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5208,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,Z6834,Z1049,Z1049⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7792,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3545⟩,⟨⟨(R u66 Z477 66),Z5378,(R u66 Z477 66),(R u66 Z477 66)⟩,⟨Z1235,Z6955,Z1235,Z1235⟩,(R u63 Z2411 63),Z4603⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R Z5503 u120 120),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7200,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2673,Z4809⟩,⟨⟨Z901,(R Z5829 u120 120),Z901,Z901⟩,⟨Z1925,Z7535,Z1925,Z1925⟩,Z3018,(R Z5038 u112 112)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5271,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6865,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2217,Z7825,Z2217,Z2217⟩,Z3854⟩,⟨⟨Z518,(R (R Z5400 u112 112) u120 120),Z518,Z518⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z6988,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),Z4734⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5732 u112 112),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u66 Z1756 66),Z7277,(R u66 Z1756 66),(R u66 Z1756 66)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),Z4864⟩,⟨⟨Z943,Z6723,Z943,Z943⟩,⟨(R (R Z1976 u110 110) u118 118),Z7603,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u63 Z3229 63),Z5083⟩⟩,⟨⟨⟨Z334,(R Z5293 u112 112),Z334,Z334⟩,⟨(R u7 Z1139 7),Z6885,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2249,Z7850,Z2249,Z2249⟩,(R Z4111 u120 120)⟩,⟨⟨(R u28 Z556 28),(R Z5457 u112 112),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1392 u92 92),Z7024,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2602,(R Z4761 u112 112)⟩,⟨⟨(R u71 Z740 71),Z5764,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u36 Z1823 36),Z7398,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u63 Z2836 63),Z4889⟩,⟨⟨Z977,Z6761,Z977,Z977⟩,⟨(R u71 Z2016 71),Z7674,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3353,(R Z5141 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5150 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z982,Z6775,Z982,Z982⟩,⟨(R u71 Z2023 71),Z7702,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3375⟩,⟨⟨(R u7 Z340 7),Z5303,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),Z6890,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u36 Z2260 36),Z4191⟩,⟨⟨(R u28 Z565 28),Z5464,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z7034,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,(R (R Z2612 u118 118) u122 122),Z4768⟩,⟨⟨(R u71 Z749 71),Z5775,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1828 36),Z7435,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R (R Z2872 u120 120) u127 127),(R Z4898 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5174 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1015,Z6802,Z1015,Z1015⟩,⟨(R u57 Z2086 57),Z7776,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3469⟩,⟨⟨(R u1 Z392 1),Z5365,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1197 32),Z6920,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R (R Z2342 u110 110) u125 125),Z4379⟩,⟨⟨Z599,Z5484,Z599,Z599⟩,⟨(R u63 (R u32 Z1557 32) 63),Z7147,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,Z2658,Z4793⟩,⟨⟨(R u1 Z817 1),(R Z5804 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,Z7481,Z1893,Z1893⟩,(R u57 Z2941 57),(R Z4949 u120 120)⟩⟩,⟨⟨⟨(R Z268 u2 2),Z5216,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R (R Z1070 u69 69) u81 81),Z6852,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R Z2186 u122 122),Z7799,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3647⟩,⟨⟨Z482,Z5385,Z482,Z482⟩,⟨(R u57 Z1248 57),Z6965,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2448 u112 112) u127 127),(R Z4649 u112 112)⟩,⟨⟨Z657,Z5713,Z657,Z657⟩,⟨(R u1 Z1663 1),Z7244,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2688 u60 60),Z4850⟩,⟨⟨(R u66 Z906 66),(R Z5843 u112 112),(R u66 Z906 66),(R u66 Z906 66)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7548,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u57 Z3034 57),Z5064⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z5278 u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1108,Z6872,Z1108,Z1108⟩,⟨Z2233,Z7830,Z2233,Z2233⟩,(R Z4023 u112 112)⟩,⟨⟨(R (R Z541 u67 67) u73 73),(R Z5409 u120 120),(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,⟨(R u28 Z1346 28),Z7010,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u57 Z2518 57),Z4746⟩,⟨⟨(R u7 Z713 7),Z5739,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1773 36),Z7293,(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2764,Z4871⟩,⟨⟨(R (R Z966 u67 67) u81 81),Z6731,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R u7 Z1987 7),Z7614,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z5093⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z5154 u120 120),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z986,Z6782,Z986,Z986⟩,⟨(R u36 Z2042 36),Z7710,(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3386⟩,⟨⟨(R u7 Z344 7),Z5317,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),Z6895,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u124 Z2284 124),Z4235⟩,⟨⟨Z577,Z5468,Z577,Z577⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z7054,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,Z2623,Z4776⟩,⟨⟨Z771,(R Z5783 u120 120),Z771,Z771⟩,⟨(R u36 Z1832 36),Z7453,(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R Z2877 u127 127),Z4912⟩⟩,⟨⟨⟨Z141,Z5193,Z141,Z141⟩,⟨(R Z1021 u92 92),Z6810,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u57 Z2095 57),Z7780,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3500⟩,⟨⟨Z452,Z5369,Z452,Z452⟩,⟨Z1220,Z6929,Z1220,Z1220⟩,(R Z2347 u125 125),(R Z4411 u120 120)⟩,⟨⟨Z621,(R Z5490 u112 112),Z621,Z621⟩,⟨Z1591,Z7163,Z1591,Z1591⟩,Z2663,Z4799⟩,⟨⟨Z875,(R Z5817 u112 112),Z875,Z875⟩,⟨Z1905,Z7490,Z1905,Z1905⟩,(R u121 Z2955 121),Z5015⟩⟩,⟨⟨⟨Z288,Z5259,Z288,Z288⟩,⟨(R (R Z1075 u69 69) u81 81),Z6857,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨Z2194,Z7810,Z2194,Z2194⟩,Z3696⟩,⟨⟨(R u66 Z486 66),Z5391,(R u66 Z486 66),(R u66 Z486 66)⟩,⟨(R (R Z1282 u73 73) u81 81),Z6974,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,(R (R Z2452 u112 112) u127 127),(R Z4659 u112 112)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5721,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u36 Z1714 36),Z7265,(R u36 Z1714 36),(R u36 Z1714 36)⟩,(R u124 Z2707 124),Z4855⟩,⟨⟨(R u66 Z910 66),(R Z5854 u120 120),(R u66 Z910 66),(R u66 Z910 66)⟩,⟨Z1954,Z7563,Z1954,Z1954⟩,(R u121 Z3058 121),(R Z5070 u120 120)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5282 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z6877,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2239,Z7843,Z2239,Z2239⟩,Z4063⟩,⟨⟨Z547,Z5423,Z547,Z547⟩,⟨Z1358,Z7016,Z1358,Z1358⟩,Z2560,Z4752⟩,⟨⟨(R u7 Z720 7),(R Z5754 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),Z7337,(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,(R (R Z2770 u118 118) u125 125),Z4877⟩,⟨⟨Z970,Z6744,Z970,Z970⟩,⟨(R u7 Z1995 7),Z7630,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3320,(R Z5099 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R Z5162 u120 120),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨Z997,Z6788,Z997,Z997⟩,⟨Z2054,Z7723,Z2054,Z2054⟩,Z3422⟩,⟨⟨(R u71 Z365 71),Z5321,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1171 71),Z6899,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z4295⟩,⟨⟨Z585,(R Z5474 u112 112),Z585,Z585⟩,⟨Z1484,Z7069,Z1484,Z1484⟩,(R Z2635 u179 179),(R Z4781 u120 120)⟩,⟨⟨Z780,Z5792,Z780,Z780⟩,⟨(R u36 Z1836 36),Z7458,(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z2897,Z4932⟩⟩,⟨⟨⟨Z184,(R Z5201 u112 112),Z184,Z184⟩,⟨Z1030,Z6815,Z1030,Z1030⟩,⟨Z2136,Z7788,Z2136,Z2136⟩,Z3506⟩,⟨⟨(R Z461 u2 2),(R Z5375 u112 112),(R Z461 u2 2),(R Z461 u2 2)⟩,⟨(R (R Z1232 u96 96) u120 120),Z6938,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,Z2405,Z4539⟩,⟨⟨Z635,(R Z5496 u120 120),Z635,Z635⟩,⟨(R (R Z1603 u96 96) u127 127),Z7194,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,Z2667,(R Z4806 u112 112)⟩,⟨⟨(R Z885 u2 2),Z5824,(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R (R Z1922 u69 69) u97 97),Z7518,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R u121 Z2962 121),(R Z5026 u120 120)⟩⟩,⟨⟨⟨(R u66 Z292 66),Z5268,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨Z1082,Z6862,Z1082,Z1082⟩,⟨(R Z2210 u171 171),Z7821,(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3823⟩,⟨⟨Z503,(R Z5397 u112 112),Z503,Z503⟩,⟨(R u28 Z1302 28),Z6979,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2472,Z4695⟩,⟨⟨Z689,Z5727,Z689,Z689⟩,⟨(R u36 Z1726 36),Z7273,(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2735,(R Z4861 u112 112)⟩,⟨⟨Z940,Z6715,Z940,Z940⟩,⟨(R Z1973 u118 118),Z7598,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u128 (R u124 Z3114 124) 128),Z5080⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5288,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),Z6881,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2243,Z7847,Z2243,Z2243⟩,(R Z4095 u112 112)⟩,⟨⟨Z553,(R Z5428 u120 120),Z553,Z553⟩,⟨(R Z1389 u92 92),Z7021,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4758⟩,⟨⟨(R u71 Z733 71),(R Z5758 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1820 36),Z7373,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u63 Z2830 63),(R Z4884 u112 112)⟩,⟨⟨Z974,Z6757,Z974,Z974⟩,⟨(R u71 Z2010 71),Z7655,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3328,(R Z5108 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z5168,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1006,Z6793,Z1006,Z1006⟩,⟨(R (R Z2080 u112 112) u120 120),Z7731,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3428⟩,⟨⟨(R u71 Z369 71),Z5332,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1182,Z6911,Z1182,Z1182⟩,(R (R Z2321 u61 61) u173 173),Z4339⟩,⟨⟨(R Z595 u92 92),(R Z5478 u120 120),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7092,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2646,Z4789⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R Z5798 u112 112),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R (R u36 Z1844 36) u164 164),Z7466,(R (R u36 Z1844 36) u164 164),(R (R u36 Z1844 36) u164 164)⟩,(R (R Z2903 u64 64) u184 184),Z4944⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5212,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1051,Z6835,Z1051,Z1051⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7793,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3582⟩,⟨⟨Z478,(R Z5379 u120 120),Z478,Z478⟩,⟨(R u57 Z1239 57),Z6957,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u63 Z2413 63),(R Z4609 u120 120)⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R Z5548 u120 120),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7218,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R u36 Z2678 36),(R Z4810 u120 120)⟩,⟨⟨(R u66 Z902 66),(R Z5832 u120 120),(R u66 Z902 66),(R u66 Z902 66)⟩,⟨Z1928,Z7541,Z1928,Z1928⟩,(R u63 (R u57 Z3029 57) 63),Z5042⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5272,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6866,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2220,Z7826,Z2220,Z2220⟩,Z3866⟩,⟨⟨Z519,Z5403,Z519,Z519⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z7003,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),Z4735⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5733 u112 112),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u66 Z1757 66),Z7278,(R u66 Z1757 66),(R u66 Z1757 66)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4865 u120 120)⟩,⟨⟨Z948,Z6725,Z948,Z948⟩,⟨Z1977,Z7604,Z1977,Z1977⟩,(R u63 Z3231 63),Z5084⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5294 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),Z6886,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2251 36),Z7852,(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z4123⟩,⟨⟨(R u28 Z558 28),Z5458,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z7025,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R (R Z2607 u118 118) u122 122),Z4762⟩,⟨⟨(R u71 Z742 71),(R Z5768 u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1824 36),Z7400,(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u63 Z2839 63),Z4890⟩,⟨⟨(R u28 Z978 28),Z6762,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2018 71),Z7678,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3355,Z5142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5151,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z983,Z6777,Z983,Z983⟩,⟨Z2024,Z7705,Z2024,Z2024⟩,Z3382⟩,⟨⟨(R u7 Z341 7),(R Z5304 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),Z6892,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u124 Z2271 124),Z4195⟩,⟨⟨(R u28 Z566 28),Z5465,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z7036,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,Z2613,Z4769⟩,⟨⟨(R u71 Z751 71),(R Z5776 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1829 36),Z7437,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R (R Z2873 u120 120) u127 127),Z4904⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5175 u112 112) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1017 u92 92),Z6803,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u57 Z2089 57),Z7777,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3488⟩,⟨⟨(R u1 Z398 1),(R Z5366 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1200 32),Z6923,(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R (R Z2344 u110 110) u125 125),Z4387⟩,⟨⟨Z609,(R Z5485 u120 120),Z609,Z609⟩,⟨(R u63 (R u32 Z1560 32) 63),Z7150,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,Z2660,Z4794⟩,⟨⟨(R u1 Z823 1),Z5807,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1895,Z7482,Z1895,Z1895⟩,(R u57 Z2945 57),Z4958⟩⟩,⟨⟨⟨(R Z269 u2 2),Z5218,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R (R Z1072 u69 69) u81 81),Z6853,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7801,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3649⟩,⟨⟨(R u66 Z483 66),Z5386,(R u66 Z483 66),(R u66 Z483 66)⟩,⟨(R u121 Z1265 121),Z6969,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2449 u112 112),(R Z4651 u112 112)⟩,⟨⟨Z663,(R Z5714 u120 120),Z663,Z663⟩,⟨(R u1 Z1666 1),Z7258,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u124 Z2694 124),(R Z4852 u112 112)⟩,⟨⟨(R u66 Z907 66),(R (R Z5844 u112 112) u120 120),(R u66 Z907 66),(R u66 Z907 66)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7557,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u124 (R u121 Z3046 121) 124),Z5065⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5279,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1114,Z6874,Z1114,Z1114⟩,⟨Z2236,Z7831,Z2236,Z2236⟩,Z4031⟩,⟨⟨(R (R Z543 u67 67) u73 73),(R Z5412 u120 120),(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨(R u28 Z1347 28),Z7011,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u121 Z2535 121),Z4747⟩,⟨⟨(R u7 Z714 7),(R Z5740 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1791,Z7294,Z1791,Z1791⟩,(R (R Z2766 u118 118) u125 125),Z4872⟩,⟨⟨(R (R Z967 u67 67) u81 81),Z6732,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨(R u7 Z1990 7),Z7615,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3317,Z5094⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R Z5158 u112 112),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u28 Z987 28),Z6784,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2044,Z7713,Z2044,Z2044⟩,Z3388⟩,⟨⟨(R u71 Z362 71),Z5318,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1165 71),Z6896,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2290 u100 100) u112 112),(R Z4243 u120 120)⟩,⟨⟨Z579,Z5469,Z579,Z579⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z7055,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2626,(R Z4777 u112 112)⟩,⟨⟨(R u32 Z774 32),(R Z5789 u112 112),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u36 Z1833 36),Z7454,(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z2884,(R Z4914 u112 112)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z5198,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1022 u92 92),Z6811,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u121 Z2112 121),Z7781,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3501⟩,⟨⟨Z453,(R Z5370 u120 120),Z453,Z453⟩,⟨(R Z1229 u96 96),Z6931,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2401,Z4523⟩,⟨⟨Z625,(R (R Z5491 u112 112) u120 120),Z625,Z625⟩,⟨(R Z1600 u96 96),Z7167,(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2664,Z4803⟩,⟨⟨Z877,(R Z5818 u112 112),Z877,Z877⟩,⟨Z1911,Z7498,Z1911,Z1911⟩,(R u121 Z2956 121),(R Z5018 u120 120)⟩⟩,⟨⟨⟨Z289,(R Z5261 u112 112),Z289,Z289⟩,⟨Z1076,Z6858,Z1076,Z1076⟩,⟨Z2196,Z7812,Z2196,Z2196⟩,Z3756⟩,⟨⟨(R Z489 u73 73),Z5392,(R Z489 u73 73),(R Z489 u73 73)⟩,⟨Z1288,Z6975,Z1288,Z1288⟩,Z2459,(R (R Z4663 u112 112) u120 120)⟩,⟨⟨Z679,(R Z5722 u120 120),Z679,Z679⟩,⟨Z1720,Z7266,Z1720,Z1720⟩,(R (R Z2715 u100 100) u120 120),(R Z4856 u120 120)⟩,⟨⟨(R Z912 u81 81),(R Z5857 u120 120),(R Z912 u81 81),(R Z912 u81 81)⟩,⟨Z1963,Z7566,Z1963,Z1963⟩,(R u121 Z3059 121),Z5073⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5285 u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6878,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2240,Z7844,Z2240,Z2240⟩,Z4067⟩,⟨⟨(R u28 Z549 28),(R Z5424 u112 112),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1378,Z7018,Z1378,Z1378⟩,Z2576,Z4753⟩,⟨⟨(R u7 Z722 7),Z5755,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1816 u67 67) u100 100),Z7349,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,Z2825,Z4879⟩,⟨⟨Z971,Z6749,Z971,Z971⟩,⟨(R u7 Z1996 7),Z7631,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3321,Z5105⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R Z5165 u112 112),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨Z1000,Z6789,Z1000,Z1000⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z7727,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,Z3424⟩,⟨⟨(R u71 Z366 71),Z5322,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1172 71),Z6900,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z4301 u120 120)⟩,⟨⟨Z587,Z5475,Z587,Z587⟩,⟨Z1485,Z7073,Z1485,Z1485⟩,Z2642,Z4784⟩,⟨⟨Z785,(R Z5793 u120 120),Z785,Z785⟩,⟨(R u36 Z1837 36),Z7460,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z4934 u120 120)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z5202,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨Z1032,Z6831,Z1032,Z1032⟩,⟨Z2145,Z7789,Z2145,Z2145⟩,Z3519⟩,⟨⟨(R Z464 u2 2),Z5376,(R Z464 u2 2),(R Z464 u2 2)⟩,⟨(R (R Z1233 u96 96) u120 120),Z6940,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,(R u63 Z2407 63),(R Z4543 u120 120)⟩,⟨⟨Z641,Z5499,Z641,Z641⟩,⟨(R (R Z1604 u96 96) u127 127),Z7198,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u36 Z2669 36),Z4807⟩,⟨⟨(R Z887 u2 2),(R Z5825 u120 120),(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R (R Z1923 u69 69) u97 97),Z7519,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R u121 Z2963 121),(R Z5036 u112 112)⟩⟩,⟨⟨⟨Z293,Z5269,Z293,Z293⟩,⟨Z1088,Z6863,Z1088,Z1088⟩,⟨(R Z2212 u171 171),Z7823,(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3824⟩,⟨⟨Z514,(R Z5398 u112 112),Z514,Z514⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),Z6980,(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z4699 u120 120)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5728,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1729,Z7274,Z1729,Z1729⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4862⟩,⟨⟨Z941,Z6716,Z941,Z941⟩,⟨(R (R Z1974 u110 110) u118 118),Z7601,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R Z5081 u112 112)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5289 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),Z6883,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u36 Z2244 36),Z7848,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z4103⟩,⟨⟨(R u28 Z554 28),Z5454,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1390 u92 92),Z7022,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z4759⟩,⟨⟨(R u71 Z736 71),(R Z5761 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 Z1821 36),Z7381,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u63 Z2833 63),(R Z4885 u112 112)⟩,⟨⟨(R u28 Z975 28),Z6759,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2012 71),Z7656,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3351,Z5138⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R Z5169 u120 120),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨Z1008,Z6795,Z1008,Z1008⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z7769,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3430⟩,⟨⟨(R u71 Z370 71),(R Z5333 u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u32 Z1193 32),Z6912,(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2334,(R Z4343 u112 112)⟩,⟨⟨(R Z596 u92 92),(R Z5481 u112 112),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7098,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2647,Z4790⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z5799 u112 112) u120 120),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1871,Z7469,Z1871,Z1871⟩,(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z4945 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5213,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1053,Z6848,Z1053,Z1053⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7794,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3585⟩,⟨⟨Z479,Z5382,Z479,Z479⟩,⟨(R u57 Z1242 57),Z6959,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2423,(R Z4611 u120 120)⟩,⟨⟨Z652,Z5708,Z652,Z652⟩,⟨(R u32 Z1614 32),Z7220,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2679,Z4820⟩,⟨⟨Z903,(R Z5838 u112 112),Z903,Z903⟩,⟨Z1931,Z7542,Z1931,Z1931⟩,(R u63 (R u57 Z3030 57) 63),Z5057⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5273,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6867,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2222,Z7827,Z2222,Z2222⟩,Z3868⟩,⟨⟨Z525,Z5404,Z525,Z525⟩,⟨(R (R Z1339 u94 94) u122 122),Z7004,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2507,Z4736⟩,⟨⟨Z705,(R Z5734 u112 112),Z705,Z705⟩,⟨(R u66 Z1758 66),Z7287,(R u66 Z1758 66),(R u66 Z1758 66)⟩,Z2757,Z4868⟩,⟨⟨Z950,Z6726,Z950,Z950⟩,⟨(R u7 Z1981 7),Z7605,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z5085 u120 120)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5295 u112 112) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),Z6887,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u36 Z2253 36),Z4131⟩,⟨⟨(R u28 Z560 28),Z5459,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z7026,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R (R Z2608 u118 118) u122 122),Z4763⟩,⟨⟨(R u71 Z745 71),(R Z5769 u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1825 36),Z7414,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2848,(R Z4891 u120 120)⟩,⟨⟨(R u28 Z979 28),Z6764,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u71 Z2019 71),Z7697,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3357,Z5143⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25439 ok25439)
