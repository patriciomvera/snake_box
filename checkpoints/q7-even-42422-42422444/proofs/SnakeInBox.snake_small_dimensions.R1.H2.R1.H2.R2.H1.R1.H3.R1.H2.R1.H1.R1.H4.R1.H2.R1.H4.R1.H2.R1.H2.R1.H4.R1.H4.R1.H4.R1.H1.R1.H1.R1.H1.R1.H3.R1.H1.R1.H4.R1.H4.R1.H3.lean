import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s39955 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162407) (lf 936849887629803542) (lf 90117)) (node (lf 1008911880453079184) (lf 116557292929096) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15369674949) (lf 105557411659816) (lf 15369674949) (lf 15369674949)) (node (lf 7181492323) (lf 1080990361923141704) (lf 7181492323) (lf 7181492323))) (node (node (lf 80999653353768227677749252) (lf 3473755) (lf 828755801064947750) (lf 80999653353768227677749252)) (node (lf 15772016811) (lf 1117024658312331376) (lf 15772016811) (lf 15772016811)) (node (lf 1062970471896088716) (lf 1116987273641361452) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1630363545428901930) (lf 1103478675124649996) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 12013707411) (lf 9060286488) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607889) (lf 981901273039798296) (lf 132504104607889) (lf 132504104607889)) (node (lf 9002984002601856041108) (lf 1026920777309929524) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856716849) (lf 134704134553680) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 18143888187405) (lf 136347495235595) (lf 18143888187405) (lf 18143888187405)) (node (lf 434205) (lf 7822284264148849655836) (lf 434205) (lf 434205)) (node (lf 1810651) (lf 8634103147273783115830) (lf 1810651) (lf 1810651)) (node (lf 1720444884563509310) (lf 7674737324360576057356) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1138823) (lf 3375413) (lf 7969876230037792391194) (lf 1138823)) (node (lf 1351717) (lf 981901273039798283) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 954868679756480552) (lf 4899528773) (lf 4899528773)) (node (lf 1099008066820260004) (lf 9371954912317672259668) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 385041) (lf 3506533) (lf 7305703380186586021930) (lf 385041)) (node (lf 130303739125901) (lf 1116978477548142616) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040730831) (lf 8412580083304722071596) (lf 16040730831) (lf 16040730831)) (node (lf 1941739) (lf 1103489670777962516) (lf 1941739) (lf 1941739))) (node (node (lf 117108525670547) (lf 139647037456408) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187621) (lf 1144042956669141016) (lf 3557187621) (lf 3557187621)) (node (lf 14966907031) (lf 119852807815220) (lf 14966907031) (lf 14966907031)) (node (lf 679987) (lf 5534689831825006821388) (lf 679987) (lf 679987))) (node (node (lf 990878240020267148) (lf 1080958476085461003) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 140200686117047) (lf 1116978477548503068) (lf 140200686117047) (lf 140200686117047)) (node (lf 12913288357932669026334) (lf 8265096213702441074752) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3260675) (lf 7305604288900155785236) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 972878685319921696) (lf 1409392645)) (node (lf 56628003282983) (lf 1053962166686400523) (lf 56628003282983) (lf 56628003282983)) (node (lf 12175256455500754599946) (lf 1008922871206674472) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1108016365720846534) (lf 8855473103149164445786) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1695883) (lf 3424627) (lf 1071965575314260038) (lf 1695883)) (node (lf 4228243499) (lf 954857684640038936) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353743) (lf 8412670155297269645356) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826438324271) (lf 1103490770692259866) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 100615985488019) (lf 981870486713761803) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107859607) (lf 1144000075715117084) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769417) (lf 1026940568519524404) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023543) (lf 7305586270103599759372) (lf 2023543) (lf 2023543))) (node (node (lf 14966595743) (lf 119856096297012) (lf 14966595743) (lf 14966595743)) (node (lf 106115691389089) (lf 8412724189696705167388) (lf 106115691389089) (lf 106115691389089)) (node (lf 17114587343) (lf 9150611986836148224064) (lf 17114587343) (lf 17114587343)) (node (lf 3260685) (lf 8781388850795878055956) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4899282969) (lf 3178833) (lf 828759099465662500) (lf 4899282969)) (node (lf 2751782949) (lf 1080989262411497483) (lf 2751782949) (lf 2751782949)) (node (lf 14832722117) (lf 1117019159478976552) (lf 14832722117) (lf 14832722117)) (node (lf 8121098341) (lf 8855491123045232099428) (lf 8121098341) (lf 8121098341))) (node (node (lf 3288604689) (lf 3473791) (lf 7674755370644922777670) (lf 3288604689)) (node (lf 26941189365801) (lf 131948911951896) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569923) (lf 9371954890327439704108) (lf 14698569923) (lf 14698569923)) (node (lf 140203773485287) (lf 1103496268921569316) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10404368998033136959498) (lf 3489988619) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 16644513974) (lf 954848888547082268) (lf 16644513974) (lf 16644513974)) (node (lf 1558297154224209946) (lf 1053968763756265524) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 2023607) (lf 6125039685380314759180) (lf 2023607) (lf 2023607))) (node (node (lf 53330676293657) (lf 100064618414134) (lf 53330676293657) (lf 53330676293657)) (node (lf 13624729795) (lf 9150666010240467468316) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179345) (lf 1053962166686400584) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293463) (lf 7969885233938512265236) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 155659) (lf 3309863) (lf 7969885235038023893014) (lf 155659)) (node (lf 2885984291) (lf 123154362794056) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276495052932) (lf 123151745187880) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369789603) (lf 1117021358502264904) (lf 15369789603) (lf 15369789603))) (node (node (lf 95117487743109) (lf 3318163) (lf 882806693175001126) (lf 95117487743109)) (node (lf 26941055131685) (lf 85764591550488) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 8043600165833586163756) (lf 5436465223) (lf 5436465223)) (node (lf 130307900137643) (lf 1103490769752735756) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14161207443) (lf 119852807421963) (lf 14161207443) (lf 14161207443)) (node (lf 8855301943827497320592) (lf 1080980466318344216) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14564352199) (lf 1144014369366392884) (lf 14564352199) (lf 14564352199)) (node (lf 132507191877809) (lf 1103490773108179006) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 88521223397525) (lf 94567060111404) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823350956079) (lf 8486367050803601473564) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101304989) (lf 8855491097756464660534) (lf 15101304989) (lf 15101304989)) (node (lf 140204310257855) (lf 5903633724897170210836) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1204363) (lf 3522869) (lf 7231862355198526914592) (lf 1204363)) (node (lf 55528894341157) (lf 1053958870097805396) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286983) (lf 1080969471201902632) (lf 5973286983) (lf 5973286983)) (node (lf 7449927751) (lf 8855473099850629562452) (lf 7449927751) (lf 7449927751))) (node (node (lf 647179) (lf 3506539) (lf 972878686393663536) (lf 647179)) (node (lf 130303739076749) (lf 105557411561496) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972615) (lf 9150449846254446313516) (lf 14966972615) (lf 14966972615)) (node (lf 16175177901) (lf 1103503964429336596) (lf 16175177901) (lf 16175177901))) (node (node (lf 116558702747794) (lf 774704907143184412) (lf 116558702747794) (lf 116558702747794)) (node (lf 34638307680295) (lf 85765396955164) (lf 34638307680295) (lf 34638307680295)) (node (lf 999917878626533526) (lf 128649974579252) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 2007251) (lf 6124985642184786214924) (lf 2007251) (lf 2007251))) (node (node (lf 2214846487) (lf 1144008872412823596) (lf 2214846487) (lf 2214846487)) (node (lf 12819292319) (lf 8412670146501176623132) (lf 12819292319) (lf 12819292319)) (node (lf 140202833862875) (lf 8855392024062220468288) (lf 140202833862875) (lf 140202833862875)) (node (lf 3514795) (lf 6125039689778361270292) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 8191210140623480274976) (lf 10000375941)) (node (lf 10846928735012546469922) (lf 1117012563684425818) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 14698537163) (lf 1144030862041055272) (lf 14698537163) (lf 14698537163)) (node (lf 1108016365720617126) (lf 9150666044325327929434) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1433759) (lf 3408249) (lf 1071975470918910040) (lf 1433759)) (node (lf 7449600047) (lf 1080958476085461016) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353681) (lf 9150539918246993887276) (lf 132506252353681) (lf 132506252353681)) (node (lf 110621361578709332567638062) (lf 134702523744288) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 18143619768341) (lf 1026906486007955484) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642742935) (lf 7822194192156302082076) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691792317210304249880) (lf 1117012562409111604) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 8523800679) (lf 6125012663782550487052) (lf 8523800679) (lf 8523800679))) (node (node (lf 12819095703) (lf 125351036878859) (lf 12819095703) (lf 12819095703)) (node (lf 106115624272048) (lf 9371954881531346681884) (lf 106115624272048) (lf 106115624272048)) (node (lf 53332690018385) (lf 9371999937318829768768) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211535) (lf 8781397857995132813332) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1188989886728962052) (lf 3293521) (lf 855785095276511268) (lf 1188989886728962052)) (node (lf 3288670245) (lf 1053968763756265483) (lf 3288670245) (lf 3288670245)) (node (lf 15906463885) (lf 1144046255204073512) (lf 15906463885) (lf 15906463885)) (node (lf 8120999977) (lf 9150666050922397696102) (lf 8120999977) (lf 8120999977))) (node (node (lf 11879456909) (lf 126452897726475) (lf 8191291226307494019142) (lf 11879456909)) (node (lf 62125695672361) (lf 105557948629016) (lf 62125695672361) (lf 62125695672361)) (node (lf 48933972254741) (lf 9371972904725949218860) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203773485231) (lf 134702523793446) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 120407060603027) (lf 9060286504) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819259547) (lf 1035913683047710748) (lf 12819259547) (lf 12819259547)) (node (lf 121510733373595) (lf 1080992560946430004) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905708437720) (lf 7453205258689818394636) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 87046201075363972919787536) (lf 1080963973643681803) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8338874188302428700867) (lf 819749693805658152) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890961569) (lf 1026943867054456904) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195163) (lf 8781587009179482718228) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548883) (lf 3244331) (lf 7010483408616565243930) (lf 548883)) (node (lf 12013838499) (lf 126452897726536) (lf 12013838499) (lf 12013838499)) (node (lf 1468229558448218178) (lf 131948911951912) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 15772442819) (lf 1144050653250650184) (lf 15772442819) (lf 15772442819))) (node (node (lf 11611021453) (lf 3440993) (lf 972878685722574886) (lf 11611021453)) (node (lf 24741897609229) (lf 864776894657298456) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 8633895976193365557292) (lf 6375989323) (lf 6375989323)) (node (lf 129207851638955) (lf 1103503963892465676) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1220629) (lf 125353386082328) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 1026943867054456856) (lf 3691421747) (lf 3691421747)) (node (lf 14967054487) (lf 1008911876090232884) (lf 14967054487) (lf 14967054487)) (node (lf 1085498367919390896) (lf 1103503967650562116) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 121506572230797) (lf 94562832187403) (lf 121506572230797) (lf 121506572230797)) (node (lf 96114251527134608588390430) (lf 9371810766343270563868) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1826911) (lf 1008911876090298432) (lf 1826911) (lf 1826911)) (node (lf 140204243140798) (lf 7674521155976508391444) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1597587) (lf 3162431) (lf 828753601639006240) (lf 1597587)) (node (lf 125905692565637) (lf 1117009263874179083) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436416069) (lf 123151745351720) (lf 5436416069) (lf 5436416069)) (node (lf 61029808136231) (lf 9371999948313946046548) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9961593105864873607178) (lf 3260783) (lf 7674737344151785357360) (lf 9961593105864873607178)) (node (lf 1062944631225090188) (lf 125351036780568) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192777) (lf 1026915279751938092) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 134702523662358) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 864776899422322716) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578662) (lf 954848888546983964) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108007568218308758) (lf 981901273039798324) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2023603) (lf 7010429357724455305228) (lf 2023603) (lf 2023603))) (node (node (lf 4228112411) (lf 9060286516) (lf 4228112411) (lf 4228112411)) (node (lf 140200551833775) (lf 9150539909450900865052) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101321375) (lf 8412697187890150195264) (lf 15101321375) (lf 15101321375)) (node (lf 3211529) (lf 7231844334202947633172) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3260743) (lf 8191237162221244547104) (lf 13221666949)) (node (lf 10847144912193109418018) (lf 1035951068658057312) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15772377291) (lf 1026943867054456872) (lf 15772377291) (lf 15772377291)) (node (lf 6913040457) (lf 9150612004428334268512) (lf 6913040457) (lf 6913040457))) (node (node (lf 1187857) (lf 3539321) (lf 7674737355146901635140) (lf 1187857)) (node (lf 16040468655) (lf 105557411659800) (lf 16040468655) (lf 16040468655)) (node (lf 5704933443) (lf 8634058105779951190060) (lf 5704933443) (lf 5704933443)) (node (lf 140203907735787) (lf 1103500666699710496) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5972893719) (lf 1080949679992307723) (lf 5972893719) (lf 5972893719)) (node (lf 9076653869361651925142) (lf 8486276978811053899804) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711950553) (lf 1080987063388209204) (lf 16711950553) (lf 16711950553)) (node (lf 16712130791) (lf 7010456379322219577356) (lf 16712130791) (lf 16712130791))) (node (node (lf 1318945) (lf 128649974415371) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 9371972895929856196636) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315920) (lf 1026937269984591944) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326223) (lf 936849887495585812) (lf 3326223) (lf 3326223)))) (node (node (node (lf 221195) (lf 3424597) (lf 7674728330355460833316) (lf 221195)) (node (lf 1400875) (lf 1117019160754192486) (lf 1400875) (lf 1400875)) (node (lf 14832771213) (lf 94562832252972) (lf 14832771213) (lf 14832771213)) (node (lf 7583899689) (lf 9372063010803357253738) (lf 7583899689) (lf 7583899689))) (node (node (lf 14027202705) (lf 9060024344) (lf 8781650092559614853200) (lf 14027202705)) (node (lf 91882494649641645491159056) (lf 119852807815192) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1531272257522401300) (lf 9150638997438796218412) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 9372026984762366017710) (lf 134702523826218) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14698111123) (lf 123151745089547) (lf 14698111123) (lf 14698111123)) (node (lf 12752142490) (lf 1144000075715215388) (lf 12752142490) (lf 12752142490)) (node (lf 120410684874907) (lf 1144046255204073524) (lf 120410684874907) (lf 120410684874907)) (node (lf 2007277) (lf 7969741114352389636108) (lf 2007277) (lf 2007277))) (node (node (lf 106113677893777) (lf 105562176553024) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042054213) (lf 981879282806915112) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013431976714764448) (lf 1117015860944044104) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326235) (lf 7969714098252183502870) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1138821) (lf 3211569) (lf 7969714100451206758426) (lf 1138821)) (node (lf 15235080355) (lf 136348502523976) (lf 15235080355) (lf 15235080355)) (node (lf 15503843527) (lf 954863182198259752) (lf 15503843527) (lf 15503843527)) (node (lf 6778560549) (lf 9150566961834990714964) (lf 6778560549) (lf 6778560549))) (node (node (lf 11611119757) (lf 3375461) (lf 7674737338654227218470) (lf 11611119757)) (node (lf 97318390292645) (lf 1008892084880637976) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 864785691287486508) (lf 7449862223) (lf 7449862223)) (node (lf 1062978719843958954) (lf 1103472078591655956) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 46732801155093) (lf 131950455947288) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388643) (lf 1117018059967332376) (lf 12282388643) (lf 12282388643)) (node (lf 14967005383) (lf 1080969471201902644) (lf 14967005383) (lf 14967005383)) (node (lf 974931) (lf 1103500669249847366) (lf 974931) (lf 974931))) (node (node (lf 121506572181645) (lf 981879282806915083) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575583) (lf 1026906483658915868) (lf 12953575583) (lf 12953575583)) (node (lf 69825498701903) (lf 1080969471201968192) (lf 69825498701903) (lf 69825498701903)) (node (lf 3187075) (lf 6051225691885624573972) (lf 3187075) (lf 3187075)))) (node (node (node (lf 106501) (lf 3326271) (lf 7305676353091263610912) (lf 106501)) (node (lf 125355399856260) (lf 1008926169741606923) (lf 125355399856260) (lf 125355399856260)) (node (lf 663625) (lf 131948912115752) (lf 663625) (lf 663625)) (node (lf 135805726941383) (lf 8855446081551400173658) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433745) (lf 3457393) (lf 936856486981271620) (lf 1433745)) (node (lf 3288719399) (lf 94561490010136) (lf 3288719399) (lf 3288719399)) (node (lf 101553901350691461298454544) (lf 1116987273641525292) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856897071) (lf 1103500666028621846) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1252017190694215698) (lf 85771235688476) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 101717107957927) (lf 1035913683047612444) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332377) (lf 1053958868151468084) (lf 53332287332377) (lf 53332287332377)) (node (lf 1108019663920054450) (lf 7674512144379207122956) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 6375858207) (lf 116553870114827) (lf 6375858207) (lf 6375858207)) (node (lf 35738356162593) (lf 8634058096983858167836) (lf 35738356162593) (lf 35738356162593)) (node (lf 17114587355) (lf 9371927879724791709760) (lf 17114587355) (lf 17114587355)) (node (lf 3326217) (lf 7969714097152671875092) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1368199) (lf 3195211) (lf 6494001601647080685604) (lf 1368199)) (node (lf 1035923583015338118) (lf 1117015860944044043) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027415749) (lf 1080989262411497512) (lf 14027415749) (lf 14027415749)) (node (lf 7584145449) (lf 9150666047623862812768) (lf 7584145449) (lf 7584145449))) (node (node (lf 5435957261) (lf 3359103) (lf 7969930296323065118788) (lf 5435957261)) (node (lf 12819226791) (lf 123151745187864) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 8412724198492798189612) (lf 14295916691) (lf 14295916691)) (node (lf 132507192058063) (lf 1103486373316771876) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10330573015638421454868) (lf 1116978478823964700) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 136902151184567) (lf 9371720694350722990108) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909905995) (lf 1053967664244621364) (lf 52232909905995) (lf 52232909905995)) (node (lf 2089207) (lf 7969687071156861091852) (lf 2089207) (lf 2089207))) (node (node (lf 35736342732825) (lf 136347495333899) (lf 35736342732825) (lf 35736342732825)) (node (lf 13356277955) (lf 9371981903129110954012) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401054597152) (lf 1117009263874179144) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162391) (lf 7305793440084505690132) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1269899) (lf 3277145) (lf 8781587017975575740452) (lf 1269899)) (node (lf 11745468587) (lf 1117021358502264843) (lf 11745468587) (lf 11745468587)) (node (lf 1062970472298791108) (lf 1026915279751774252) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 61030076604459) (lf 1103469879031496716) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1812111379) (lf 9060122648) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607919) (lf 128649974579224) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510599237781) (lf 9372062976718496792620) (lf 121510599237781) (lf 121510599237781)) (node (lf 9372022478413690945710) (lf 1103500667773452336) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 18143888236557) (lf 126452897726504) (lf 18143888236557) (lf 18143888236557)) (node (lf 532533) (lf 8855256896282189807644) (lf 532533) (lf 532533)) (node (lf 990912328639266970) (lf 1035927976699035702) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2089087) (lf 972878683977744396) (lf 2089087) (lf 2089087))) (node (node (lf 864779649745649808) (lf 1035933474257109003) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 11953940565910847266820) (lf 1080958476085461032) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1859683) (lf 1080989262411497544) (lf 1859683) (lf 1859683)) (node (lf 3244321) (lf 828753600967917590) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 155653) (lf 3211559) (lf 972878684648833046) (lf 155653)) (node (lf 1008911880453062800) (lf 116557561364552) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14295801989) (lf 4832264232) (lf 14295801989) (lf 14295801989)) (node (lf 15504023779) (lf 1117019159478976584) (lf 15504023779) (lf 15504023779))) (node (node (lf 9887580933094851559428) (lf 3490139) (lf 828759099599880230) (lf 9887580933094851559428)) (node (lf 15771984035) (lf 1144046255204073483) (lf 15771984035) (lf 15771984035)) (node (lf 1062970472298741900) (lf 1144008871808237612) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 1630361895557480490) (lf 134702523580428) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14161191059) (lf 9328721944) (lf 14161191059) (lf 14161191059)) (node (lf 864788446912544912) (lf 1008922871206674456) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9003002017000365523092) (lf 1035927976698888244) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7583965233) (lf 134704671424600) (lf 7583965233) (lf 7583965233))) (node (node (lf 2214830101) (lf 136348770959400) (lf 2214830101) (lf 2214830101)) (node (lf 368669) (lf 8043645193033766928412) (lf 368669) (lf 368669)) (node (lf 14832853149) (lf 8855464076158700388406) (lf 14832853149) (lf 14832853149)) (node (lf 1720444884026638398) (lf 7969885229540465754124) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 1204359) (lf 3391797) (lf 7674737332057157451802) (lf 1204359)) (node (lf 29140078370853) (lf 1008922871206674443) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933703852103) (lf 981890277923356712) (lf 48933703852103) (lf 48933703852103)) (node (lf 9003074083391570215076) (lf 9150611997831264501844) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 647185) (lf 3391851) (lf 972878685991010346) (lf 647185)) (node (lf 97318390243469) (lf 1144000075715018776) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 8486367059599694495788) (lf 13893198023) (lf 13893198023)) (node (lf 15906726061) (lf 1103490770289606676) (lf 15906726061) (lf 15906726061))) (node (node (lf 117108525670533) (lf 85771235426332) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557072917) (lf 1117024657037197336) (lf 3557072917) (lf 3557072917)) (node (lf 16577716375) (lf 123151745351732) (lf 16577716375) (lf 16577716375)) (node (lf 1666396739890462770) (lf 5682263784414951669772) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 990879889489035404) (lf 1116987274648551468) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 140200686117039) (lf 1144000075715379228) (lf 140200686117039) (lf 140200686117039)) (node (lf 12913288357932668928030) (lf 8412670166292385923136) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3318163) (lf 7969687075554907602964) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 999900283084193824) (lf 2483134469)) (node (lf 56628540153895) (lf 1080983764853276683) (lf 56628540153895) (lf 56628540153895)) (node (lf 12175328513094792527882) (lf 1026937269984591912) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1108016365720846502) (lf 8855491117547673960538) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1302663) (lf 3506547) (lf 972888582535184458) (lf 1302663)) (node (lf 7449468971) (lf 1008900880973791256) (lf 7449468971) (lf 7449468971)) (node (lf 16175079633) (lf 8486457131592242069548) (lf 16175079633) (lf 16175079633)) (node (lf 69826438291503) (lf 1103492969715548186) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12282159251) (lf 981870490002604060) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669479) (lf 774704901304713244) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287234073) (lf 1035947767908483124) (lf 53332287234073) (lf 53332287234073)) (node (lf 8523817079) (lf 7969669056758351577100) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671579287) (lf 123154362794036) (lf 10671579287) (lf 10671579287)) (node (lf 106115691323553) (lf 8634085118581622439964) (lf 106115691323553) (lf 106115691323553)) (node (lf 17114587295) (lf 9371972915721065496640) (lf 17114587295) (lf 17114587295)) (node (lf 3293453) (lf 6494001592850987663380) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1188972293469110276) (lf 3211601) (lf 7010555471708161441828) (lf 1188972293469110276)) (node (lf 3288670247) (lf 1117018059967332363) (lf 3288670247) (lf 3288670247)) (node (lf 15906463941) (lf 1144040757645852712) (lf 15906463941) (lf 15906463941)) (node (lf 7584129097) (lf 9371999957110039068772) (lf 7584129097) (lf 7584129097))) (node (node (lf 5436088337) (lf 3506559) (lf 7969903275824812474438) (lf 5436088337)) (node (lf 35737416622121) (lf 136347495333912) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698569875) (lf 8634103141776224976940) (lf 14698569875) (lf 14698569875)) (node (lf 131407411994831) (lf 1103500666968145956) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10671595675) (lf 9328558120) (lf 10671595675) (lf 10671595675)) (node (lf 136352328261814) (lf 981870486713958428) (lf 136352328261814) (lf 136352328261814)) (node (lf 1558295504352788506) (lf 1080990361923141684) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2039929) (lf 7010483400919983849484) (lf 2039929) (lf 2039929))) (node (node (lf 87045020344130017658339344) (lf 1026920777309929483) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15235342531) (lf 9372026939125384740892) (lf 15235342531) (lf 15235342531)) (node (lf 123710025179297) (lf 1080983764853276744) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326231) (lf 8191246162823429537812) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 286731) (lf 3326247) (lf 8191246163922941165590) (lf 286731)) (node (lf 2886000675) (lf 123151745351691) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 125351036878888) (lf 1630279) (lf 1630279)) (node (lf 15772475619) (lf 1144042956669141064) (lf 15772475619) (lf 15772475619))) (node (node (lf 9731940485) (lf 3342687) (lf 891813892429758502) (lf 9731940485)) (node (lf 3288703019) (lf 774704900767711256) (lf 3288703019) (lf 3288703019)) (node (lf 6376005711) (lf 8264961094718503436332) (lf 6376005711) (lf 6376005711)) (node (lf 131407411962059) (lf 1103492968776024076) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 12013756563) (lf 119856096296984) (lf 12013756563) (lf 12013756563)) (node (lf 1080969475564880016) (lf 1117009263874179096) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14564352151) (lf 105557948629044) (lf 14564352151) (lf 14564352151)) (node (lf 132507057660081) (lf 1103490773510832196) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88521223397517) (lf 94561490010123) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823350956063) (lf 8633941003393546321948) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810645) (lf 9371999931821271629878) (lf 1810645) (lf 1810645)) (node (lf 140203773386943) (lf 6124994653782087483412) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1335435) (lf 3408183) (lf 7305649331493499338784) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 1053958868151468043) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 598087) (lf 1144019866924613672) (lf 598087) (lf 598087)) (node (lf 7449927719) (lf 9150621005030519259220) (lf 7449927719) (lf 7449927719))) (node (node (lf 385055) (lf 3539307) (lf 7305766433879904206896) (lf 385055)) (node (lf 792728653582860428) (lf 4832165912) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714439) (lf 9371810775139363586092) (lf 16040714439) (lf 16040714439)) (node (lf 1941733) (lf 1103512760522489876) (lf 1941733) (lf 1941733))) (node (node (lf 116558232961156) (lf 85770967089180) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638307680279) (lf 819740897712603164) (lf 34638307680279) (lf 34638307680279)) (node (lf 1108007568621060246) (lf 131948912115764) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2007219) (lf 6272559594774731063308) (lf 2007219) (lf 2007219))) (node (node (lf 4228128799) (lf 100064618266676) (lf 4228128799) (lf 4228128799)) (node (lf 17114325175) (lf 8486457122796149047324) (lf 17114325175) (lf 17114325175)) (node (lf 123710025195679) (lf 9150539929242110165056) (lf 123710025195679) (lf 123710025195679)) (node (lf 3547567) (lf 6493974571253223391252) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 7305793446681575456800) (lf 11074117765)) (node (lf 10847144907794660253730) (lf 1144034161180262490) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 15772278987) (lf 1053962166686400552) (lf 15772278987) (lf 15772278987)) (node (lf 9076870067985174806694) (lf 9372026973210245202010) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695903) (lf 3424633) (lf 7969876249829001691198) (lf 1695903)) (node (lf 11879702699) (lf 1116987273641295896) (lf 11879702699) (lf 11879702699)) (node (lf 1080987069898670224) (lf 9371900847131911159852) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 110621361578709332299202606) (lf 1103489671583268896) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1677910037) (lf 1026906483658555403) (lf 1677910037) (lf 1677910037)) (node (lf 135802505322647) (lf 8043555121041219354652) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691900403601361141784) (lf 1026943867054456884) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 8523800631) (lf 6272586616372495335436) (lf 8523800631) (lf 8523800631))) (node (node (lf 14966579351) (lf 125353654517812) (lf 14966579351) (lf 14966579351)) (node (lf 106115624272032) (lf 8634103132980131954716) (lf 106115624272032) (lf 106115624272032)) (node (lf 53332690018337) (lf 9372026958916594040896) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244303) (lf 7231916391796985692180) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1188989886728962064) (lf 3342673) (lf 7674701308757696561188) (lf 1188989886728962064)) (node (lf 3288670245) (lf 1080990361923141643) (lf 3288670245) (lf 3288670245)) (node (lf 14832771269) (lf 1144050653250650152) (lf 14832771269) (lf 14832771269)) (node (lf 6778593321) (lf 9372026979807314968678) (lf 6778593321) (lf 6778593321))) (node (node (lf 14026940557) (lf 85770966892568) (lf 8191327255104513048646) (lf 14026940557)) (node (lf 62126769446953) (lf 1053947873035026456) (lf 62126769446953) (lf 62126769446953)) (node (lf 1531272257522516036) (lf 8855473077860397006892) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 140203773452495) (lf 1103490771497566246) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14698127515) (lf 9328721960) (lf 14698127515) (lf 14698127515)) (node (lf 12819194011) (lf 1053928081825628188) (lf 12819194011) (lf 12819194011)) (node (lf 122610245066955) (lf 1117021358502264884) (lf 122610245066955) (lf 122610245066955)) (node (lf 136905708437688) (lf 7969714092754625363980) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 106113677910173) (lf 1116992772206690358) (lf 106113677910173) (lf 106113677910173)) (node (lf 1613893) (lf 864785690750451752) (lf 1613893) (lf 1613893)) (node (lf 123709890896033) (lf 1035951066443415624) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244315) (lf 8781650059574266019860) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548899) (lf 3309867) (lf 7231844337501482516506) (lf 548899)) (node (lf 15235063971) (lf 126450682888203) (lf 15235063971) (lf 15235063971)) (node (lf 1468229558850879559) (lf 136347495333928) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 15772442787) (lf 8412697198885266473044) (lf 15772442787) (lf 15772442787))) (node (node (lf 95118293049477) (lf 3490145) (lf 999900283486847014) (lf 95118293049477)) (node (lf 26941055082509) (lf 85766739034136) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 8855256905078282829868) (lf 7449731147) (lf 7449731147)) (node (lf 1071986469458690250) (lf 1103512759985618956) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 46732801122323) (lf 126452897726488) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691405347) (lf 1053965465221333016) (lf 3691405347) (lf 3691405347)) (node (lf 16577667271) (lf 1026926274868150324) (lf 16577667271) (lf 16577667271)) (node (lf 132507124760752) (lf 1103512763743715396) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 88521223348365) (lf 954857688062918700) (lf 88521223348365) (lf 88521223348365)) (node (lf 11732696719070564040734) (lf 954848888547246108) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 53332690034767) (lf 1026926274868215872) (lf 53332690034767) (lf 53332690034767)) (node (lf 140203706269886) (lf 7969669061156398088212) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1597603) (lf 3244351) (lf 7231871362397781671968) (lf 1597603)) (node (lf 94569074278532) (lf 1117009265149542484) (lf 94569074278532) (lf 94569074278532)) (node (lf 5973286981) (lf 125351037042728) (lf 5973286981) (lf 5973286981)) (node (lf 131407143526599) (lf 9150666041026793046100) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187979) (lf 3285391) (lf 7969885249331675054128) (lf 1187979)) (node (lf 1062946280693858444) (lf 126450682626072) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396644407632502259728) (lf 1035922479140896812) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 62129856929895) (lf 1103489670912180246) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 30238247673875) (lf 864776894657298443) (lf 30238247673875) (lf 30238247673875)) (node (lf 11437512784544503578646) (lf 981870486713860124) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777753) (lf 1008922871206674484) (lf 1777753) (lf 1777753)) (node (lf 1859795) (lf 7231790286609372577804) (lf 1859795) (lf 1859795))) (node (node (lf 6375596059) (lf 4832264203) (lf 6375596059) (lf 6375596059)) (node (lf 140200551833759) (lf 9371900838335818137628) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202833862863) (lf 8634058116775067467840) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227913) (lf 7305631310497920057364) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221798021) (lf 3293511) (lf 8781532972581023940640) (lf 13221798021)) (node (lf 127005875298467) (lf 1035951066443415563) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314800843) (lf 1035951066443415592) (lf 129207314800843) (lf 129207314800843)) (node (lf 6913040425) (lf 8855473106447699329120) (lf 6913040425) (lf 6913040425))) (node (node (lf 139277) (lf 3187075) (lf 7969885260326791331908) (lf 139277)) (node (lf 11745452199) (lf 4832264216) (lf 11745452199) (lf 11745452199)) (node (lf 1745107) (lf 8855419034664868462636) (lf 1745107) (lf 1745107)) (node (lf 132507192090831) (lf 1103473179177041956) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2214797333) (lf 1080949681804935196) (lf 2214797333) (lf 2214797333)) (node (lf 9076626847213796245654) (lf 8633850931400998748188) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136904298930389) (lf 1117015860944044084) (lf 136904298930389) (lf 136904298930389)) (node (lf 2040055) (lf 7231817308207136849932) (lf 2040055) (lf 2040055))) (node (node (lf 35736342749213) (lf 131948911951883) (lf 35736342749213) (lf 35736342749213)) (node (lf 4765294659) (lf 8634112140179386712092) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457315872) (lf 1035944469373550664) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3195157) (lf 972878684514615316) (lf 3195157) (lf 3195157)))) (node (node (node (lf 352267) (lf 3473749) (lf 8191237164420267802660) (lf 352267)) (node (lf 10994466657705893576714) (lf 1144040757645852683) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 15906513037) (lf 954857684640104492) (lf 15906513037) (lf 15906513037)) (node (lf 8120770601) (lf 1103463281961631756) (lf 8120770601) (lf 8120770601))) (node (node (lf 936845490254913676) (lf 2684551179) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 91882494649641645356941328) (lf 123151745351704) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 119311307530389) (lf 9371999926323713490988) (lf 119311307530389) (lf 119311307530389)) (node (lf 8855513644349823500462) (lf 1103489672254357546) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 8043492070650799079562) (lf 123154631229480) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12752076954) (lf 7084369465202851627036) (lf 12752076954) (lf 12752076954)) (node (lf 999920078253867210) (lf 1144050653250650164) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 2007261) (lf 7969759128750899150860) (lf 2007261) (lf 2007261))) (node (node (lf 123705863938193) (lf 105557948629003) (lf 123705863938193) (lf 123705863938193)) (node (lf 55531042021381) (lf 1008900880973791272) (lf 55531042021381) (lf 55531042021381)) (node (lf 1013431976714698912) (lf 1144037459110920264) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3391773) (lf 6493992586751244533782) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3244337) (lf 6493992588950267789338) (lf 1204357)) (node (lf 12013887651) (lf 136348770959432) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177349128326) (lf 1026920777309929512) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1603336999258325028) (lf 8412724220483030745172) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 6346382602072256233604) (lf 3391845) (lf 7969885243834116915238) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 1026906483658555416) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 7822284272944942678060) (lf 14027448523) (lf 14027448523)) (node (lf 1071985919098699946) (lf 1103478675661520916) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 46732801187861) (lf 136348502523928) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388627) (lf 1144039658134208536) (lf 12282388627) (lf 12282388627)) (node (lf 14967005335) (lf 1116998268757737524) (lf 14967005335) (lf 14967005335)) (node (lf 974899) (lf 1103503967784779846) (lf 974899) (lf 974899))) (node (node (lf 720662262378037388) (lf 1026915279751708683) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 17114341567) (lf 1035913683047874588) (lf 17114341567) (lf 17114341567)) (node (lf 69825498701855) (lf 1116998268757803072) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195139) (lf 6125012668180596998164) (lf 3195139) (lf 3195139)))) (node (node (node (lf 172037) (lf 3350935) (lf 7305703374689027883040) (lf 172037)) (node (lf 125355869642884) (lf 1026940568519524363) (lf 125355869642884) (lf 125355869642884)) (node (lf 729161) (lf 136347495497768) (lf 729161) (lf 729161)) (node (lf 135805726941351) (lf 8855464095949909688410) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695889) (lf 3482023) (lf 1071964475802632260) (lf 1695889)) (node (lf 4228259887) (lf 819749693805658136) (lf 4228259887) (lf 4228259887)) (node (lf 12396716473473078722576) (lf 1144008871808401452) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 69826572574799) (lf 1103475377529241626) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1252030384833749010) (lf 954848891969896476) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 101717107957911) (lf 1053928081825529884) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426865737) (lf 1080980466318344244) (lf 66526426865737) (lf 66526426865737)) (node (lf 2040053) (lf 7969660049559096819724) (lf 2040053) (lf 2040053))) (node (node (lf 10805829787) (lf 116557561364532) (lf 10805829787) (lf 10805829787)) (node (lf 4362477601) (lf 8855419025868775440412) (lf 4362477601) (lf 4362477601)) (node (lf 14967070879) (lf 8634085138372831739968) (lf 14967070879) (lf 14967070879)) (node (lf 3178765) (lf 8191075026037589147668) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1630343) (lf 3244363) (lf 828753601907441700) (lf 1630343)) (node (lf 1035927981061849222) (lf 1117015862219309152) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14832771275) (lf 1117018059967332392) (lf 14832771275) (lf 14832771275)) (node (lf 8121016393) (lf 9372063005305799114848) (lf 8121016393) (lf 8121016393))) (node (node (lf 270353) (lf 3383707) (lf 8191291225207982391364) (lf 270353)) (node (lf 16040452263) (lf 125351036878872) (lf 16040452263) (lf 16040452263)) (node (lf 1794259) (lf 8634085127377715462188) (lf 1794259) (lf 1794259)) (node (lf 132507192058031) (lf 1103489671851704356) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1269787) (lf 1144000075715018763) (lf 1269787) (lf 1269787)) (node (lf 12886417590) (lf 819740897712701468) (lf 12886417590) (lf 12886417590)) (node (lf 52232909840411) (lf 1080989262411497524) (lf 52232909840411) (lf 52232909840411)) (node (lf 17114783927) (lf 8191048000041778364428) (lf 17114783927) (lf 17114783927))) (node (node (lf 53328528777241) (lf 136348770959412) (lf 53328528777241) (lf 53328528777241)) (node (lf 13624713411) (lf 8855491083462813499420) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212121) (lf 1144030862041055304) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211543) (lf 7969876226739257507860) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1400971) (lf 3359067) (lf 8191327236412815376420) (lf 1400971)) (node (lf 11611234467) (lf 1144042957273284714) (lf 11611234467) (lf 11611234467)) (node (lf 990906280788394124) (lf 1035922479140732972) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 58830516477995) (lf 1103472078054785036) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1812127763) (lf 9328558104) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766673) (lf 131948912115736) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307415701) (lf 864791188308672564) (lf 119311307415701) (lf 119311307415701)) (node (lf 1974385) (lf 134702926594110) (lf 1974385) (lf 1974385))) (node (node (lf 2214830107) (lf 126453166161960) (lf 2214830107) (lf 2214830107)) (node (lf 532525) (lf 9150404801462079504412) (lf 532525) (lf 532525)) (node (lf 999919527894007962) (lf 1080963973643829302) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 69826438225983) (lf 7969849200743446724620) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1008894837821505680) (lf 1116998268757737483) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14295802051) (lf 1116987273641295912) (lf 14295802051) (lf 14295802051)) (node (lf 7181475939) (lf 1117018059967332424) (lf 7181475939) (lf 7181475939)) (node (lf 3277089) (lf 7305658333195195957270) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 286725) (lf 3227943) (lf 7305793441184017317910) (lf 286725)) (node (lf 1335331) (lf 119855827861576) (lf 1335331) (lf 1335331)) (node (lf 15369543813) (lf 116553870114856) (lf 15369543813) (lf 15369543813)) (node (lf 15772459235) (lf 1144040757645852744) (lf 15772459235) (lf 15772459235))) (node (node (lf 9887652990688889487364) (lf 3162463) (lf 7674638259462424887334) (lf 9887652990688889487364)) (node (lf 8633859947400709554314) (lf 1144050653854679160) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1695823) (lf 7084369473998944649260) (lf 1695823) (lf 1695823)) (node (lf 13355938164155175485482) (lf 1103486371706159116) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 10403111059) (lf 116557292929048) (lf 10403111059) (lf 10403111059)) (node (lf 1080969475564880044) (lf 1026937269984591896) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9003002018649834291348) (lf 1053942375476805684) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1657386792661942320) (lf 134705074077790) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1946329101) (lf 139646432772107) (lf 1946329101) (lf 1946329101)) (node (lf 1564735) (lf 8265006121918684200988) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 9371972910223507357750) (lf 15101305045) (lf 15101305045)) (node (lf 140204310388959) (lf 8781587004781436207116) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1335431) (lf 3424565) (lf 6125057710773940551712) (lf 1335431)) (node (lf 55528357437477) (lf 1026937269984591883) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436416071) (lf 1008911876090232872) (lf 5436416071) (lf 5436416071)) (node (lf 1099008066820014244) (lf 9371972926716181774420) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 253963) (lf 3441003) (lf 7969876238833885413418) (lf 253963)) (node (lf 130304007577765) (lf 94560953106456) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972619) (lf 8633941012189639344172) (lf 14966972619) (lf 14966972619)) (node (lf 16175177957) (lf 1103496267847827476) (lf 16175177957) (lf 16175177957))) (node (node (lf 85771907383428) (lf 774704906874748956) (lf 85771907383428) (lf 85771907383428)) (node (lf 1387137825643986964) (lf 1144050653250650136) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16577519767) (lf 125351037042740) (lf 16577519767) (lf 16577519767)) (node (lf 2023669) (lf 5903624713299868942348) (lf 2023669) (lf 2023669))) (node (node (lf 1302559) (lf 1116987273641295883) (lf 1302559) (lf 1302559)) (node (lf 140200686117023) (lf 8043735265026314502172) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101321435) (lf 8486457142587358347328) (lf 15101321435) (lf 15101321435)) (node (lf 3350935) (lf 8781343814799604269076) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 1071957877122252832) (lf 4630618117)) (node (lf 56628540137507) (lf 1117012563415990362) (lf 56628540137507) (lf 56628540137507)) (node (lf 99740291233317385788735498) (lf 1080980466318344232) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071983720075411622) (lf 9150639022727563657306) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1433735) (lf 3252619) (lf 972891881070067792) (lf 1433735)) (node (lf 4228243495) (lf 1026915279751708696) (lf 4228243495) (lf 4228243495)) (node (lf 15101206673) (lf 8634031084182186917932) (lf 15101206673) (lf 15101206673)) (node (lf 110621361578709332567834670) (lf 1103472079396962336) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 12282224791) (lf 1008892087498440732) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841239) (lf 7084324429206577840156) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769369) (lf 1053962166686400564) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121147495) (lf 5903651734897633214476) (lf 8121147495) (lf 8121147495))) (node (node (lf 12819095707) (lf 123151745187851) (lf 12819095707) (lf 12819095707)) (node (lf 106115288670369) (lf 8855446047466539712540) (lf 106115288670369) (lf 106115288670369)) (node (lf 9371954918371161129118) (lf 9150620994035402981440) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326221) (lf 828753600833699860) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1188989885655154692) (lf 3244369) (lf 7674638258362913259556) (lf 1188989885655154692)) (node (lf 3288670247) (lf 1117018061242564708) (lf 3288670247) (lf 3288670247)) (node (lf 13624713357) (lf 1144042956669141032) (lf 13624713357) (lf 13624713357)) (node (lf 7584129065) (lf 9150666049822886068324) (lf 7584129065) (lf 7584129065))) (node (node (lf 5436219409) (lf 85770966892555) (lf 8191264204709729747014) (lf 5436219409)) (node (lf 62126769446959) (lf 139646432870424) (lf 62126769446959) (lf 62126769446959)) (node (lf 1744981) (lf 8855464070661142249516) (lf 1744981) (lf 1744981)) (node (lf 131407411994799) (lf 1103503965503078436) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 120407194837147) (lf 100059182333963) (lf 120407194837147) (lf 120407194837147)) (node (lf 16644571321) (lf 1008892084880834588) (lf 16644571321) (lf 16644571321)) (node (lf 122610379350219) (lf 1117019159478976564) (lf 122610379350219) (lf 122610379350219)) (node (lf 206716307161176) (lf 7231844329804901122060) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 87046200935750735069642768) (lf 1035927978913873974) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161633475) (lf 9372062967922403770396) (lf 14161633475) (lf 14161633475)) (node (lf 123710025113761) (lf 1117012562409111624) (lf 123710025113761) (lf 123710025113761)) (node (lf 3490073) (lf 8781541973183208931348) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 548875) (lf 3162411) (lf 6051252716781923729434) (lf 548875)) (node (lf 11208532131) (lf 125353386082376) (lf 11208532131) (lf 11208532131)) (node (lf 1468216364308684866) (lf 126450682724392) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 15504007363) (lf 1117024657037197384) (lf 15504007363) (lf 15504007363))) (node (node (lf 95118293082253) (lf 3375457) (lf 909828290939273254) (lf 95118293082253)) (node (lf 26941055131661) (lf 85765396856856) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 8412535047308448284716) (lf 7449747535) (lf 7449747535)) (node (lf 131407411962027) (lf 1103496267310956556) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14161240211) (lf 123154362794008) (lf 14161240211) (lf 14161240211)) (node (lf 1080969475564863632) (lf 1144030862041055256) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14967054535) (lf 954868679756480564) (lf 14967054535) (lf 14967054535)) (node (lf 132507124990160) (lf 1103496271069052996) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 121506840682651) (lf 819749699241558060) (lf 121506840682651) (lf 121506840682651)) (node (lf 69823216672815) (lf 8855301932278463594524) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832803997) (lf 954868679756546112) (lf 14832803997) (lf 14832803997)) (node (lf 140204243271902) (lf 828744804740546580) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 1597579) (lf 3424567) (lf 8781388857392947822624) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 1080980466318344203) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852101) (lf 116553870278696) (lf 48933703852101) (lf 48933703852101)) (node (lf 6912794663) (lf 8855491114249139077204) (lf 6912794663) (lf 6912794663))) (node (node (lf 647199) (lf 3162479) (lf 7305793455477668479024) (lf 647199)) (node (lf 1062946280693907620) (lf 116553870016536) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040845519) (lf 954857684640268332) (lf 16040845519) (lf 16040845519)) (node (lf 15906676909) (lf 1103472078725873686) (lf 15906676909) (lf 15906676909))) (node (node (lf 954848892909928580) (lf 85765396856843) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638307581975) (lf 864776894657396764) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108004269683425430) (lf 136347495497780) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2023651) (lf 6493920523659648335884) (lf 2023651) (lf 2023651))) (node (node (lf 6375612447) (lf 105562176487476) (lf 6375612447) (lf 6375612447)) (node (lf 17114325167) (lf 8634031075386093895708) (lf 17114325167) (lf 17114325167)) (node (lf 15101321423) (lf 9371900858127027437632) (lf 15101321423) (lf 15101321423)) (node (lf 3383707) (lf 828750302298767380) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 7674728328156437577760) (lf 13221601413)) (node (lf 10847144912192706764834) (lf 1144034160575987723) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 14698504387) (lf 1080983764853276712) (lf 14698504387) (lf 14698504387)) (node (lf 7584145509) (lf 8486529217773582450784) (lf 7584145509) (lf 7584145509))) (node (node (lf 1695919) (lf 3449251) (lf 7674737351848366751806) (lf 1695919)) (node (lf 11879702695) (lf 1144008871808172056) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 8265123224305089069100) (lf 1728595) (lf 1728595)) (node (lf 110621361574202983892762670) (lf 1103490771094913056) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 2214797335) (lf 1035913683047514123) (lf 2214797335) (lf 2214797335)) (node (lf 7010591510958326464662) (lf 8264916049926136627228) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272277) (lf 1035951066443415604) (lf 15101272277) (lf 15101272277)) (node (lf 7986798647) (lf 6493947545257412608012) (lf 7986798647) (lf 7986798647))) (node (node (lf 14966841503) (lf 126452897726516) (lf 14966841503) (lf 14966841503)) (node (lf 106115624206496) (lf 8855464061865049227292) (lf 106115624206496) (lf 106115624206496)) (node (lf 53332689952801) (lf 9372062987713613070400) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260687) (lf 8781442893991406600212) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1138699) (lf 3375445) (lf 7969849213937586257956) (lf 1138699)) (node (lf 335909) (lf 1117019160485757030) (lf 335909) (lf 335909)) (node (lf 15906513093) (lf 819749693805723692) (lf 15906513093) (lf 15906513093)) (node (lf 8121098313) (lf 9150666053121420951658) (lf 8121098313) (lf 8121098313))) (node (node (lf 11879587985) (lf 85763786211339) (lf 8781650087062056714310) (lf 11879587985)) (node (lf 91880723694654925561987088) (lf 1116998268757737496) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1531272257522515988) (lf 9150620983040286703660) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 140203773452463) (lf 1103503965637296166) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671579283) (lf 116557292929064) (lf 10671579283) (lf 10671579283)) (node (lf 12013887643) (lf 1080949679992504348) (lf 12013887643) (lf 12013887643)) (node (lf 122610245066907) (lf 1144042956669141044) (lf 122610245066907) (lf 122610245066907)) (node (lf 1121531563521802424) (lf 6493992581253686394892) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 123705863954589) (lf 1116992771199516683) (lf 123705863954589) (lf 123705863954589)) (node (lf 46734143692867) (lf 94562832187432) (lf 46734143692867) (lf 46734143692867)) (node (lf 123709622460577) (lf 1053965465221333064) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277083) (lf 828750302432985110) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 9518817198302440800260) (lf 3522861) (lf 7305631313796454940698) (lf 9518817198302440800260)) (node (lf 11476983971) (lf 128651921014856) (lf 11476983971) (lf 11476983971)) (node (lf 1468229558850871362) (lf 139646432870440) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 8634112179769926238370) (lf 8634058127770183745620) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10537246853) (lf 3514795) (lf 1071957877524906022) (lf 10537246853)) (node (lf 3288702989) (lf 954848888546885656) (lf 3288702989) (lf 3288702989)) (node (lf 6375989319) (lf 9150404810258172526636) (lf 6375989319) (lf 6375989319)) (node (lf 1071986469458690218) (lf 1103464382010146836) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 29139004497941) (lf 126450682494987) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691405331) (lf 1117015860944044056) (lf 3691405331) (lf 3691405331)) (node (lf 14564253847) (lf 1035933474257109044) (lf 14564253847) (lf 14564253847)) (node (lf 132506990543024) (lf 1103492972668338246) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 121506840682645) (lf 954857684640038923) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953575607) (lf 981870486714122268) (lf 12953575607) (lf 12953575607)) (node (lf 69825498701915) (lf 1035933474257174592) (lf 69825498701915) (lf 69825498701915)) (node (lf 1148553160883421374) (lf 8191029990041315360788) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 7158066364012550996100) (lf 3277119) (lf 7305658338692754096160) (lf 7158066364012550996100)) (node (lf 125355869642914) (lf 1144030862645379156) (lf 125355869642914) (lf 125355869642914)) (node (lf 598085) (lf 126450682888232) (lf 598085) (lf 598085)) (node (lf 131407143526567) (lf 9372062998708729348180) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187975) (lf 3309935) (lf 972881985465417790) (lf 1187975)) (node (lf 1433647) (lf 131948911853592) (lf 1433647) (lf 1433647)) (node (lf 12396716465226540187664) (lf 1053936877918814252) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 69826572574827) (lf 1103490770423824406) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 30238650343447) (lf 864776899690758172) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512780695877238806) (lf 1008892084880736284) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287332425) (lf 1026937269984591924) (lf 53332287332425) (lf 53332287332425)) (node (lf 1859763) (lf 7305577262904345001996) (lf 1859763) (lf 1859763))) (node (node (lf 4228112407) (lf 9328721972) (lf 4228112407) (lf 4228112407)) (node (lf 9371810785588483047582) (lf 8412697168098940895260) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 140202833862815) (lf 8855419045659984740416) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260681) (lf 7453205263087864905748) (lf 3260681) (lf 3260681)))) (node (node (node (lf 882795696851353733) (lf 3342663) (lf 7453376406470775062560) (lf 882795696851353733)) (node (lf 127005875364007) (lf 1053965465221333003) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314768067) (lf 1053965465221333032) (lf 129207314768067) (lf 129207314768067)) (node (lf 8121098343) (lf 9150639026026098540640) (lf 8121098343) (lf 8121098343))) (node (node (lf 2214731789) (lf 3219847) (lf 8191246189211708604484) (lf 2214731789)) (node (lf 12819226795) (lf 116553870114840) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 9150566939844758159404) (lf 14698586323) (lf 14698586323)) (node (lf 132507192090799) (lf 1103475378200330276) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5972893717) (lf 1116978478555529244) (lf 5972893717) (lf 5972893717)) (node (lf 9076653869361651826838) (lf 8855211860285916020764) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136354476007636) (lf 1144037459110920244) (lf 136354476007636) (lf 136354476007636)) (node (lf 16712130743) (lf 7305604284502109274124) (lf 16712130743) (lf 16712130743))) (node (node (lf 53328528793629) (lf 131950724382772) (lf 53328528793629) (lf 53328528793629)) (node (lf 5033730115) (lf 8855473069064303984668) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457250336) (lf 1053958868151468104) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227925) (lf 999900282278887444) (lf 3227925) (lf 3227925)))) (node (node (node (lf 614411) (lf 3490133) (lf 7674737337554715590692) (lf 614411)) (node (lf 90068884478223274941366282) (lf 1080992560946429963) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832672909) (lf 981879282806980652) (lf 14832672909) (lf 14832672909)) (node (lf 1925227) (lf 1103464381473275916) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 9328459800) (lf 1204243) (lf 1204243)) (node (lf 106114751783085) (lf 125351037042712) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112149942421) (lf 9150666019036560490540) (lf 117112149942421) (lf 117112149942421)) (node (lf 9372026984762365821102) (lf 1103489672657010736) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1286173) (lf 125353386082344) (lf 1286173) (lf 1286173)) (node (lf 11946770586) (lf 819740898920677404) (lf 11946770586) (lf 11946770586)) (node (lf 999920078253867162) (lf 864791188845625398) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1941725) (lf 7010555458514021908492) (lf 1941725) (lf 1941725))) (node (node (lf 123708011454621) (lf 105562444988480) (lf 123708011454621) (lf 123708011454621)) (node (lf 11953868501719538221060) (lf 1026915279751708712) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1013431976446263456) (lf 1035953265466703944) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3178785) (lf 8191093041535610290198) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1335429) (lf 3309873) (lf 828753601236353050) (lf 1335429)) (node (lf 15235113123) (lf 139647037456456) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 1080963973643681832) (lf 44535120453701) (lf 44535120453701)) (node (lf 125909316706469) (lf 8634085149367948017748) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 139275) (lf 3424613) (lf 8191246172719034187814) (lf 139275)) (node (lf 130304007577771) (lf 1035913683047514136) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448519) (lf 8043645201829859950636) (lf 14027448519) (lf 14027448519)) (node (lf 16175177963) (lf 134702523645972) (lf 16175177963) (lf 16175177963))) (node (node (lf 83417800140907063963435012) (lf 136347495104523) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466531) (lf 1117019159478976536) (lf 1466531) (lf 1466531)) (node (lf 14161600663) (lf 1144019866924613684) (lf 14161600663) (lf 14161600663)) (node (lf 811091) (lf 1103512763877933126) (lf 811091) (lf 811091))) (node (node (lf 990879889489084564) (lf 1035922479140667403) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115691372719) (lf 1053928081825792028) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825364451407) (lf 1144019866924679232) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227907) (lf 7010456383720266088468) (lf 3227907) (lf 3227907)))) (node (node (node (lf 303109) (lf 3408193) (lf 855785095008075808) (lf 303109)) (node (lf 1368103) (lf 1035947767908483083) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 139646433034280) (lf 1663051) (lf 1663051)) (node (lf 131407143297191) (lf 9371972930014716657754) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302667) (lf 3359091) (lf 936857586492899398) (lf 1302667)) (node (lf 7449485359) (lf 864785690750451736) (lf 7449485359) (lf 7449485359)) (node (lf 15101206735) (lf 8043735273822407524396) (lf 15101206735) (lf 15101206735)) (node (lf 69826438324327) (lf 134702523695130) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1252030385236410391) (lf 954848888546885643) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 105015777091751) (lf 1080949679992406044) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972287513) (lf 1117009263874179124) (lf 48933972287513) (lf 48933972287513)) (node (lf 2007269) (lf 8191020978444014092300) (lf 2007269) (lf 2007269))) (node (node (lf 10805829783) (lf 119855827861556) (lf 10805829783) (lf 10805829783)) (node (lf 1441187619047604256) (lf 9150566931048665137180) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202699612367) (lf 9150593972437638709312) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195149) (lf 8781370836397368541204) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2751668241) (lf 3293515) (lf 7674593222366639472676) (lf 2751668241)) (node (lf 1035927981531652230) (lf 1035953265466703883) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15906513099) (lf 1144039658134208552) (lf 15906513099) (lf 15906513099)) (node (lf 8121016361) (lf 8855473108646722584676) (lf 8121016361) (lf 8121016361))) (node (node (lf 401425) (lf 3408255) (lf 8191327254005001420868) (lf 401425)) (node (lf 16040583343) (lf 126450682724376) (lf 16040583343) (lf 16040583343)) (node (lf 1728707) (lf 8855446056262632734764) (lf 1728707) (lf 1728707)) (node (lf 140203907735759) (lf 1103490771363348516) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10404098780955983101962) (lf 94560953106443) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 136352328261814) (lf 864776894657495068) (lf 136352328261814) (lf 136352328261814)) (node (lf 1558297154224275530) (lf 1117018059967332404) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2023655) (lf 8781343810401557757964) (lf 2023655) (lf 2023655))) (node (node (lf 53328528777233) (lf 139647037456436) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161584323) (lf 9150638988642703196188) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212113) (lf 1008926169741606984) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227927) (lf 8191237155624174780436) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1663115) (lf 3391835) (lf 8781623046772594769956) (lf 1663115)) (node (lf 15772000427) (lf 1144042956669141003) (lf 15772000427) (lf 15772000427)) (node (lf 1062963874826322060) (lf 1053936877918650412) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1630363545429098570) (lf 1103473177566429196) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10134659219) (lf 100064618266648) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607917) (lf 136347495497752) (lf 132504104607917) (lf 132504104607917)) (node (lf 9003002018649834406084) (lf 100060390408244) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584211025) (lf 134703329247300) (lf 7584211025) (lf 7584211025))) (node (node (lf 15944730714125) (lf 128652189450280) (lf 15944730714125) (lf 15944730714125)) (node (lf 532509) (lf 9371765730346996776988) (lf 532509) (lf 532509)) (node (lf 15101305051) (lf 1116992771199664182) (lf 15101305051) (lf 15101305051)) (node (lf 1720444884563640414) (lf 7305793435686459179020) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1008911880453079196) (lf 1116998270033264704) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15369543875) (lf 1144008871808172072) (lf 15369543875) (lf 15369543875)) (node (lf 6778806339) (lf 1144039658134208584) (lf 6778806339) (lf 6778806339)) (node (lf 3326241) (lf 7674593214670058078230) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 548869) (lf 3260711) (lf 7674737329858134196246) (lf 548869)) (node (lf 2617548835) (lf 119852807815179) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182341) (lf 119852807651368) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 1080992560946430024) (lf 15369789635) (lf 15369789635))) (node (node (lf 9887652997286160605194) (lf 3277151) (lf 855785095410728998) (lf 9887652997286160605194)) (node (lf 1417261) (lf 1144050653250650123) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 7822239236948668891180) (lf 5436465227) (lf 5436465227)) (node (lf 131407546245347) (lf 1103489670241091596) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 12013723795) (lf 116557561364504) (lf 12013723795) (lf 12013723795)) (node (lf 1080961229026328720) (lf 1035944469373550616) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14967054547) (lf 1116992771199516724) (lf 14967054547) (lf 14967054547)) (node (lf 132507192107185) (lf 1103489673596534846) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10477894764999764770828) (lf 139647305891880) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 69823350956087) (lf 8412580074508629049372) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843421) (lf 9371981917422762115126) (lf 1843421) (lf 1843421)) (node (lf 140204310388927) (lf 8781650055176219508748) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1597575) (lf 3506485) (lf 7010501426313609642016) (lf 1597575)) (node (lf 55528894308389) (lf 1035944469373550603) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436416071) (lf 1026926274868150312) (lf 5436416071) (lf 5436416071)) (node (lf 1892455) (lf 8634112170965712289876) (lf 1892455) (lf 1892455))) (node (node (lf 385035) (lf 3457387) (lf 7674737340853250474026) (lf 385035)) (node (lf 130304007577741) (lf 3489988632) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714443) (lf 8855301941074556616748) (lf 16040714443) (lf 16040714443)) (node (lf 1974509) (lf 1103500665894404116) (lf 1974509) (lf 1974509))) (node (node (lf 954848892909928580) (lf 774704900767711243) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1499191) (lf 774704900767809564) (lf 1499191) (lf 1499191)) (node (lf 1108007568621060294) (lf 126450682888244) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2007267) (lf 6051198665889813790732) (lf 2007267) (lf 2007267))) (node (node (lf 2214846491) (lf 1116987274916986924) (lf 2214846491) (lf 2214846491)) (node (lf 12819292335) (lf 8265096193911231774748) (lf 12819292335) (lf 12819292335)) (node (lf 123710025195727) (lf 8634031095177303195712) (lf 123710025195727) (lf 123710025195727)) (node (lf 3482023) (lf 6051252713483388846100) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 7305766425083811184672) (lf 4630683653)) (node (lf 56628540203047) (lf 1117012562409111563) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893198019) (lf 1117009263874179112) (lf 13893198019) (lf 13893198019)) (node (lf 1108012517094375590) (lf 9371999951612480929882) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695879) (lf 3375481) (lf 999917876880851032) (lf 1695879)) (node (lf 7449468967) (lf 1053936877918584856) (lf 7449468967) (lf 7449468967)) (node (lf 16174948497) (lf 8855392013067104190508) (lf 16174948497) (lf 16174948497)) (node (lf 110620845065368920025317422) (lf 1103478676466827296) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 819742003734659206) (lf 1008892084880637963) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 100617327796375) (lf 774704902646890524) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426767385) (lf 1080983764853276724) (lf 66526426767385) (lf 66526426767385)) (node (lf 8121147447) (lf 6051225687487578062860) (lf 8121147447) (lf 8121147447))) (node (node (lf 14966579355) (lf 123154631229492) (lf 14966579355) (lf 14966579355)) (node (lf 869299194036617376) (lf 9150593952646429409308) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1843297) (lf 9150639008433912496192) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 8191102047635353419796) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1188989886728896516) (lf 3260753) (lf 8781442902787499622436) (lf 1188989886728896516)) (node (lf 335911) (lf 1144039658134208523) (lf 335911) (lf 335911)) (node (lf 14832722061) (lf 1117024657037197352) (lf 14832722061) (lf 14832722061)) (node (lf 8121000009) (lf 9372026978707803340900) (lf 8121000009) (lf 8121000009))) (node (node (lf 10805715085) (lf 9060122635) (lf 7969930297422576746566) (lf 10805715085)) (node (lf 35737416605737) (lf 1116992771199516696) (lf 35737416605737) (lf 35737416605737)) (node (lf 46734814781461) (lf 9150611975841031946284) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203773485263) (lf 1103512761596231716) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10537361555) (lf 105562176487464) (lf 10537361555) (lf 10537361555)) (node (lf 12819259563) (lf 1026906483658752028) (lf 12819259563) (lf 12819259563)) (node (lf 122610379350171) (lf 1144040757645852724) (lf 122610379350171) (lf 122610379350171)) (node (lf 136905775325369) (lf 7305631306099873546252) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 87046201075363972919820304) (lf 1035927976698888203) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235375299) (lf 94561490010152) (lf 15235375299) (lf 15235375299)) (node (lf 123709890961617) (lf 1144034160575987784) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162395) (lf 8191291198819703324692) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286739) (lf 3195179) (lf 6125039693076896153626) (lf 286739)) (node (lf 11476967587) (lf 125353654517832) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106405347394) (lf 128649974415400) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 15504007331) (lf 1144046255204073544) (lf 15504007331) (lf 15504007331))) (node (node (lf 10537279629) (lf 3408225) (lf 936849888703545382) (lf 10537279629)) (node (lf 3020251173) (lf 819740897712504856) (lf 3020251173) (lf 3020251173)) (node (lf 5302214727) (lf 8486322023603420708908) (lf 5302214727) (lf 5302214727)) (node (lf 131407411765419) (lf 1103500665357533196) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7748434236364146507923) (lf 123151744958475) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 1117012562409111576) (lf 1466419) (lf 1466419)) (node (lf 16577716441) (lf 981890277923356724) (lf 16577716441) (lf 16577716441)) (node (lf 132507124990128) (lf 1103500669115629636) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 86322065875085) (lf 94567060275244) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732417495893667069982) (lf 9150449837458353291292) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1810589) (lf 981890277923422272) (lf 1810589) (lf 1810589)) (node (lf 140204243271870) (lf 7305586274501646270484) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1335443) (lf 3522871) (lf 6494001599448057430048) (lf 1335443)) (node (lf 125905692565667) (lf 1117009264881107028) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436416069) (lf 119852807815208) (lf 5436416069) (lf 5436416069)) (node (lf 56631493189671) (lf 9150639019429028773972) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 647215) (lf 3244399) (lf 7969876242132420296752) (lf 647215)) (node (lf 1062946280693907596) (lf 123151745089560) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1712209) (lf 981879282807144492) (lf 1712209) (lf 1712209)) (node (lf 1941677) (lf 1103473178237517846) (lf 1941677) (lf 1941677))) (node (node (lf 116558702747780) (lf 85771235524636) (lf 116558702747780) (lf 116558702747780)) (node (lf 11437260579116744491030) (lf 85766739132444) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1108007568620961942) (lf 139646433034292) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 2023635) (lf 828743704692031500) (lf 2023635) (lf 2023635))) (node (node (lf 2080595991) (lf 105557411659787) (lf 2080595991) (lf 2080595991)) (node (lf 17114325151) (lf 8855392004271011168284) (lf 17114325151) (lf 17114325151)) (node (lf 17114603743) (lf 8265123235300205346880) (lf 17114603743) (lf 17114603743)) (node (lf 3178761) (lf 7010483405318030360596) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074183301) (lf 3227975) (lf 7969876233336327274528) (lf 11074183301)) (node (lf 10847144912193109426215) (lf 1026943869403299936) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 15772246211) (lf 1117012562409111592) (lf 15772246211) (lf 15772246211)) (node (lf 8121016421) (lf 8855464099248444571744) (lf 8121016421) (lf 8121016421))) (node (node (lf 7600842271574581133446) (lf 3506553) (lf 7969885257028256448574) (lf 7600842271574581133446)) (node (lf 12819243183) (lf 100059182432280) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 8412697176895033917484) (lf 6107603027) (lf 6107603027)) (node (lf 132507192090855) (lf 1103496268653133856) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 48930482233367) (lf 1053928081825431563) (lf 48930482233367) (lf 48930482233367)) (node (lf 9076653869361651925158) (lf 8412490002516081475612) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885013) (lf 1053965465221333044) (lf 16711885013) (lf 16711885013)) (node (lf 17114800375) (lf 828747003226963980) (lf 17114800375) (lf 17114800375))) (node (node (lf 8191210140627843104918) (lf 126450682724363) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115221553312) (lf 9150611967044938924060) (lf 106115221553312) (lf 106115221553312)) (node (lf 53332287299617) (lf 1008922871206674504) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293455) (lf 882806691967041556) (lf 3293455) (lf 3293455)))) (node (node (node (lf 106507) (lf 3391829) (lf 8191210142822503530532) (lf 106507)) (node (lf 401449) (lf 1117019159478976523) (lf 401449) (lf 401449)) (node (lf 14027366541) (lf 864785690750517292) (lf 14027366541) (lf 14027366541)) (node (lf 8121098281) (lf 9372026982006338224234) (lf 8121098281) (lf 8121098281))) (node (node (lf 14027071633) (lf 85771235328024) (lf 8191291228506517274698) (lf 14027071633)) (node (lf 91882494582086001678942224) (lf 116553870278680) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1531270608053633044) (lf 8855491092258906521644) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 9372026984762366017742) (lf 1103512761730449446) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14698143899) (lf 123154362794024) (lf 14698143899) (lf 14698143899)) (node (lf 12752142506) (lf 1116978477548339228) (lf 12752142506) (lf 12752142506)) (node (lf 122610245001371) (lf 1117024657037197364) (lf 122610245001371) (lf 122610245001371)) (node (lf 136905573990584) (lf 828753600296828940) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 123708011454623) (lf 1116992772475125814) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042021443) (lf 954857684640038952) (lf 55531042021443) (lf 55531042021443)) (node (lf 1013431976714764496) (lf 1080987063388209224) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3293467) (lf 7305631311597431685142) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1106053) (lf 3178801) (lf 7453205266386399789082) (lf 1106053)) (node (lf 12013854883) (lf 131950724382792) (lf 12013854883) (lf 12013854883)) (node (lf 15503777987) (lf 100060390408232) (lf 15503777987) (lf 15503777987)) (node (lf 1876069) (lf 8855419056655101018196) (lf 1876069) (lf 1876069))) (node (node (lf 11610988677) (lf 3539297) (lf 7305793449980110340134) (lf 11610988677)) (node (lf 11068262641749675245580) (lf 981870486713761816) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449731143) (lf 9371765739143089799212) (lf 7449731143) (lf 7449731143)) (node (lf 1071986469458493610) (lf 1103469879568367636) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 46731190542357) (lf 128651921014808) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499315) (lf 1080989262411497496) (lf 1499315) (lf 1499315)) (node (lf 16577667223) (lf 1053947873035026484) (lf 16577667223) (lf 16577667223)) (node (lf 974947) (lf 1103496271203270726) (lf 974947) (lf 974947))) (node (node (lf 121506840682637) (lf 981879285827190828) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953575599) (lf 1008892084880998428) (lf 12953575599) (lf 12953575599)) (node (lf 53332690034719) (lf 1053947873035092032) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162371) (lf 5903651739295679725588) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3309887) (lf 7674593220167616217120) (lf 1089541)) (node (lf 1026915284114751620) (lf 1144030862041055243) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5973352521) (lf 128649974579240) (lf 5973352521) (lf 5973352521)) (node (lf 127008828350631) (lf 8412724223781565628506) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302673) (lf 3342703) (lf 891820490707484740) (lf 1302673)) (node (lf 3288719403) (lf 136347495235608) (lf 3288719403) (lf 3288719403)) (node (lf 12396716473473078771728) (lf 1080958476085690412) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 69826572574823) (lf 1103496267982045206) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10256632915856673923090) (lf 85770967253020) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 11437512784544503480342) (lf 1026906483658653724) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526963769429) (lf 1035944469373550644) (lf 66526963769429) (lf 66526963769429)) (node (lf 1728691) (lf 7453151215494289850380) (lf 1728691) (lf 1728691))) (node (node (lf 6375596055) (lf 116557292929076) (lf 6375596055) (lf 6375596055)) (node (lf 1581121) (lf 8486484144393913319452) (lf 1581121) (lf 1581121)) (node (lf 14967070927) (lf 9150566950839874437184) (lf 14967070927) (lf 14967070927)) (node (lf 3293449) (lf 7674566191972782178324) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1237127) (lf 3162443) (lf 7674737335355692335136) (lf 1237127)) (node (lf 819750800901554310) (lf 1117015861950873696) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478159274122) (lf 1035953265466703912) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584145481) (lf 9371999954911015813216) (lf 7584145481) (lf 7584145481))) (node (node (lf 3288473613) (lf 3416479) (lf 7969903274725300846660) (lf 3288473613)) (node (lf 16040452267) (lf 119852807651352) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 9371927868729675431980) (lf 14295916739) (lf 14295916739)) (node (lf 140203907735783) (lf 134702523777060) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5972959257) (lf 1116978477548142603) (lf 5972959257) (lf 5972959257)) (node (lf 9076653868811560468630) (lf 9150359765465805717532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 1035953265466703924) (lf 1794139) (lf 1794139)) (node (lf 17114783975) (lf 7674539165976971395084) (lf 17114783975) (lf 17114783975))) (node (node (lf 53328528793625) (lf 136348502523956) (lf 53328528793625) (lf 53328528793625)) (node (lf 5033746499) (lf 9150620974244193681436) (lf 5033746499) (lf 5033746499)) (node (lf 12986944728738332016672) (lf 1080980466318344264) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3277077) (lf 8191210134026410508308) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1155211) (lf 3539285) (lf 8191291207615796346916) (lf 1155211)) (node (lf 10994736874783047434250) (lf 1117021359509012586) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15906414733) (lf 1008900880973856812) (lf 15906414733) (lf 15906414733)) (node (lf 61030076801099) (lf 1103466580496564236) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1543675923) (lf 94567060045848) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849709) (lf 126450682888216) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510599237829) (lf 9372026947921477763116) (lf 121510599237829) (lf 121510599237829)) (node (lf 9372026984762097385646) (lf 1103490772168654896) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 18143888236565) (lf 125351036780555) (lf 18143888236565) (lf 18143888236565)) (node (lf 104465551409306) (lf 8412535038512355262492) (lf 104465551409306) (lf 104465551409306)) (node (lf 999920078253801626) (lf 1008906378532159542) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 16376496348) (lf 936849886958714892) (lf 16376496348) (lf 16376496348))) (node (node (lf 123708011454609) (lf 1026926274868150283) (lf 123708011454609) (lf 123708011454609)) (node (lf 97926681115941660810297348) (lf 1053936877918584872) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1013430876934635680) (lf 1053967664244621384) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3211553) (lf 6494001593950499291158) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1597573) (lf 3326257) (lf 7305793443383040573466) (lf 1597573)) (node (lf 8338730055520019054755) (lf 139646433034251) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964805) (lf 105557948629032) (lf 48933166964805) (lf 48933166964805)) (node (lf 1099008066820260036) (lf 9150593983432754987092) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 253969) (lf 3457381) (lf 8781650069469870669862) (lf 253969)) (node (lf 95119232770189) (lf 1080949679992307736) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 8265006130714777223212) (lf 14966989007) (lf 14966989007)) (node (lf 15906726117) (lf 1103486372243030036) (lf 15906726117) (lf 15906726117))) (node (node (lf 83418980732527781374738436) (lf 136348770959384) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466515) (lf 1117021358502264856) (lf 1466515) (lf 1466515)) (node (lf 16577716423) (lf 116553870278708) (lf 16577716423) (lf 16577716423)) (node (lf 811059) (lf 1103503968992739416) (lf 811059) (lf 811059))) (node (node (lf 990879889489084556) (lf 1053936877918584843) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115691372703) (lf 1080949679992668188) (lf 106115691372703) (lf 106115691372703)) (node (lf 12913153249393756454942) (lf 8043735284817523802176) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3252619) (lf 7231817312605183361044) (lf 3252619) (lf 3252619)))) (node (node (node (lf 565253) (lf 3522881) (lf 891813892027105312) (lf 565253)) (node (lf 30239724216359) (lf 1053962168632688730) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979639883) (lf 981901273039798312) (lf 58829979639883) (lf 58829979639883)) (node (lf 135805189808295) (lf 8634112174264247173210) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433739) (lf 3391859) (lf 972886383511928902) (lf 1433739)) (node (lf 3154468903) (lf 94562832187416) (lf 3154468903) (lf 3154468903)) (node (lf 16174948559) (lf 8265096202707324796972) (lf 16174948559) (lf 16174948559)) (node (lf 69826438324303) (lf 1103486372645683226) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1252030385236402194) (lf 954848892238331932) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 105015777091735) (lf 1116978477548240924) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865689) (lf 1144030862041055284) (lf 66526426865689) (lf 66526426865689)) (node (lf 2007253) (lf 8781316788803793485836) (lf 2007253) (lf 2007253))) (node (node (lf 12819112095) (lf 119852807651339) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389105) (lf 9371927859933582409756) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202699612319) (lf 8855464081656258527296) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244301) (lf 6125057704176870785044) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4899151889) (lf 3342667) (lf 8191102056431446442020) (lf 4899151889)) (node (lf 8486322024707295297670) (lf 1053967664244621323) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027415693) (lf 1080990361923141672) (lf 14027415693) (lf 14027415693)) (node (lf 6912811049) (lf 9150621013826612281444) (lf 6912811049) (lf 6912811049))) (node (node (lf 663569) (lf 3441023) (lf 8781623064364780814404) (lf 663569)) (node (lf 1450033) (lf 128649974415384) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 9150593961442522431532) (lf 1728659) (lf 1728659)) (node (lf 140203907735727) (lf 1103492970386636836) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 85232590831888008332066826) (lf 9060122664) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136352328261814) (lf 85766739230748) (lf 136352328261814) (lf 136352328261814)) (node (lf 1558297154224275482) (lf 1144039658134208564) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 16577781943) (lf 6051252709085342334988) (lf 16577781943) (lf 16577781943))) (node (node (lf 53330676293661) (lf 139646432870411) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235326147) (lf 9371999917527620468764) (lf 15235326147) (lf 15235326147)) (node (lf 123710025212065) (lf 1035947767908483144) (lf 123710025212065) (lf 123710025212065)) (node (lf 3277079) (lf 7674737328758622568468) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1155085) (lf 3440987) (lf 8781650068370359042084) (lf 1155085)) (node (lf 11745452195) (lf 1117024657037197323) (lf 11745452195) (lf 11745452195)) (node (lf 1062970472298791052) (lf 1080958476085526572) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 1630363545429098538) (lf 1103475376589717516) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10403094675) (lf 105562176487448) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833297) (lf 139646433034264) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002018649834406036) (lf 954863182198259764) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584210993) (lf 134703463465030) (lf 7584210993) (lf 7584210993))) (node (node (lf 1946378261) (lf 131950724382760) (lf 1946378261) (lf 1946378261)) (node (lf 434221) (lf 864776895194464284) (lf 434221) (lf 434221)) (node (lf 14832853205) (lf 1144014369366540342) (lf 14832853205) (lf 14832853205)) (node (lf 1720444884563640382) (lf 7969876222341210996748) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 8265006124671624773776) (lf 1144019866924613643) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125908377182403) (lf 100059182432296) (lf 125908377182403) (lf 125908377182403)) (node (lf 6778806307) (lf 1053968763756265544) (lf 6778806307) (lf 6778806307)) (node (lf 3195173) (lf 8191102048734865047574) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p39955 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47c293fc84b0f5d1e9603a87a524b949f63f4884c8f9302c442c87c8a4f7483c0f451cda39a02c28d1c2bf234549e6078927690b3235442c527780f60b2c06747c781621f1c46987af00ce001411d527585fe033a939c0ed03f5473e05891cf0271213e05887c70f96234c46287af109e49c6032926f800e103222bc07d08ad49b602c82cd019d49ae21884b2a4d301ac8fad1f503d149960d8807124c9499e1968808a4cb03ec19691f0a4c702ec1855255a4aa115a930c0390109497e3d98810a48703742479242a4bb121c1eb925b884e103a92cc0dd092a18b49215251a4a202c292bc8610969495601380cea4a7131c06752518f96493e3d980668fa31f44058524d8ef60e4a925c4fb0aa949260a68138a48f0c9c12b51198b9a4462922c7b310c9490e137842b0f3d48460a69210a4831f1c058423b8476092a45fc8d7117e1c8a91fc261007a018a91ec7b3103548ee0a680db04c60ae44045239807e10d4032523787720bc291ac5cd097146c60d280b701921dec36583910df60edc1854809a3ba22244048249001e00148d851dd8f6e1f848ee51cda39a093a919c77b072120d64598834a36f02c48db81e8a4630a1c181522fa3a21faa8ddc015016246ec3cd48139112204a916c2d10df1211e4628846a457083c157485590762152914c193227947268e480b0a44f012c14f9225841e08ca911c7c9016146f605891bd02b9446605884b922321f1a910c2d10e19487e8fa81e2a38708348e1521d8ec60d8290dc0fd00ae07240a3521981a6020403292178f661efa90ac0fb026d22e602c88b8a427133c275427380e609ca908c0db0352078c09b920fa3a21fe2906c2fd0465482e435883b0f89482607482a3060547ae03b80e9054647aa3d1c7a310d5481e1668256a40b133c29f87a891730b3445c52038aa20d82900c8dd10fb235c43e51ffa3a220428a7c5d3229e1d92465c8cd11951f3e3e780b090df235c43751fd83ea0f328e3c0e7238d236646d88d9231d1f4e3e988d50f6147ee25080cea3f312b42e2519b816e02f48cd51a580ae07248d2480d91a620328fbc379195520164628804a3eb1fe43d9c8c50f6547b613191eca3e705340f151f18162473c09f51ef81de17b410051d787b6120a407c80f23ae0bba8f6c03b00c51ef646a87bca33f467c17751eb8096026a8f4c8d5101d47368e68804a3931f1c46987ba9003035c14982ee8f4b21543d1c0b10f4a1f423ccc80110121e643d187af10a647228f3c7cb01611e7e05887c70f961e643cf87af109e47268e48066a3cb02c420787cb23c7231442751e18416092a8efc3d7082947760318003026d476e04082ed23b31ef48ebc8d51031475603e91d38936033a8e5d1cb0161474646287dca39f1f748e6c8c50f95472e3e69135026d20763d1881ca393001c20751c780ee064c8cd47d991a61f628e2c03d01b605348cec063016246743d751c385b2016419e82568fdb22cc3f651ada35a20028e0c1af026d46fe46988008fd323543f4484b91a6212a8dec7e9237723543e451b98fea07928dbd19d0fe946d605b8302a36703f40a347df8fbe22cc40351b1826e018c8d7c7d9235b234c3d751ab91aa1f4a897c07d225d46a63d18808a34f2374451c8d71145469619f81468477202405887a30f9d08d611a801d0475468e1058248a3430bb48cfc0b1102e467646987c6a337012404d519980b20b6445cc20d04ad1e9e3d388b8a32f007c0198232905f1b5c3c747ab8f5620ba8cac21704321ce28acc58f22b11ea627688750eca1ea446747ad8f5a23628c9c1db0ba546460478482a31f1d0c3c0482391ae208a3d6c7ad118e1d928c6c7550e760d643b647698e761da28c5c7430ec946268988034a30f21c427651858e961e028c1c5d1230321bc46b888ea2ff32848bec37918f145ee29b8764a2f3133c27651778b021dda460c8c10e4545d6263871090e3233443851738e9e1e3a8b8c5b322bd1f963d487e4a2df21b443dc8db10f545b643d88db118d45ae0768302a2d307d42fb51678abe4596391887f119a23028b1c37106e60c741424825919a20928b0c3cd22bf0c0417c80cea2bb163c04781f3033d456e10e82d7050945660f8808f033d455e3939104a2ab0b4c14251538d4216042288478a2a317448a7c8cb119a2242198c74b070e0cc28a6c66f17d9452e108820f06e945261b8837500f6083c16a8284a28f0e6c1b851458a42146408751438b0a07f40fd81bf079145060808124a27f01f425183e108ad44f607e81249063234c418513b8176032c0fd513980b61d7420d513790a244d645987dea26703040638034a26308441098738a25f129422b512d8ea61da2895c6a70d5e3392894c70d0e2a0b44893c4ad019d44962c3847ea2471cb4399852aa243121c25b488591a62212101c587090507f610180b703f9447e35787768edf1cec3b7511d8bca127c265511b81da0f14185511991a62182297c2d10ded14a6297872f0a51445e2f58776a22b17743bb45df838207ec2ef8776a2271274888c05b07b2106a887c1c10bca443624f85c4a2171d1c2a28764a2131abc883c729220b163c3bb489b91ae226a881c72922031abc87fc5870eed43f631e90f2a1f71dfc87cc8c721ef236c46c50f5821a05ca26cc7470ec9135e26b84d9006943ce10a82d304bd) (ReplayFast.packedGroup 6 0x273a9cdc2fd0e214e6653593978d524e2a9cac20f05094e4e1cd89f8a7231a8c9c5538f80ea01cc9bb538d8d5e4e2e4ce938986fe273a9c3c8cb11494e1616f938383a20f323c4c78906e14e0643f937f91961d929bec39b0f1d4dee24f84c9019d4de603a80730d4a1a7452e8a6926ef17ec3415375899e158a9b9c7590f294dc642991e32352479c005824aa6df01d42498894a6db01dc07380cea6d7006c11953698b0215e29b3c45707b6080a984c0ef26114d963de884ca6c70f5c2159361881e4d7e93f80669eeb0af41648f74a48f07040779246919b233489b813ea6bb1f643dd535b830202029acc2bb07720e3a9abc73d04714d5601f80dd04de10d403353538c161a4a9a8c2bb07721f3c41b838ea69f035c02287dca69b16240d1534b807e108420790afa4fe0192856d0af216610cc85650af884210a48575349820a3ed29a3c5b709b615ca9a2c6af090115b62b690f4a6871d643c753418386051a99fc1b5065a04da99ec4db0afa16942b9533b81b2011404252e98d3e4ba2407c2890412203a91ac2bf04160cb491a52af837a0f0c10050ef8bce1dda872c613255d4386872848b092a4382872d0ef0912439299cc6330c721ce299bd1c703260124153812f266b162c999c73f0eed4cc603b81a0a65f16343bb532d90aa10328dec073058246f28d6d1ad0495485619692150fbe0922995c49d083547fe8ff8276a46b48d413b53298dba1e32115c38104554c9e103923f235a0922992c48b11294c8e02b81c9019d4c862f28200a63f1d642d78790a63b00e4218931b80ca4c6690b8082a62f072c0a3530785a24c1a98ac6a10d314c4e302861ea6231a74987c6d10d2d4a3e02b928ea61b1c2c3bb530b8aae0582984c5e503fd4c1e18493058d4e1dda981c3b526030c5c1ba52ff8732033a97ec2cf039a4a2297dc6a72209449e0e69126a5f31bdc37a860b0d314bde1e9840ca5eb1b4c06752b78392015c95b52f38c4e106a978c1e50fef020c3de87f6a5df496c20452e1895a4b82976c327049d4bae1a583450e71449e16e9126a5d3181434c52e78faa1efa972c69d0d314b8e92284b2a5c31e2c96a52dfa3a204e296ec5cf03c94b6e21b806aa5b311dc3bb52d78e761dda907c5cb03ca483c09c51b9912a46e292bc89524ad4b5616e86f6a5a713a408f52d191121b22154c2a90eed490e06e8437248548d691a8810a59f0c9c1ad52cd87a6103a965c3c106b54b263ac878ca58f12ac067480f856e203c13a52c590c212ca961c6a10eed4b063c582dd07694afe2388776a57b1f648e0528b81f6069c3dd87e702b94a1e1ec8408a4d703bc0fd5265832e1dda930c58703fd496e1ef83dd0e7149660d98894a493018c8d791c0a4871c0424684b4a4831d642d7878ca477224c2e85237825616340cf51db81ae010c14991daa46b20148d15219829a47021aac761069d0d361a6873106a91f2e02c87caa36312648d851db80de476a3eec06f0fb9477e0729286a38b01d49215143857249623d2c48f0f4944b60d491c491b7037c93548d7891648d246ac2bb246d234e1629264919b12448ef48c580de4862461c73b225923062c69142917b016c94548bb8352492245bc1a9247522d6244925a916701bc930415d80e20572042c06f010909d6039827482bf01c40af416180e20582040c06f0101110e03a8442888301d4220408380de020a043c06f010d09de0398276888b01d422248ad919a2302416c8cd10592276466889c8fe7235c3f9479d918a1e723eac8c50fa9225646992408f2f234c3cb485791a622b2420c8d310ad20fe420883e90532104414481590822052449c8951125220e44a888290eb225443a48a79176229a44fc8bb113d1e8646d87a0907720ec45b488b9076222a435c83b10d5212641d88489113222445a48879166221a43cc8b310f11fee45987fa8f3723543cd484591aa21123ffc8d50ffd1c8e46187228f4322f439140158f4200523cec79d00291e6e3cd80148f2f1e5c00a521f81b6487a95dc1b105820e3a8e0c0fb23814ac60d392b0a40f0164903515b80f6456a8aac07b22a944ae355912aa23b03bc88e46218e7a188287ec05921f9095e02c825684bf016412f425b80b2096a12cc05904b1097602c825c850b01ec14244ff8e7e13fa20dc05b0835051e02b8146813701dc04d461f8e7a187a312c73d0c49188e39e86228a0b1cfc28245018e7e140227ec73f09f9140e39f85028ed71cec3b5476d8e761db287ac07921e905ce03c8172a5731d443b450f380b243ca95bc2dd23f54ad60ab81e4a43f487c03152b3837a46ce02b91b2a56301c407c817702b949a62e7843724d14abe3088034a3db03748f652ad8d561dda7dac057037a051a7b4cf6902f205dc79b4f699ed205f47da52ab857603841dc82eca5531abc23c521583620cb490a52a7804600c420d52a58bda132a951c1c10bc607ea950c4f9025d4a7e2e2929d89b615e294dc6a3055d4a668ee8837911220da42fc83b10bd4a5e3dd87e791a61f9a94ac06f01ae0a4c0218080a52701e40e39288a52301640de8341028d4a3e0de80cea51b10948f247cd85ae1be2058c7cd01614a2e078849d019d4a260789247893e033a3eed1c901091f5e45987d68f9702c43e588c50fba491c09b5287884e4a1638084b4a5070ee40f1528180e6)) (q (ReplayFast.packedGroup 6 0x4ffe07c814b27c94ff6027812aa7f71eec04053f98c7a097a9fbc1af01f605729fad21701014fce0698039261205d404152d3808e4b4a9f8c6790d914fbe03d82d5019d4fb689f93eb8d421a529f4c4591e6d1f4e21984e90fa601929f3c0f701f63c8a3e9c7d3023d4f960d7815d245e04e292fd25f04e54f8e14693e1841609ca9efc05300694f7630693db8ebe1ce29eac0bb01721e2c37a53d185f61abc9e4c091055d4ef63558622a777125c314840e9f2b1c041784a138946284a7c7cf931f2a14347c753a98cfe4e9e1c2827106dd4e7644188e31102229c35a867d061b1c5c3be4305861a02e41825399879606543bb5393872a4e3618b836e8b3b167435f877ca713163c04c81a29eff3dfc9bcd379182619946ae53798cde19846054f7f9ade30443348d5a94a7294c1e74a6fa1ee1df2529d2fd0bed28f60e885d2944f21c446f49cf8b0a13f24cec7432409245626d8574825304bc00d8128830f4e744ce8a53147a061c53789150a9e289a48ac53327b2245408c89ce94a7061c537858314a53afe16a83b49d77135427e4a5d8d3a1dda509c3e1083526765098a5d133a162c5134a738d5a1dda535c6a50e2929a6234877694bb061c5378a538e764e343bb499da77601c403a899d26ea294a4cec99d14a7160451e499d90fe21c429a8775030e29bc26784eb07d60fc452e861f0e5a1da24a6c5950ba523a6464918a830f061c4648ebe830f061c52e88a311d24e3c53448e9914629ac9bc887d00e201d44a68a5327521ddc394873f11d24e9a4a6c8a314d64de47bf887d272629cc038807527a628f49c4899d0eee01c403989cf0702253413e816b1d753dfe43e939314e601c403a858127a929ae0c38a5d0cc229aa0c3cebf1192228c0c3939314e601d403986a50d3e3dfc53541879d7e232443e818714a64ea4810c73d0eed061e81083eb00ea3afc464887d00e2061c9cc8a2726ea28f43558537119e224c2c09389133a4e749dac0992779408603a8ebf119221f403881872732289c9ba8a3d0d5614dc46390f7114621bc9c98a7300e613ac266871d27a216043a1860508a215cc8108692a75b1ac43be5399a72629cc0388075276a4f4c51e857f0802140a75fca13272629cc3a18ebf14a64e5e2a08764a7231d84298538b8ec20d428cdc4d30a01408635885910ef93afe9c98a730e86284c75f87649e87229c3414ebf830e14cc29d8a270b0a27e626984fe830f4e7475f89f9147a061c52981110b121ddc39f8a2727b214ec5094ebfa72e29ac9c586ad0cc229724fcc9f920424e624fcc4db030e294c2be877711d315f4474806d00e201bc4e7837907020dfc4fc894d133a3d0c0b58ebf0aea39dc1cc83970b4e023406750d784fa0dd2810c4db030e294c2be939314e61d0c03a8073272229a435a8f7b114e23843be85910aea198452e86ad275a26727bfca691ef71ad43404f738c0a1a4a7a1c3850afa05ac1b885618e561dda279c1f50795061e2798a270a6e04449e48111030e13cc51385370ac24f6451e807500e617442c88f43119221bc45184ed0e3a1a0c5348f718b0211442b94f43a72629cc2798a2713cf14dc8c54561a7b2136c51e44f389a64e740c3939314e61d0c2c689150a8a1d9446788930ba216442ca93cb1479061e0c385451229061e0c38a270e7e23a4036806f00e64f742b08a3d204216442e684f30afe13542ba857300a213ec1ed80ff006a11947b98f6b0436087410a87391ee20dac3b08f7b13ce4acc1968f4289e712bc474806d00e201d403780730b163dfc27985750ae603fc50984b10cce29ac52e86a70906113430f8049214b182401a5021895e4e4c539874327b61d922b0d39314e61d0c03880750b2a4e042b04f7fa14a435c7bf902109fa01240c7857109ae43d413d919aa7bb10bc50953db9192231c45190f70efa1ac437e8a6b26f21c329eaca3d27a716542b053b580e201d426684d52769061e257811100ea01cc29b93d9147a061c447886f114613b4278871d07d64f520c3c1110a6e4f6451e818727a64e729ecc07100ea4dd49ebc4cf230f461c43f53d5a2a64f429e9c5830b9a074429b939314e61d0c0b5819f00921d94088939314e61d0c474806d00ea01cc46488c710de228c87b84ed0f02133438e83850af20dc4080831d006a11549e8c68314d1061e29b85d3272629cc2ca8a3d0a6e1d0c0c393cf91921d923f9c5810e7a4ab20c3c4db0b220444038806f0fe6061c4a693cd8b064f2e0b58574a793223c448886f119613b49e3c7190ec94f160918502a78718243038034a78312bc2e853bf8a6e13b4275811107d64ef60d1848303a212bc2ec53bb94a616249ce53b980ea01cc340527585ee49d29dbc7250eed4ed62b18a3ca7671b7c36e80cf275e13242f953b18dbe033a9d7c1f303da033a9d6c38302d625329d5c8cb09b14ea603880750afa16149d3ca3d26ea289a9d0c2fd07994e7e13e8694a7274e340388075273e29a49c987770e7e1cac39e89cf144e29741c08379271e25344fc88a9228e220c0b5937514794e4e3ac807100ea4e8445488830b0228f42b093750b22289c3c8858d129a0df49c953a1a73e29a43ac807500e61a0435893a10f1d4e963028620a73f4e7c9c693a10eee1cac4e7837f133a4e8e13e836ea743273c1bc9392a73f163c9cec94d0702) (q (ReplayFast.packedGroup 6 0x175c490890d0ece23c429994e311ee53ac47f835911fa1d2c4888f918efa245e91d88e29223016c02c86b10c92244c35b86bd1232245c38593a50ca624424bac05900ae25d247bc90d00b6016447c94eb11fe0d6447e874b06fe174447b888d21ee1df4358864912261adc48c86a90e1d25d61c294e692df282448081e113e125b60a681531f21257e02d80590dae19222ebcff712d2175c2a7889792be23c402d8023002e25b4095811908563f7a2ebcff7018e02d426586a70a66225ca6b870f0dae25e44b4896f11e210ac21a865112ea40bc0a6814b0bae153c447896d10de13c2817c95f11e214cc02d80570046005c802840112da04ac08c8f8e9fef5384299889706b21d3c39d80c7016a53cc7fe84cb29ae1a9c38786d700c227845088243018602d402c805704de3fdc0a68777205e163c0fd4ffd802e0094a71823929be016402b806113c228441218ffd04de053484283c529c953ce48094f91202031c05a84cb29ae1a9c38786d70cbe244a4b3c46b0eed225e39d80c7016a259c44b94f729ea24340ef88eb29e62404a7cc05b00b210ac1339098a9eb0784a7a54f3a5f6132a44bc0c3016a080406394e5099653cc44b94f793e2018447f54f3a9ea243244bd4e50bae225c41f94f2a9eb018450454f380b209bc81783bd0e120e148b9496792ce0de44af54f180b240be133826f205d527e1cd83cc927724eca4f54ef8b061ddaa76c05904ce3ea2a75c37911f153a602c80570756539e18b8356a9cb01641339036a41b005c012920d06b5538e02c826d20bb099c82e54e18e9e1daa819c0c3016a080481988f0a0c3098c1309060a067009c00b840900b601644b7896912da25d44bc896707e2078482990330c62412aa6fc05b00b253763018646a9b7009411c54d98d5e45daa6bc70922e61d3c1df876aa4e31ed4428842724e14d660d59358a9ab0ae411d47998f32092aa69c31706e14a5e06c81b302fa156c04192972981107e1e9841f08195346163824aa99f04ac092858d09f95336259924fa49e2192a65d13308355326255841aa98f032c05d8200a98b1b8c3058640a98702ec05c878b0df1530607c817d02bd52fe3ad878ea97b0af406b91e6a977465412b485d88861b1c444885ca973441404d54b78ab60582926c1b905924932a5ac1af01f604faa59c1b70f9d52c6073818b013552be26e83e70e7152b615f8250a95706d409f53478b0211249a354a983ee13142f95477a6da4d9aa28c5af24824c7c2a6946328a251dc2f792b3068a134c39f852709fa444c3198738a94f13149d79496a94b229c44054a3a6ce4492a50d4a129462a6c08c8ba8a947045408d8b04a9432b6c5b381171a69527e4758905023623e249dd49f1256046449d549f822e04544db549d80b2096401580cea9371b5c3ab878ca933134c44fc7610e7121ce3aa87688e3f0fc4278887310ee227c414861b0e3e0c92a4bc5890be552563ad83a10f21524e26d8573142614c2a48c1bf27dd4e762ca939d0e3a1c6433e948fa34e1df29cec595273a522a273c71d09ce186aa46c7610a4d522e2ca855ca9131acc300867ca90f1abc04c82aea90b4224210908aa90742048468679212952065388659130551fe4118324a35b46b4033482f8eae20baa3ec7510ed551ee0158256a8f315443b754598b0e5162a3bc4d30b5e1d642954f518d3a3d42a3ac72310ea13aaa39c0770052006403c947182560682a37c8750e4551b62c7847ea8d71a6434d869d0ded51a6358877ea8b31a9ca2c546780ee006403d802b04720ac2155c07700f60abc15586ad1ec5519603b807b05fa4d8a7d7c07700f23ebaa31c5850a9a27e2a30c6cb11121f3aa2fcfa702f23c9aa2ec57d03f5516603e8077098611fa7d7c58903ea067a4ddc53922f124fe03e80790afe5162483c93f137623ec08d89069377045c08a89ba927f23bc4978119127d3eae7d48f89065a098c7d783bf1f55516e4148876a46f01dc014801900f248dc0cd545989aa15e2a2bc775033d515601c8062a8a701dc00c807b00561ddca24d35705614d8e35482aea61f123c9b1501185623d8e00c802b04713d4603e807b261d1eae7a887aa86671d1c1994f51a8923ebc0be8f628f573d44808433386661d943d588d0a8a316bc2f8544f8b2a157a94ec07d00f24a72a26c03900ca485c459544b915a237a7cec6d10e213d467ce81811ea151260bb81791e613dae0be8f6aa88f0b4c10a8258a88b10d413686191865510e91c9441a35e04daa1fc2cd286d50f610d821d0e7150ee39c821d06e950e603982b70f9d50de10682588f2f081c3cb543581da0f14181543389260f5c3188414a86318c4209542f81f6473aa16c4570b022452a15c07509222252a14c2c50372479aa13c151027941462e485a2a09f413c2e485cf20a1413e86e85cd209d50963a4877ea84703b4a10c1bf019d507e076941d8382033aa0dc2cb050a0c1c34e869291b323644635419899e157aa05c05728154f2e26d93caa82f17ec30d5415a7de033c03c8374a81f0d8c3a981bf281d42be857840ca8273cec0a88f20a81f503c10054118ea6503e2a8940d86b61db2a05c05b0a514d7e07780e71e711c6e2448427066f4d7c209432f865e1c6c19b52cf87824b3aa04c28904e5501e33c880ea80b00e40415403884e104aa00c55b0881) (ReplayFast.packedGroup 6 0xefc7ef92109f03044406280b527120c0a7bec9170bba054c4754917922617740a980db016a016c02c8057002e05d40c08177087242648038f81204606a404d8287122e47ac14d9075214e48fc10382bf24bd245e02b805b200e016484c90b1122e47b413192670f5e4334406836b27c2429a7a0d4f123d925262c0847e922f016c15c82c5057e42ac1b590a09227244c0d485dd00ae016c02c8ffb02a6036c01d843504ce4014031846f0f623d043de951c922717740a980db0076030c02d8023215a245ca8889130eee163c2c0846b02e6405421a805b00ae3df4802901f25165472489c11100b6015c39e877329fa3ad47858e89034603dc0c0891307e22522a88c91700b611bc238877725bf10d478550ad8bba548c3fc95210f66054c02d805900ae42b47fd80f725bd42b6a8f815301b604448f6923f2a4a179c47580c5016a016c9c484c308de0c1c85645e78bce5442a92c05b002e00949ab8edcaa4317740a98111269a548447555238b8e17740a980db03ca548606181750046016c2ee951f202a05cc2be81812a4211b421a8f7caa43016c7448776aa3f05dc0ba805b0186008c2c3846f2a3e05cca908f0b2a21548622f858700b610cca9087291e3217842b955218b0e5442a8fc05b1d825442a8ec1812a391e6e039820b0f35547606a8082aa37159498255198ec20d5aa8bc58703f54a5e0239296aa2b161c982551380820354489551188e61ddaa87c05b00b21d7432345dd886a1772a86c32d116d53ce3ae8530a12f0a4c0424a518bda245a2eec42b14a2016c2ee8fd9887243422eec05b14a210ac7ec8059212e015c8028f0b0bba245c13388f1029a53cc82545dd80b6294421585dd00b2425c02b90050bda412c0a6826711e1541e301861ea9e7541c3bb4a5188562942993c47525b11e8e3d184b694a3016c9938a5129e61772a85c05b00ae1ccc3968530a64f11ac99355098e6214c2a83c0c3016a06540fd45dd8bba1644a0554fb81ba098c15c94f7912a473c3d7800300c54c9ea7e94fa9e3710d421d90d2949f1a9ca7b45dd88561772324c20b04751776527805b14ae19245278f1b00b6177421d8f19086a53ec86951e1857e478286ac261264d3c6e02d90eb1e3610cc21b90d521d2541623594faaa0706d493355018d521ddaa7fc74f0ed153f601380170e7e1cf420454fb88da1ddaa7bc0c5016a0c2aa7ac023002e1cfc09554e98eb653a2a75c45d0eed293e52794eb0c9153ce27d8896a9d7153444b534b8ec2539a7f0c58b249525164a2838113853f7e19690cc94af10e421d90e6949f10ac02d8a4f14a310e47ef4a4fa9d610ac02d8fe308763f842f0830914ae196c3338a512696293aa78d1af117553b63d088c6a9d7171c32454e590a2478c89a91e7001204e2a71c6030c4150be399872d0a59492e26984fc92ab0b14933491987022552324c6490872016c215843b086a246478c90d3285e439a48cc30900b6492c78590d112321552324c42b0872016c7ef8ea3122e10d44b38fd88c8b19243968644a9bf162c4fc54d7818602d4100542f922e259a85bc435085642da85cc4212171244e0c08912a02b50bc80a817d1ecd50be0c081771ea94d963ec81369f1f054c0a68f8ea6c3016c02b8fef02963eca9a5c75d29bd4b9e3a1877ca4771144349520d8d5e026424151bb878208024afc75712bd43b61eb8440a13f06bca175085a20a05ca819c57f0eed25be46781d11126174a489c08325ce047a184c91311860c24819854f0872008c00b812b018602d4100896f140226c48428968a13b004c0029360a10b0464a764913922640ce4808439061140be352861ea0170bf41e7500180ae25d2099c135026646ea7ffc427086242da7fec7af109610327d5d3650105244e48989e18eaa0d643b54913861210e4461891313c13e2e539823892273eac02c80570046005c2a78a01136204ac08c89131f153eae02c80570046005c3a9854f0ed628044b489b102560464489826f029a3f0c1e28faa9fef04642784fd7a47e1ebc123889494df0f4c9a549e5a47a0bba488c75311ed0c263a983090ed123de02d805709a614b22ebc84507e90c262eb88f7061224424bac975029a054c7c649759f5a052c7f6496d84a21f7c09f48978046005c0954309818e030c2e2854f0a1e1cec4ba876b13ca225c2c08777018e031402d80590d4e1a8437a8649018a1a9c05a86af06121aac02b8023002e04ac819896d29e1279648b917692eb031c06185c50a9e143c39d80b50046005c10081fb0b061ddc48b889712ea04ac7e8497580ae052c800489786b23ff444b89689223153c4884919922e13e43bb4917818e02d435384ca92231d4c3b588f70ea6016c02b85310e66016432389191222008c00b812b122e052c0a68fba9233244406180b50046005c10083c106b204ac02d891702963f5c7f1832d0c5a279248bc05b00ae402c215891384ce25a2488c05900ae008c00b8fff029604ac7e3490d921a4274314909e921b18b431590ec91ff29bc44648f791ee23f63a9876a91ef24342eb89210a66005c012876711ee23fc47e823912ea537c4898749122e1e0247fc92111fe1d2c00b8025047208cca6f86ad1226174444690f70efa1ac435b870f123123fe3a5832700b601642e8888d21ee1df435886491226483435b891891ef)))) (q (q (ReplayFast.packedGroup 6 0x3edc2e485cf209e13a47dd4fb79f6e436c2e5904caa73346c7f3c66918013ede2748fe70b963edaa9bc5370a722b8aa9ac92b06fa26b27c7c1571f1d533606f94cc90bb124c42e520f835a483a8dec1b1237949a606f9268a19f037c86750ab894e42aaa24c771289149c606f9270a97b01bca5e4f9581ca3e5295ac0db2569414624590508e37037c38d48cd836e2332957c2c1072548561629214a3bf12348ef47a581be1e92825c1bb209540ee351903aa12f03b495740438086425a78dc42b1e354e7635a939caa6706cca5b54998e7e5262a18c497286154c606c8082a8470b3ca1153e581f64f929adc04126b54c7606c931caa5f0b0413948d781c6235a46ac0e111a9231601c88c4aa4f160ca9350b78afe42daa56c217295942b624390aca137071c84d552d838e3feaa8ec0412a3948362c7920ca8a31d64a2853f985b64fe2a95c38723094b060e692c0a797160c9e55341820a4d02984c1c126114e9635293a49167034c4594f738d3e3dca488c54f122115b60e3856ca2b71a348ad55298c621e62a93c16b0aed54960b595238aea1cdc1ba5521895a0b5c06748ab91560a5aa8fc73106dd54461c0894eaa07540c4cd869f133d540e35686a314bd53f60fa9496a16f05ac85b54f98ed2143432054d7841a095a455c6ab11561abc1bf899a915722ac35786a713430dfc4d048ab86fe1abc332895c902b0c5c1a742978d4e274c14b86af13160ba44b0429780de01cca6b89d30d521a74352898b13a227249c788ab102a0a5c1128960a9af53e4a6b86af13154df63ab937ca9f31a844e854d7a9ae258433789d8a9e30e84a5f54d792c201bc03994d729e222ac40a8297044a1aac4e454f180ea01cc34094891ef61ac40c389df0ea24df2a6bc37b135d5346166825ca99f00bc00d8238909f213c000800d215d52b619c825aa8bb22549c3c00d081942769c38764849b4274126540f8e6a191a9fac6050d3e18829f9c14d12a94f8e06e8798a7c31cdc1a95361a35e019296fc3c1281d4aae1e29046a5170f4c208526185124aaa92fc4a705ae1a3c3794799a13a1e62918c4ad039a1e2c2e2522f841652b280cc04f02593dae1c0838319013d667ac8f6b2031484607880ed0be9434633190d0a3db455470286b31c15455635b86b51bfd43ae3af86030c8143a687486550cde30d2874cc3b0cb2380a873c3750532452252bc42b14ad438e3b0852106a5434e8688dfb0cde30ca868c6710cda316a559c0391565433e21b85cf097131ae3ef813c846f083c11b4b25964a018463550b789aa15d2859c73924b642c63078034a15b0f5422050ab8d1e50b2853c5ad275d428610a91549567034c9fa806283af314c0eb8ab2a13712942b785c4a0eb04148d25055a0aa41d45a18227169d41d6111822516cd41565938b3704522ca2825c18d28ba05ca823c0ed03f20804181830b0b12540281fc01f07b6533a378c1c907691bbe37780cd0de140ee13e82aca07348bc0b0442d809a026a20fc42d008a036424483d3083e21348f1884510ca0fd429c84b2a06b18c4a68502b8b1e068a811c6ab203f1cf487f500981b6473a802c11128c51eb63d6877c9ff715bc0b94fef80b6015c3948fdf8e4a14c2528c1a914a13f6611986229f0716040b94f8184e6204ca1c4f59830205dc7ac4f418b0e17da528c0e1239d0fb621583ec949f11843bb479b83521e5e07b81388bbb06dc09c43ed80b60fb485b805b07da3bfc21c950521790fb61f6805b0f3629442ee843b21651776528879729fa0fb42ee93271e82016c52b8f8308b210ec0a580dd0186016c02c909b149e438c15c91ed07821ebc3d887bd27e63e048754f8388763e0a7c0c1b728553d0602d805708764022528c79729fa17741f68a511e813d9e1bd82ee9e831e6c02d80591e82052c07b8f670782535c2f18439213242c487491ed036e3df63d787d902713d9e7a0805b00b210e4a7c90992162433415c80dd2a053d0602d80571ef91e5e1f6805b0f2e3c6c48b8a51818602d452885ed220a07ea527c0dd00b6016402b90092136433c13182b92a051e6e52787970f35293e1e28a4e922f10d47ec4913922610dc21990d09227434c21890e68f370f143bb80c3016a163c930479780b653f496f43ed8bba016c489903f07da40ec3cd805b0f2d1e6e02d803b1ece034c3cd89170f7e020a48bc05b1ece034c02c903502224d8401d87b304ce018a3cdc05b1ece034c02b8fef01ee016481a811126c2031405a9015122e411c0da82c5065a4cfc93387e104c220dc815838f076e0c0c14382990f3640e248bc0c5016a016c1df836b207248c43cdc05900b640d410582bf01a609cc40987c311650fb62ee805b00ae244c7f780f700b240d4088936123da0ae43d7880d0fb24cfc82383ed0f363d9c80a836b27c640e23cdc5dd1226016c1f6817502224d8402c903523da1edc40e82b904c6037405a801701360a1c1be82ec8f2f10e421a905708de412a1f6c05b00ae3fbc07b811126c2016481a91ed0f5e1ec48d587bd01ba00ec08f843920ae245c82583ed01061e6c7b39039244e40ac3cb807508be415248bc05b08de020c7b349139226245c7a04f7d8872401a7a0c5dd02a6016c02c80570872426480390b101ee3d0248bc4391efa245c48985dd00b6016402b90bd2132401c07b8f81076e) (q (ReplayFast.packedGroup 6 0xf32adbc7530e761ce418b95b5828e14c2ad9cd691ada35846a28d4f1a5243c635b8595096243c2991c73b0e9e1e34253845707ca0f9c991417ba77a05eaad8c8832b4b133ca4555a3806a0c7caccc4df0e714ef625384bf0e194e466a28d4f1ad635b42678537291645bc2755073a76e4ca2838c4df02864e427eac053047105ee4a2958900fa10f422b802707ce0f6c9de8fd505360bfc14c92752b2e188c7ef877308b656940bd9073075e0ea48385073887a0dc4a6987310f2241c65c583792b3105ee22b8031003e04b41ed802704e210f483883af075252440bd507188ae00c400f812d07b60f94013913f00fa0dc4a69830f0e621e44ace81cf0262568a814c3f1044e41cc81485cd20e1569622b83e507ce4c8c89f95b106ce569439c55b184f609e41b894d30e62095c38686470f994c8e3a795ae9fbf115c1ed829b00fa0bfc1f28279227e120c986872b06e24c8c7ef4fd5928a115c1ed83e70c3e09ec4a28457003e08e47ea55af8e720d9c3c8559d84f25674067558d875e3a5a7eac43d128a44fcac48457004e0f941ed8031003e04b49de958d0566117c233807d04f2024406795871fa95666acc83112b530e045b9516d84e205eea9a817b2b520df45b18b6f16e22d6c5b08fb79f6e133c26c916d291556665c28b8107022e0c5c78b91170e133c3a185fb22ca522a0bdcd0f16ba344468e95990b2a05ec0bf8fbaa09335145b58d171a9e34148248d6cab0f17cc3bb94912b0d3f5615980911faa5676a4881bd2a120dc27eac2712b5a073c1d783a906ba3f54ace55ab81ca495aaced5392b5256ac1be959d16dd56ae6a08d5f2b562d9aad6c271026207241b894d31d2e0c3c1ae95a31fab3f545c055ab83be16548214fd597160de45c28fb71faa17ec3418381114a2e3c9d58b729fab2e1c08d8fd4ab472e04a9c95a31f6e56a61be8b64ab473aac1be8b6f2b462d6aa9cd5391a25568e1c38332ab1b563496b53bd928a115c1ed83e72b1209c40ad836d06d64ef414c86232b4e567eacf862306f2568aacfc43d2b3e557aad3c45707ce0f9439d8f7525ae1ce422d95a58ea21f3438653bd928a115c1ed83e704f64ef4159861f2b41568e1c08b8f16fe199c5c355a1ab36115a7eec59507e23f72acfd59906fa2dbc5b3959d8cce2d7a824c59503be0e1c824559b803e08e2accd5911a19565e2619366a77b251422b803102e606ec1b5815b07b60f9cac48271087a0a7c22f8467277a563c74b85f32b2b2e2cac9c38106f22e145c18b91170e3d0c9e9558f84e254d45c0959106fa2d8cac78b66ab23343c689958fa6ea3d0e2fd8f431101562613c807d05fa560422b802700620f6cac295892b16563622d8714ab171ddc241872b098e4bfc1b8558985fa560403e809108ce033c3bb83992b0f1cac1b8558586d605ccac1c1bb0799560625f84a70e2125168848944a94f0b54a5393eeaaff14dc278557d85f60aca884c58102d644242ba48d991b21d92abdc6010d7a1a124a2c9452aed45568aa8e06aaf339bc2588e0aaaef1604abac5752ae71ca43bb557196da0df468c556f9ef61ad4453956d91c21dfa87cd0f909b13aae5b8837d1a393aa620282310c452516aa089449d3f3aa474f877b1d5555ae45688a4aad31adca125567837607e2ab0c1bb019d55062b885810892113403e817104f61ddcaa0953d006a131404885f3090603b4ab05565898e0bfcab1c4832ac3014c1594fef9d4a2e161c0837917093a965b2837d1a213a5e9db8790928b3a5c2c0836b0eee1c943c889451a663a6e1c08ba6928b1cf439d827b06d605c474b8fef08921134138807d087a0a1cab089452a7a00d406880f1098e0acca9d8221009e3a6c7528f7eaac31cf439d827b02e23a5c7f7858108921134138807d087a120c4a2953d006a014c15982ff1efe54fc1c08bc1166a089caa44a998232046c54c555f9ab234a43338d6a93630fb44d8555d87022eb2aadc5350a6e37eaaacc3791b35555e1c08379171a198c5c3555587e2505aaa9cb5f06fa342aaa8c2cb0615553e38e86829fab3f447d685cd1fa955361f68936aa9708e41594b81aa960e041bc8b80aa972d841be8d0caa6b2dac1be8d16926324c4a9a55478f261e443ab925eaa8b0d841e54f758e9e1e42763c1bb03fd3a5e7f785710b021124226827100fa10f4143817106d609ec3bb873b0e4a1cf43c895412a7a00d406880371d2e03c40778459098e0acca9d8221009e3dfc74d8ea51eea02143df87b31d8e0604aa54ec79d964d547634f759d0a3a447498e811eea06e413795469d4b1cec08d8ea52a8a55262fd8683114a227430d83f1165e2e7c3378ba09d373aa474f8eab1d3606e413782c92a8f126437f919e9d2f00dc068873d0e7609c4143848307d6014402982b301da0bfc7bf9543010a1efc3d98e972a8e5524aa5cb31176219bc5d75549822a06047678ec504da10e403455478232046c75295450bf61a0c452889d0c36089c55955458e7a1cec8698bcc9d4b1cf439d8bcb173a199c5ee4e979d523a942e68e96aa873a3474885cd1cf15506392805700b614c27f7c581089a025c7f7553f87022f0aa9ec27902de033a7f7c1711fdd24c61c0837912613fbe7f7877697170de41c08b8a9fdf01f47f7553b85ae1bd27f7c27b1fde00d2827c3ed209b0e0449b4fb78a66) (ReplayFast.packedGroup 6 0x2e346b18fc907020de43308b869f930e041bc8b8e9ac72e047558f7b0d6a229445388e117521d0c3bf83851ac60df47ee4d639a26343cac885fb099e056c6b14ba996de0df468d4b8da0fe55c20bfc2711a0a161c88187770e561c940bf87a916f20c8c1c08bb10cc22ea2191c72506460e047138fc9099e2e347bd874321392e365e885fb0d0622944388aa309d90c8e3928381177a2f3c5f284cf1ef6229443885270a6613b4191954896f32f2c5bc8381175d2de6138838117c62e345e68bbb0e8617ec2678683114a22a4456888306224dd45bc815b1cdb0e54a694bdb894e1bd25e5c38117c11ea6aae9103179639bc7218bdb1cda1d0c2678e270f5105fe6828dff02fe3d0e69d8d3d0cc234d20bfd1031e8605fc5b78fdd8cc22d9a0bfd10302fe3f747f28f7b0d6a1d0c45488a7110623849ba8bd50efd3f963308d5e9fbb19846a0417f9a9235cc267817f1ef53d0e6a38b6d1ab6133c2fd868302ff2294454887111064dd40bf84ed1c4f14cc2934d059c4e3d0c68283811f9b570c5d34d059a0a0e045e38bc10cc22f12682cd0507023e147e4939d0cc22f427e4c66117693e165de939d17c934161c08be31a0a2f327a1d55d2a7e3d0c5e5c38117ba19845e54f439cde390c5ed8e6d1ca756942678537230d389e6ff8e271a623906ae88d3e9c4f389c6a58d531c7f19846a84e279c4e38a43308d41273a357a718d37502fe13b2714cd49273a35ca713cd471ae2356c70acf432b4937fe6b58d590cc235a26f1d4af08ad369eaa3839b17024b246f18de12a8e0ebc1cd8271087a129c3c384571b4e0f941f383db012256bc3b9848301e20acc110838106f255245c34de3aa8e0e6cab895530cc619b46ae4de1aa8e0e6ca9a4da788ae009c9f74c5597223aaa5eac38517a7056c1b84bbf8c0656ea5a0c38117992c86185954a8d0b45bc27741d7928a4c8c39d817b04e210f43bb858708c2075c5909507177e1a145c08b852a0e2e4430f872d0ed214ccadb8b412b4a133c43f888110e2229c276957b02362f525a0cde3189a197c720468597a6574cadc861f0bf21a1445488831f0a31545a095a51ac319646a14bbf97162efa5ecd3d72b492c86a9a95572b950cd61bc8da683af1cec3bb84610b0e0cd4253849b019602ec4a2932302f609ec13c913f04e210f45be95cd164235845ec81d71d36359e6b3939d07022e926b3d5bf1c52385c3a4957b0b2a523a0ebc27904f65734a238625053204a40fd8d671ca62a647f28fc91f9a3ef47f58267228618b40eb4d67ab8e41e26b1c8ad061e0dc25ecd5bd179204a40fd8aa320a6358c359838117b1358ead98e0e97930e045e44d6197a656e4138861f13c218942fc82990d0a229c47081fb079a0e143bf94250e96340a62acd471fba358a5e9cd711ace196460a4b21977e2c845ce8e2d1c3a38546ea90f11c4d2e765ce8c551bda01845894b9d9ac21654ad284cf10fe220c43888e31bc22e745e98dff023656c26f0ce0717b656c26b0ce431772378471f811b09621adc0948fe89643391c5ef8e571c62046c2678e0b2af214d4276886f111e17640ed8b20977f353c6b48d6d1a7235146b085952b4a48045cec7490d6e1df25bec73b0eee161c991827b04f244fc138843d173a2784ae695c521b60e045d98bd117c62f645df8b7d0bf6522426783110e9a55aaae6c9e12b995716ae295b90d0222a444195cf2ba734c4ae8cd3b273a34caae7d5cf1a4635343288d4aab9f56946a08d430c9a351aae2cd711abe19346b355c187022f42ad8c53509d9436ead890db070257045d255b187022f0459a86651789436e86d939d07022ed43268bb6a1b7341471d8e5d1fbb5694a52957a9a0b17ec3418381115256c45dd4b9d887a44fc13c827b26461cec3bb85871a0a1184a9f95c52aba04a47ee838117722f2c5ce859509620fc486d4d059a9e35a46b68d391a8a133c2ca948b1106238c4f08d050e961df435b8d612b9b095c32255cb9d4a3aacab895cb273a57261be8d0e866b25140bd873b0eee161c233845b066956ee3a88640aaaf0e041bc955716fd3f767308e071c5a390c5ed8fdc866b0cd422b801f07b60f9c13d8279227e187c11c82b32b760c2aa9acb8b2a6956de9ce9029870240a283fc381171b0de45c64bdb97b6046c716502986f22e0a5c8c38106f22e425a0cc11273a301a19ac4570062007c09683db07ce0f9401393232a7609ec89f827100fa10f4adb829905f6188c93b95c9066a06ecace433593c20cd4ae68b4107022f0459a866b172d2d065a0902920f356cc8169053a0a63ef2816c6b50d7a3802814c3232b8e56fc83f90790b9a40b25a0c38117662d045d1902917a15736ad98c371bee199470355b38856245a829cfeb0b9a3fa219ad5b3066a3e166918d4d0cae354219acf852b721a04452882d2b961cec3a985310e7204c4187833503b640b4a229052866b2b745678aa70e92090c19a55cb96c64e745b655c98e761d443258739062e481aae3c11b02322a7c9ce8a96ab8b0e045ef55c3974a2eccae0d39d175d394e35a86bd1ca556fe35a86bd1c5156f61c08bb29547046c08c8aa2ab7702dc1f280310e761d4c29894af062e051aadcc6b50d7a358a7c2cd7116e2359c69786b309623e140c28fe8ab6f115c018958507ce0f94013913f00fa56dc05b83992b3a))) (q (ReplayFast.packedGroup 6 0x29ec589874327ad009e013907894f729ec71f8e5694ef26742c794d31c8a29dc96b8e2e94ef09e42c78a7725ae371aa9ac3791b753d0e1bc8dc894ef133c04c858f087a4b5c53b8e711c7e3d0c72a4e458b1e4b5c72254d3a6463f746e3c3791b8d28a64a2817b133a09e404c858f227e09c421e8e412206497c5148bc5149636dc9df94a927a652be1bc8da2a7a702642c782710bf61a0c1bc88a9114e220c47093d31aaa36829e9c59529164f4c973918f099a056c35e83850342067c6d294d30eba4acc29854a98e86026421e84ef1c524ddca47d3d70b1e41fc2998b1127cb130c2f7507f899e41fa9ebc11924094efe9df83791b594efe21e84ef1b9b0de434185fb1b8536de5e2858f25ae36bc6db83791b5536de5e2843d09de4ddc2c792d7013210f46db8e512b2e130c223920d0eee2c6408c840906ca014474e4db7899e1654ad2887f10fa21c444793890a722c626d7c3791b99292e13c8bc524be39046db8a4b1b5e0de46cf4daf8e863554138843d06f236bc6d8909d8a6e36e62fd909d0d052f1692f82fd178a560401384569497292c5e283791b7136de2c792d7148a2f1451fc3791b6d28a64a2817b04f2497c2c780992206267451f8ded14522f1419a4ded9c8202642c7843d099e37b4acb84c3088e48342f783eb0a6613ac204886d00a221ec0d0815b26e937b6267858f013210f49c88e630e8638a46f6907e9cc7398c3348c64a723133c2c792d7087a39547388f438b2a522c43f887d10e2223c7a193898ba613b40e8811127113d0e29c8b1e947f09e492f899d147e2f146d9c3791b6537fe1b28ed6933b39044ce4cff91923f34451954e933b09c421e899d1bfe33fc8789391277e13bc7a153bf8d0617ec6af8f7b1ab543c62c792d689df133c04c858f087a2294454887111064dd40ad81a1022213bc1f5920d093643c29dac74b070e1dfa67fc58f1ab235a496b8cfe9c7f163c03e81f52952067ca4b816323a537fe4ce8271087a4c8c6ff8f8503ba4e445d68f4301324ed42678e3f1a023fac6a54e3f8b1e17ec34188a5115221c444993bf1c7d4ed626780990b1e35742fd8683114a22a4438888326ea056c0d0811109de0fc469653919a8235249bfc6611a8d3e1604c858f094e115c018801f28e20dacaa34dff933a4c8c6ff4cff8cc235aa4cec2790132163c138843d25ae440c6a1925f133a34d46988d3f136e34f42fd8bc50d06343445488a71106238467f8d551a6533fe2ca93d3231e54ac0ad838529a633fa4cec99d1aab130c386499d8b1e4b5c04c843d26fe133c70a8d551c52352c2fd86831152220c9ba815b034204444ce8ad89aab163c6af8d550bf61a0c45288a910e23e1270acd5d1ae638546a9537f8b1e4b5c6a08d4926e719a4603525f8132163c03e84a708ae009c1ed920d098e033c3bb81630e56067c0df8370a2073a5c839836b21e3115c0d090db8062007c095507f8eca2324437887d09da4dd4088815b034141e6063845697c735145f18d389fd714dc7e684d883bb0eac0ee4fcd8b1e2324467886f1f0b224c9df4e418b1e4082714c4cf0b1e569443f887d10e2223c9df4d4dab4a165444188e30ef9350e56f8d2900c2303a5f1cd6b1ada163c6a793910a6e569472983eb10fa044444793b4978b02642c7807d05fa4e6cac08459098e562c0b180ce975b43fc392878c9143161c96b41dd8eb61e520ebc875114107563ab864a82ff0874107862082f7251489f8271087a09e40bd81d702fe1cf41998bdb03aa43fc0ee83811f9a2eb20eecd311c8234e20eac73d03aa2f140ee8be321fe0e046a18f7b0e8622946a6939d26fe14ec5cb4d4d8caa3fac5db4d43870219b45d14be387022f7c5dc868121fe2f0a340c7430a6e4e04ad241dd8e7a2f1434090ff03b92f4e5b4837d1a292f2eae48b6283bb2f2c7bd88a510e22f4c3018be3273a133c691853b03b92f8e3368d2097a72f8c9ce8bd31a992f8e32a8d42979719b46974bc5978a0e045ee8f8521fe2f1a5e2cd6b1c5243fc6a941d58e7a2f2c0ea838117c62eec3a18b9f0a764dfc43f95a521fe2f120eacd6916da43fc0ea4bcb979635ba829c66d1ba92f2629b8bc89fcb14dc6f6c53b1bd937be29b853b1bdd39ae7f28e6b1fd7180c7f4c75d0c813f9632e8c6897a71d2435e957b0d82229c1c2956c8d83133c30087492af6229445488ad11060c3c5e993748b3b133cad2887f10e213b429a8e0c83bb13ac1f5861e83ab35c46a88d470e8614dc2ca95a5099e21fc441887d10e2238c44784eb25ce16742e985d1085e1b040ea81dd24ad37861a88b73838604140b946819ad219b469443338e7a10f47ee90ff0d020e041bc8b8517022e3c5c18de126e6133c29b838507562dcc188874706661d94464886f10fa13b47f293749bc3129c92f84570c060f6c30f47218e4213b25b2c0ef09951a066f08fdd17522e0439e90ff1fba09ec13c913f04e210f4ab88feb16ca14dc3ac913f04e210f4340879507562d6c26c88c9114652243418fe916d11a0639e8271087a1ac4253925f0d02115c30188a507ca232c39c84d9062e2d6a7f5c37d1a22343c29b8e3129121a043418d150d623fa62fc8fe89c63133c45288a910e2220c7184fe98eae192c3ca83ab04ad3f9608c93e49fbb0e6caa3417f83ae05ec4a2913f087a369c0bf4d63aa6a) (q (ReplayFast.packedGroup 6 0x27223d4c7a913a123961998847004e161c13c85f3277a06eca3b4847aa8255da199c9ff0e7a0ccc360c45b0eed0cce4ff873d11ca44fc13c817b00e201bc21e86c1140e295419989c5145a2f6c7ae8947129e1ddc42386b5146e2a1c5e48a22928f01bc0388f5d1eaa2efc4a34a9988ce1dda199c9ff11ca4c8c1994a078d8227fc472913f02f601c403795891fba28b47ab8f551eb640842308f53083a287c50385951415251e038806f128e061a516c9ff053e11943124a23949a256c510c11b27b1251ea2386311e911b064ff88e5227e09ec13c817b087a0dac5148a551446119caa38bdb138a251c516894f148628841b5836d0e7a09c4360818714fb180c3ae873894870f94086913308ad28b61388bbf030e2e2c3608a42928f10f40bd88e514aa0dac5119547138a09e45ed846108ce29dc4ff913f04f609c44a3894f14420dacaa38271087a1b040c386030c460a64ac283cd02da07ea360c06f0d81251e4e2806f2b9a061c5168a430d831b0435983811f0e251c4a0859512b528b64e28a7d173a28aa511d02113fd28865168a2314424e7451b49c5937e27444e289d3273a277a541d3751281290e5118d67146d1b0654186c1148529566c18a5508c223944ff845707ce188c14c871494ab27fc47293bd08ae0f9c1ed8b1693ff23944ff845b14aa2a6424d845f08b63f7c5be4a5591ca27fc22d8a5515334b5c6824a558936115c018817308be116c22c817b00de342414c930d1d0e511473d49ff91ca44fc13c817b00e201bc4ff8a551532341439d932317b62c840488f571eba1ddc37e884696432a6413c88e51a0a4c8c5ed873b14aa27fc89f817b00e201bc3bb8467108e3d5c7ae870106163d3254cca5513fe239489f817b0df6211c9de8b2108ae02448eb4847813a003400080a900e201bc23384611eaa3d5c7ad8f53083a12d4432884707ea04a40fe8f231e8a173454c89c4964329544ff88e5004e09e40bd807104e201f421e93bd25ae115c0678031003e0f6cac6812d164206fc1d4959522d92c8622b8031003e04b4013807d04f2033c1ed92d7087a2c84ad681ce9643115c1f28027227e01f4ace4a5593fe239413d827906d628a453b8a551b52119c5904d0591ca09c421e8da71a0936a6138843d0eee551c39d8d0494ab239452a80311b13115c6c1c4a70e19295652a846713fe2394514836b06da009c13d817b00e201f40b980350196342414c95a707ce1184138959e9a13032c5bec27b2b420aca52ac8e513fe0dac0bd807104e210f496b8e972b1e564c4a7ca55148229f44a78a2b14f2046c7294a77816e29da4ffc8e5087a09c4ac48fdd1a0a09e45ed8b7c91cb55dc1b581710b021124226827b02f601bc03e8d0908be1ddc3928e911d0a1e444728931006a54f4ab280ef01e254ec73c8e811d260ee43bd89fe91cb0dac224807d11ca54f407780f107993426abb81710b021124226827b02f601f46848931006a54f404b848300a60acc076877700de550c7f74d09aaee05c42c08449089a09ec0bd807d11ca00d4a9e809705f6558a472c8e70702239267fc7590e7113fe339865b18ad135e3ae864a824301f426b84fd09fe0f6c090803498cb19843338d2a98973f245d44c418cc2199c5cf4c3f95ca442c6844b11975a37a42a38b10975b15042a28af4964b032c1da4b178c460a7c24141ff837607fc53bc173017600c422b4a298036007c0b980cb08ad28662c58403278928561f68a1893e30fb44f8494587da2852277c3791b9238a46dd417b82f625144ce8a290b3a2c4c0ea84ef06f219b46c6471789de0de43308da289df0de46d441d59626167453b899d04e20754720843d164a13bc9bb87171ef6313a38bc43d26ee312c3a193d7162d0756589859d14ee267413d82790132163c89f8271087a3e140ee8bad1c822c9426784ef26ee30fca4486830bf21c5c83f85371c9a095c0ea4c3f9c9e3fac6c14b25964a0de43308db0964b0de46da4b138b3a29dc4ce82790132009c138843d1fba38fc5898b25187e31949ce866f188131963378c48987f31143398dd6964b385c3378c3e96272f6c04c80271c7e44fc21e8b13164a13bc6328f7b0d061c5c67f8d818a6e14ec6f94cff8132163c83f4c658132163c73587431bde41fa592cb250cde19b46174b25813210f47258e390e8614dc67f87649627026421e8b1309de4ddc5928f7b0d061c5c9eb8b1a964b393c7148e6696272c4c59287431ef62294465866122f638da592c6611c792c4e7258e3b1c721d0c84e459d94ee267413c80990b1e009c2ce8b1306f24b5c6d54b138b1e10f47ee92d71c7e38d47198e19273a387a2cece410b3a29dc4ce8271087a2c4c59284ef1b9a3dec1bc93771b7d313e1bc8dc298970de46e54b2586f236d46d8866518452c4e138843d264628fc27786830bf62bae1bc8dc08b3b29dc4ce82790132163c0138271087a3f7496b8e3f15d613bc5898f7b1cb2167408c8b2296272c947084aeb9c92313c3388de494f70c441924a77933a29dc53d83351c82267453b8a7b1626312c7a1874327ae0de45754c4b9626133c4ce8a7714f602647c281dd175a54d429b8fcd1896198426c8d80989713646c44b13933a29dc6d98a7b84f23f7453d90531c5929ee04c80271c7e10f45898a7b1c5239bc3378c649627390c3378c4a94f7) (ReplayFast.packedGroup 6 0x505c1bc83f11b35308e6118323087a075404c8e3706f219a46124e378e86523c71b4db1861e0dba611c323087a075404c8e2906f236c43348c229d4b0de46de4c4f98560c8c21e81d5189e35246a984cf2b4a165443f887d10e2223ca9b9388989f0c8c21e81d50132313c7148e979a9636be3348c08989f4dcc6a04c2b9cde36bc62783790cd230aa737cd5f1ae62e763348c14962f39bc5ce8b169d0300cc1424e6f82ea0752735ca4314aa115a5cec3811739395e0ad83729c9f00bc1424e3199aa569466f4dc181ce026a6d3c11715c92e760ba8323087a37040ea8e4f0bf60e0c5ce8c8308b638c46d34e4f9b8205d40ea8383173a31e422d84610e1a541c0ffce4303fd37060ba81d51b82395a718c38318ea22a471888830a66393c72cc58727c9395e0ba832303aa0e0c63c8e538e7a290c3bb845708b6360a727cc752b4a31da4e2c173138a0dca191c6a70645393629e871e9acf0c5c9c983950eaa0d64850834e9a0b089c5fe4b6187524fba511c38316cd24960b783af0aea1cbc3c843238b024084492832316c216041998a231a0a526c5b38b690ca62ca25b0cd6712492d66188874d0f4124965ac89250b020c8c1998b609c97228c9bb4e458c4a188420290a496b30e04191892516b1390e91087149c7f48b438a4e3b8bf2088431049258b02408449245718ae21ce25c4c0ed06062d5e06481f8924b24945c483230b020ccc5ab4e3386fe346a5abc5811c660dfc96b8b569c674b5c5b74e2d99e237b61bf8d6a968b046454949e786f22d9a492cb89064637b4492858106662d3a492cded17121604224832300fa38b44f384c30be60ccc1bf89251c662d124f3ce2d1bda2e242c0832306661604224807d087a0dfc4928b450eee1ca4395857502de457c4f3827106de0e5c92987149b7336e49c94e3986fe3282716c3791bd9345e1bd8d169bdb2e241918ded1c5938ce38a81ef22bd38b62c083331c5a1604224807d168624ac5ae87770e5215d40b7915f0e2a116422f8b5f07e23a1c14a8ef49c5b16745b34db984e236e26f6cb89064637b270bc37b18e137be1bd8c789bdb0dec6f64da79b4e19f26f6d3cb16853736047947097130c8c1c08b889b93130c2f94b899b922e226e5c2d706dd37262c08b9d1b830e0c3338c709b7f35cc35e8d649b771d3c3c64db786fe2d126dacb4306f62d726b3c3230702359a6d4c4af1b4f1ac43864d679446292a5c1c78d0d6219f25b0cb8316c1358e662837f1a7134261bf8b569a0b0dfc1bc8b4497b71ac49da4b1787022c5a5e5d4e30c8a1c4c87588b8948700cc00f8a4294ab033405d8a549793180435e867c973b4b5c7b54b9181e20c0a5c5d4690e192e261c18c7894970df45254b8586fe33125c1c37f16912df61bc8b7986fe326a5acc38318e52d4e5b58b4f86fe2d4a4f3cb2126ee0dfc4528b59169a232c4f34b2186fe2d3a58bc38318f92c4e1bf8ca494ab0c0cac04a4b870631ba521c3e707b63f6251bcfa51f7a05e479f4a2d86f22e22514c57d0eed288e1cd8e970f2215a4504c731228d281e1d5875b0f2127fe18b93dc93a335643348c0e91cb1cdc1b8459d8b060cce0b59574864716040bd952503a907fe25386f883ab05ec191913f03aa032c22b83e50b3907560bd832303fe116c199802703aa1c32199d13f06de0dcc39b831f0b3a05ca0ffd02103fd075603e84a705ba07520ffc17b06461ea4013807d03fe119c22d82af05620bdca67833311ca271406581c508ae452cacd49c582e64c0a472c36f06e60c7451482388667211c1d7833302e64ca43988374908f547c3c841ff82f60c8c3d481ff098617cc3bb89c50e560dd453b81f883ff05ec19187a903fe2e022cec59d06de0dcc39881c30a6107fe0bd88e50646563496b87a9087a211c0ff49c5837606fc1b9484786f2211c5c2499d862e0ea41b741ff8646239406584570062007c09683e502f644fc0ff859d838a0724a84837483ff5634065845707b64b5c3d4843d06de0dcc187872b062e07fc2ce90491d4a26742fd8ba917963aac3a184cf22ca56924cecd411aba357c7db8d0091cb05ec47289478ac20dd2472c17b06461ea489f817300620c7c22b836f019a41cc83883b4908f0e045c88b8f0d022e0a3d4c2fd055a0abcac084670552115c395803106ea0dbc0e281728647160481083228e2f0fb4504459d88be4c341574333a4ea16740ea432380fa05ec22684490b02548c191816f02e224c493a81d506660ab4157821108be0dbc2cec2dd0e210cce93a8035012e0aba191c581089201f43bb82fd27a21ca439582ad055e15d41b7809702de0e5ca6d80ce83ab49d49e480ce82f70c8c720817b06660c8c4ce859d1626075438b417b866644fc19180990b1e05ec138843d04f226748818bc524be1ea45258db7277e52a49e98a248f5329046f68a2a86674424191c17b04e201f421e82790666161c96b8847004e1ea4191849b08be130c26280cf1b4e2f6c6b1858700de43fc0f783991d223a1474985f10ef614cc4ef8a23146d1ea680f833286470ccc423913f0b0e4b5c0bd843d0f5223946d390ff0e520c8a472c333108e009c2c393bd2b0e02449b347a98666211c89f858725ae09ec0bd843d1452290c4728da70647161c96b827121fe1c943d4894716f20c8c4a7c3811279251e4ec89d30cc2))))) (q (q (q (ReplayFast.packedGroup 6 0x1dec8214da58452089c5f94d1d859a1c3a68dcd1d1a3536263af860f0e7135b6114822717f5355e1c08bd69a8b42841b74d1786ea0dc416a82849a23199c60f4d0986fe3262013c02719871a9c99a4c51870a0dca4e2d4cf13892f8e39a836e97ab3dac5b74bc5870234225c2c22518292d3e3348be894ef1a94a834a43844631423d4c3a706dd192e87b9184866b1d7c85943238e7e1aa4819417b97aa463a013c17b004e34e45c2817b004e34e419187a906690f9e3528a42804f2f14353864b0646009c89f807d17c629dc96b845b19861c3472184a708ae00cc1f38b4e99871a9c96b845b0e1a129c37c8457006234425f1c6a70c961cec882817b17012f163538db90c952dae352870c947f1cec18b87550e71192e1918a3f0c961a945f187a914863622325ca3f02f60c8c5b587a917960c8c35387a914ee009c89f807d0c96129c22b803300620f9c6888cc3098e116c2b08bc49a2303241cb82d706de0dcc395908499871a9c37c8b4f850a4e4c38a8301240e2f1439886468c970c8c35387a902f6009c89f807d169e126c263845b08ae1ddc01983e70e561c945e2839706de42843254bc5819e0a141cc836e969f1a9c386464b8c962d3a3d4c6a7178a56243d44bc585fa1a9c5e24bcb86fe33225a7c37f1982193c6614b178d524e6a51fc17b06462d3c51f8dab162e05eca4d8da50c9e368a5a7c17b064610f45a78ba9147e367c6d68da10b2a2f8c5e584ef1b492f8e352873d0d812f2e352913f0c062f2c30f84a707fa115a51fc379147d2d3e0bd8a3f169e0de45f18daa984319f48d392e697c705ec3348c2097bf0c5c1bb4bc9863e0dba5a7c17b295e28fe51f817b169e34d45d4c6a5203d2d3e0bd8b4f1a7928fe0bd8d3d064628fca4d8d370c9e2c5c69a4a3f864605ec6988d33227e10f469f859516d61a9451f8a4308ae12fc2538bcb09de34da5b5c17b1a7a34d45a7c17b0e4719a460244ef9792469c6d8417b82f61c8c2778a7715d62c4c0bd8a7709de1c8c1bc8aeb9a2e31f2277c17b09de29de191872315d513be19184ef098605ec35385870e462f7a277c17b064613bc53b8b178e461a947354a778d4a0c8c51f8aea89df05ec19186a70e462bac277873b220a292e5a78a4a94ab08a41138bea9497292c6da44ef89de0c8c0bd872315d62954575802708ae00cc1ed8a770dbe0a1458b8b4f86f20e046db4b2187022c8258bc6a7220a163c423872b2b1a50542638b5294ef115c0198a7689df0c8c0bd872309de2bae1cd8793108e129c36f8e8108ad13be191817b09de1c8c353949b004e01f4575845700660f6c58b86df050a211c1d780cf098e2d3c5a9c58f23212d3e5d4864f17a52c5e1918457006605ec3918a778d4e009c03e87930f1a0eb41d787310e4a033c142910514ee0dd2575c17b0e4629563538a548e471a9c191802700fa1c8c575958d20e649d2277ca07293610f46a58d5d1aae340429b86010eb21e3435884d91192228c33e417b8d4e05ea0eac38116a105ee0bd81d50e762c5c277910516a513be6dc81d5962e05ec277832303aa130c5b58be329fa2d3a5f1c4c30b0e2f7e2f98a551a212dae5b58c7d29fa345a0eac323162e05ec27784c317be2f8c26181d51ad62f74a7e8dc683ab130c21e87430b0e07542f78533013241fa5f1cd45177253f46d94bdf9ada2f7ca7e8f4289df05ec19184ef087a38a47188e271b522f8c72a4da99c6e1d0cad285950a6e220c43e88e3111e1df46d485d09c4f389c7184e3786fe336a718ccd106fe3512714cd6d06fe33ca5f1c68117870dfc67844ef947e05ec57582fd09de398c73844ef864610f40bd8b1717862f8c04c8db309de4e42713cd6b0d02353a5e1cbc317721a045ee417b82f60c8c713845b25ad389e39d913f0e1a390c25386f908ae1d4401983e507ce27fc12b86469b731cec3bb87238b1e07520bdc723203e05ea654c379195105ee0bd87230646161c26185f31b063446013807d08ae4d9c00f80e7297252c404d872b06ea0dc40f694a682f71c8c261817b03aa483404c83db05622d3602984088e470c8c3918b4d1ca52d2e1bf8b4a989f313c6884db18d7a1d243be4b4d8e4628fe72081d48e472c5c191843d147e38dc7378db1169a36e471384cf0e460dfc71847238bf6220444188a726ee0dfc1389393192a0c443a587229c4f0dfc66a4db986fe339a5a6d13f087a1d0c7148f55099e3aac1bf8b4d220e163c3bb87251c4e17ec6dc8c8b1eb70c447abc8bf279d3d561bf8f4d8cce32ba714ce150d020dfc66c4e1586fe333a6d8ce6f087a38a46ae8d491aa638542fd84cf2b4a1654138887f11064e4c4718d07230a1d2c1c28db1115938a621e8e2926e636bc755c4cf0bf61d0cad2859510fe220444188ad114e238c1879377274e463a714c743087a2d9c6a08d4b2b4a1654714888308be238c9d6870c9cdf39bc755837f19f13aae7558f4586fe3bd63338cba9d570dfc6744e37947e0c8c71b4ca986fe32a271bc43d184638dc752837906fe327c3408ca89d4b0de41bf8c9c9c6f30aca9c8c4f0d0234761bd8c80989f0dec63b4c2b9a1e0dec63a4c2398460de41bf8caa9847320c1bd8d1c947f28fc17e8aea978b521c13c8bc495d707540bd9486947f30ac6278c231d4a0c8c21e81d502f60264158822115d628fcad2887f113a) (ReplayFast.packedGroup 6 0x740f88773025641240d14f6d86fe19844db8d511a753d6e1bd8b789c9b0adc7c04e4b99be0dfc6a94def86fe34ca6b4c7471eb5359e1908bca9ab753b426c4d518dbe457c5f8ce41019d075e0eb9416864336e41908bf11a9f33641bf8d4a9a8b336c1bf8d4e989f02c4443859e97e3163c6d68321189e2fc466e4c4f989e33de1bf8d50993f04647264c4f86fe198c6914c0f862e351440a4bf18cca2fca566c02f1f9122a664f8c4e8bab01f492a4463840251da22ec35b29c10c866f78d670baa36e422e83212a7e3854231837f19c622a4a9e8ce491532b146468595277a237443793a715923302231d541181619c469243218b1e36b4454837f08c611746f78d671592303c1bf832119dd2b263a98acc86430dfc1908ac90cc62afa190c5fb06fe046429c832117e21c7c65b4bf18cc619945f6432182320dfc113832117e22fa426789bb0e9651ba677cbef0cca331a454d5350b1e36b44548c10959b153c3b448a98cd634aa35dd51f18fd118e2ea84630b1e36b467b837f0cca2ff2231cae5182a0184697445d9b7237bc3a98d670baa1cec0b58583253a4f2c26d87770b2216dc2dd857922de0c2421e830f063e051c6d6915908c6117423480cf2a72067c0d0839727fa0744088837304e2428416b9277159a1aec677837f19c63234454912a99df35646808d5b11533dec8d393bc8d771aec1bf88a926ee303e5fb866519dd22a645288a9104a224c19285d3044e2a9429c8bee8d77392c63e8d69181e0ba411290671eda416483290631fe6406c35d80d911a5392e9bb88a91126174c2998768959b4564067839706e609c439d877708d2067c0e884632a7210f4714953f2a860dfc6658acd0a72174c725888eaa8736b46828cf6aa8354f46ad4e159c2a3502a9fcce906fe357a682c6631a5d2e16682837f170934166828c82aa7b163c6d64ceb86fe33aa67bcd7106fe33da186c30d0cfd1c6638c855eaa7316347184e538b2a17ec35a87831ca61df2a84c37920e552c6a848d18a2c70dfc68748ff91fe174a7d2c19d1f4a03240df9162996b0dfc65a543b8bf619fa8b7d43b1a2d333e234819e8bab1cec6dc874f220a1a9c6f78f6b073639c40ad816b22e6164435895392a7a1754667837f19c9333e8b7837f19a62b24a588cc68bab54fca6d84b10baa0dfc6679419198154fe331916f86fe2afc6578cad023250648b789baaa7b1cec88286a72a7a356c6958ae11a8e34eca58c543296154f635895351a4a350469a84b10baa5062a9cc54f29fd54d633194f8aa4b0894553552387e2484aa7cc665180537be6f783791bde1cec88286a729f254261bf8ca6a9f337bc6dc837f2a1137be39d91050d4e36e4a7c90731bde0deca8fc66318e152c61f894b0aa1332643318ca0a9f3342c68986631a3152968b984ad1ee916f62de84490aed378e2538de28cfb4dd4a52867ca58f016c96354db86fe32c2a69cd1f29730dfc65654b1a7925062a54cdb91c71529e69283791b2545f670b94a69c7345f471c8d12a94f3424685548f823208a438f548986f231d270bc3791c2d51fe7528c2a95d72c4c5754b7996f234328bec37b22f951de0ce819f28e30124095546985b652eaa27c61f00a608ca87dd0fb0ec950962a18dd8a70b14f469145d5910221f43d3888f0e0a4e142ea53e58c0653e29edc2d726854f0644993c0a7a7137439c53cf87d611e29e4c87f10e2484a9e2c04d03413afe1ba8ebf06e14efea3f88dca77b1ad43a5877c9ed70e6c7b553ad876a458a9d4cc990cda329a9d3c11913754e6e9eb8abca7231a94a7153898d4a18929b9c59126631d64738532382ba1fb400a5151a2a21d9292fc11915f948b639e860327b54886267944ea41b16e49e5517ba2f6441a8ebc5370a7614fc5794d1b9952346a8b6cb7d22d92f2e5e58d3ca3230dfc65c517b8a7214f46f84e219c4215145865109a21236828b6cc7322cb0dec68651478cba349a899d1331a5a354c29a8d3ca26744cca9b85411a3d44ce691853b1a6544262a08d8ca20f2c5457e85351615381e05e8e06a1d743ac4d8490187da2402881cfbd06dd087e012821f04fe033a875c37913e142ce04780cea14b01e40158d16935b26241bd89ac9b0f1d0c3a387451b0d42762a2854115a5421625284a71b7541fe30086b30cfd41e6600837b17cd41ce63f837b1a31414e7d28371037e0672824c36f079a4116165904381d20c1a810cfef0cda19bc6014fef982219cc6954feb86e20dcc03d8fbc9fbf01e403d83729fbb134c67f4fd9816602f410092369f9b3ef401a8fc982ce345a7dec31d063e00d27dbc07926613dae1b9837100f61cc47b54a09941239c27d2c19d0342039c1004f8785960a127c2c27106e53dae1cd916306e63d5616b878e9e870c5c1d5875b1a8a0d5a0eec31703ba0eac3ad8e8186de456c39c4e7187361e42737c44d006939ae39e831d0c121ce2731c37f19bd398630086bd2752509272bc5450a822be2729c719070a19fc2af82711cad39060f883cc9c6f1a9496b4e3189a6153c27e4e278d4a4082703c0c9039a458a628c27118a1327e1bf8379193d37de0ad85629b8f0c5c1d5836e9b731cf435591049b6f00d418e90b29b6b36d4330866d1bed36d673086671c0d362e3a187471b1536ce355933496270de45894dad8d4e4b5a6d4d03d208a)) (q (ReplayFast.packedGroup 6 0x1cfc1bc92fb275115662c8855917050e36382909d0e0a36e41c689d099af133c0bdc8c9118e21f487b817b0abd0e361c687050cc219a46618c109953165464ac74318fb32943b2438d992a2204382867d0e8616543348c7d071a2ffa63ece6d18fa30121c6c5950cc21d0c3348c0512c23aac21f87651192231c467887d21ee224c3339221231e174c2e881a7071a038c92b4ca5918e233c87b8893231e174c1c281d12a8932563828c950a8a2ae43828c950a8a0dec5684ca38a6e459264ac8810e0a32546518c6f1572078465281dd19061d0c2ca914e994b31bc55c81e10e7e31b426c88cf1126176463884b125f641ca651cc970e09326e1bd873f25f6342c3369072992f0dec7f34c9591021c1433e87430b2a3f9c1bd8c73191f23641c2837118fb056c7e448d98e86236200acc6f002a0e1c63648819102087c38286670cd230ba456ccc31a8d2206456876118fa1cfc269916f02d63a9444041dda9d20772440c4d30ec21cfc8b7816b18550776a4c84d30b1a1cfc3b090a51b8e3d0c44081dd043a144409184fd24b63f3263ec8ad28fe2b340b593cb0b060dc468b85bb0b6e0e9c00e80251b9a5052468d3dd1b123f32456c8d10ef231f44568ea498fb23443bc8c2b115b05ac45693ca91a319f463e88d11d4931f633e88d118551c16190832918fa0dfc39f92fb0e0931f639f92fb17fb35bc3318d2c93470e6c3ac8e812685087e852821e91a342dc0b585b9115b16ec75f4883a1420d5a440c58d1e86134c4fc851103b91d1664d8c8721f254aa33ec3290516135a2cbccd7099e320c6b48c9689af19a460a837f17f90cae665837f1a7d0ca62cb83211c960c846b3828b0cfa0ca467c8c8119e217ec19587370e560c5c64a84d719aa133c3eb887f114a237c729888089af0c8467885fb19f205ac9e685911c0e16dc26b837304e21d14440d2fb19e9135e4d389a3072e4564067432b864233e41958cd5099e165426b815b244221fc43893a715951f5e188874b1159135e7368371192a0e14188874b28964612195c321134e087e0b583752292345c850816b06ea08741b88399279616dc8ac821e865319f46b3828b06520c5c395830f0e6e0c84468837f064235ac68385fb0e960cac6a484cf115a21fc45288df1ca64bec6b7432b864235ac2fd816b279a164470385b713ae276c8ac92fb019e35bc1cb8f850e890ca633e8d6706420a2c63e8ded064223442fd8329272642841bf8e6d02b64e4c13883951a9216549108881114e19fc35886b51b7e35bc3af92fb06ae1c9c26b85210a2a54dc78f4329864223441bf85fb0642341c6a4874b099e1654647815b24421f5c43f888111060e1445688a711c60dbc194832b1cc24ef43be90a11aca35bc35892fb0e4e3abc776852109ad323e2ca8371070a461446e886f2a6e548c6964c7d91a237b42fd837f02d60dd48508d17229242940b58e6d1a0e0dd410e827106e20e642c19159043e11242bc95270e52164497d87451add23461bf8d728cfb0c8433e906288c7160c0b5828b0e6e0c5c18f93cd253a16ec9d680b908c522a635384828faf165491092012309192e2ca864b10d91d1635a93bd234e19fa145cdb90516353c3a2828b1b721f5c7b5815b02d622a46478c7d191a1d1c9b988d0991f3e043eb4c858dba354263ec7591ce21644468874713870dfc68048d18a6e3f2470a48a99b720a2c41fccc106fe34d23ebc28b1b7245fc6dc828b06f60dfc68947458516165e1908db90627339c1bf8d5c85171d64906831305163db42cb8f6b073639c49a1807902b6058c2c885c11f021d1466d8c77199a322c2fd84cf0e8e0c448b347458cc233dc6a8837f1385165e18988a8862b482c2594313a41a1d640ba8f6d051614dc6548313062a3dac7388f81268601e40ad81630b2217042c9941910fe232c32787650e8e19846474593932e35441f7c66119a50c5618a8379193a2af49eb8745194620bc3308ca6862b193c63d8661105e31fa189c537070a0e6c1d5801506f20b966528c9d190a17ec08ec4cf1ad1005629b8c7518fa262c6378c6d099e17ec3a384d91192233c468886f117e224c41f8667242613b4189831507de0fcc3ce801510ca1f5c08e81e1077a174c2ec85970b26039425a82e523cd32a61458ca920360dec719501b99523db4145920d0eb239c47c093430b2217041bf8f6b02c6056c03c85372036133ca0c887f10fa232c438888f09da174c08881d1079a40ac168808f0eca033c3a389aaa03726f46a8937e9c670dfc3309073105e193c68a4ca986f60dfc145839b1fcd1e9e1bd916285170c8480d828b190232a44d389a30eb23dac738934302c617046a8870599ea19945fd428b851619f61bd8e3285173db480d9065099e0c843ac8f6b1ce24d0c03c815b02c616442e0855f10fe220444e88a70f4e1ac41bf8d6b13ae17ec33e943b1aa210f4147828b1ade186c382864d0b1e0fac2578d6508f61bb48594e33864238ca832c321241a0dfc6a4501b86420e6c80d90639952320280dc32106f60e6c7194c938dae526c38792fd0e19323e649882f191d3fce42087ba9f934e04a0c4f6d8eb2359c8b68f6b073639c403c81630f1e17047b689931aa2331e3308cc69f031d6473885c107361e3c7b5816302ce01e49c994e9062e3d0c9ed915b1aa2146c14280cf19fe) (q (ReplayFast.packedGroup 6 0xe6c5038d1b0b121544a3c85f103e64b7a2fed1870abd16f600a84c30d4e16240fa85f30b26023c894459382c6381a199c6a7002a05ac19980251a2d0cce2c4816b06660dc41ba915d0b4e16ac9f744ef90b2218a231c4bd0bed0fce1bf8bf8871b32ec1bf8d2e8653429400a816b1a2e457401280cf0892169ca934321875e058c1b8430d89860a2c2d980cf011e528a147c3ad0dbe1e3a145c58927661e320eec3ad1eaa0dba090c4c5097a033a089c015214a16240b585a906e2345c49283ad004a45742de80ce802b00540898db91a9d044e6dc80150226338c1bf8d588227044c00a8db9175a04846dc828f03ba0c5c089801506423854145953f0b2a0c32145c0150226077418b8db9051e1cc4190839b1ce21644aa281d10ba6118c9d5889082430a2c2c68db9051e077418b831d0e621cdc0898015064205ac9e5920d0af2164433e812302420c3664a953e851736e40ee830f02260054145953f071a0ca470a883f0b2a133c186438d9b72044c00a83291b720054089828b03ba54fc9e585910e861d942c1816b063e13ba186c7430eca1a0446488c7114622fc87b867b0cee0c320eecdb907e60a3c10f8113002a0e341ca939303ba526410e828505962eb470a953f0e8616543b288cf11264e0c2e9438d9b72044c00a838d1b720054089828f07e6087c70a873f09a6268ca9f83211951118e4e18c8c87e70a3c10f828b022600546dc953f065238542ca8743191e20fa1c6c545158a0dfc56d43298a6e20fa147c0152951044e6dc801506420c4a00ac0150226351208ec39b1ed61e3c0b18c848227044c382811d002a0dfc3308cc319b9044e0898704823b0a3c1bf811d06520054440411d865200541c68317051e0fcc2fd837f197e322c08e8ccc87e70a3c194828b002a0e3418b873702d6160c9e685790b2210f41bf8c8b19c21d1c3a2428f8652044e00a838d0e5631dc33092fb19ed005619080150226395c58f85431c11044e1c6801502260a3c1f98463062e0c842c98d8b16260dfc6688cf119e5164e1c68015051e0fcc3988db916260e6c7b58e710f1e01e40b184ad128a35446da4463862e1cdc0b593cd0b220c842318d8b0eca2fcc6528e2888c73dac58943f3851e00541908bc2851f00541908db92abd044e00a8329022614dc6b14113871a0c5c19480150516362c0ba828f0b260dfc6688cf3133e331464884cf0b2a35a43b285fd0bfe2324463886f10fa43dc90984ed2442463c1f9811308c5164e1c6801506520a2c39b93cd0b2205ac2c183171b160c7c3b284ef919e224c2e981d128ed118e0d89322851f00541948db913a100561c683170e620c84382801508c60a3c27785930a8215141bf8abe8b27164c1bf8ef50e861d943308cdb1986334a2c9c39b1ed639c43c7807902b6058c2c885c106fe164caa281d10ba6223c448887d11964f1c2af44ef851e1c14277853706fe1c8e3348bee89df0a3c2318705071a0c5c395837f169e17ec3348d690cc22fbc26784ee8ab3322464393d7157513be97d8cd2851f1c1484e828f09de118c00a8705071a0c5c1908559192a2e7233fc66715a515663308b9d0b2a22b2147c4ef002a1c141c683170e621cdc190839b1ed639c49a1807902c616442e0909d051e26246a88c7f0cda31c2147c6b12a8a16342fd81d10312174c281888f07d6226c4519417051e19fa277c7050e460a2c2318705071a0c3c2fd8b9d0e8619a46038c05099e22fc47444638e0a0e3418f831d0e621cdc0b585830af2156433e812308c613bc090c53311ee0482277c16b0b0615e421e93cb0b2248341bf87a70b064a744d48e6e88c71cdc9e5816b0b0615e433e8123087a164494e920d0bf60c7c18e888d184213bc23186b10cce2df48858ad296fb0c5c4d58d671a0522362c1929d13ba39ba2acc583071a4f2c2db85bb0b224a7490680150e0a156444685410a8a14dc5774a3da2be0f3a446c16b0b061cdc2bc843d063e51dc0e881f106fe174c447888d114643dc9bb827106e60e141cb918f1352033a3d3c7430e8b118c3b245598e0a1564391c5370e4515661c6831f062e1c140b58583241a4f2c2c887370af210f42ac44639192231c45190f708c64dda2acd477147a223c448888d1146232c87b9377187e118e628918e802b1c141c68463002a15641bf866906f22faa2acc317213a15646158c9718de320c63683870b2a23622acc5fb062e1cc41878c9b18de31d46368ab909b21d1c0f088c9119e228c45f88930ab2174a00ac38d08c61c1418b828b002a1e9c75291f70b2a1d1429b8b7c8e8b0de417287448f4f0dfc00ac28b071a118c382831702ea1e9c641801518e51e9e1c6846305161c1418787a7194617ec611874306f63434267947507e2342a231cbf308c5332e2cb8cca9ad7133c7ab4d67863e0c7439a8731024600d46a9c4170c812fce7ec858d062e0c7c18e8737216e05ac2bc920d0b763e949d68123018a39ba33ec58d0a0611940d0438d97e619f41c683211cc5341e3ae873919f318348584bf38cfa0e34334837f17e52b0e0b583708cfb0e346d7867c910332fc29f8ac28cfb0e341908d52871b0e3444087050cfa1984334837f0e862a945fc93d719862fba678c76519b716546524b8386f20dfc5f5467d871a1c1433e873f09a62e0c4d18f44970719f41c6870506fe) (ReplayFast.packedGroup 6 0x2de616c825890e70b7437c45ff90e617fa5b0c4a908352d3e26f810e962742d4863877b219105960b28574961f1d7c4d4873895d7307c1bc8c0295bf00ec0324acd9c0a197461e488d911a418482d4ac78b1e389a55ec7612b312aee3028699244a18824d4c3191351281e19d873893a332e466f85351991270e28b850b0e7126b605c80bb0df12236134888c93530c6c01a496987da25a24d1c2db04b1265e4cb8aef0a8a373a4cbc53f0a6e2bca4c9c74321f51eb63a187ac931f45ec88394251c3d23de3b084df06361ce2468c65b180522b64568d811c4122fe45f83792265232e04c946c917f22fc6cd8dab0a6a36f245fd1090a7614dc6c848ad9c2238d429a8e5a911b4184841488380a204aa3d3c58925ad1c8e08081030e711a161378267210519f62c793448cef0d941a7433184860cc2317c73d03ad17d6046819e8bab0de461445598c5e1e8226bc3791b1d13169df877e897b1e1c39c44478e7a53ba199c39725fd0b960b1837283db1a8c0ebc5890eed048e04682fb055d04760898123023a00542c4853303ea17dc261817a823b044c09181ed0a661c8c08e82e506fe075c66242e59a7214f456f41ed802a16240898533024607d42f887450bee130c2c98591097a131439181ed05ca1cac5e591050f4e11cc267819f269a220c0ad811107e21a142af42e5802a1d141728bcb02b61e9c26788830abe0fc443f889d0cc62234a0b41ed8a66230a091c1130a6600542c481ed062e429419981230d4e130c2fb85ef0baa062c1ba8d1704fe00948534123822614cc0f684470e7e0c5c85280150b12518c26987612932048c27e916f11ee15641fd84d6888f044c22386770bea0de455c853d18e117d655e853d1931111e1bf837b1802199468c4333862e00540b5833322ba0dd468b8371097a00945b0433382d60dd468b85f504fe0ca20f9c447224907b60898533002a162433e86a709864bec2fb85ef0e5607b419981f31d7e062c2eac47f088f4d9c223912e83e7005497d872b066607b40f9872509861a9c14785b30baa0b940c591248cfb19f435d867d0cc20dfc839467d8cfa346a2fac0151c0e07b42fa42e586e2345c172837490e70dfc4d847a98eba190a0ebc53d158d044e00a811303ae1534391c0150b121cfc3bb81f50bee11b4925461586f234220ebc1130e7e4bec0eb44d78c2a058c0c4943d0f52135a0ebc72303ae0dfc35d472398ca075a35dc6670cc232da2ffc3ed131d16f60b5857883af075c68d44d7824217da172c02527dd075e0eb82e50e620c5ca0642e583ae21cc00a858925ae075c17281130e7e135ca318e31031211b42fb4597817202dc1da4559a14a234226bc0150b123afc70381ed0bfd0fbe1b2835285cb00542c494510225087e26084c92829075e00a81130aa6346a0bdc6670cd2198461c41138226075c33489d106fe2fda08eccb51a51044e08e872b25f600542c48113023a1cac3bb8317061e1cdc2fd81f503ae22b441f88cb02f6332c1f787431ad505ee4d1837f099e17ec4d487431ead04762fd811303ae087c2ac811d0b2e0b9466587231e9a2d3c00a8589098605ec26c42e5843e0b942de84d70e8600542c484c3132d135e08e84d68b7b19a41bf8c068b2f2b3400a8faf03ea16249c98395079a0be4142801d004a04ac2de81a285cb19a41bf8c04823b00547d781f507360b941b783cd0e4a0be408e802505091566089821f0bf6075c45f8993119626b42cb83ef0e86133c35d8d690ab126b61bf8c64935334146b849a386fe4dfa465c8cb198d264e566801503ea4e4c1ca83cd05960a148248989803a04ac9a648cb86fe198469d48bf802a20fc08942e5802a3ebc0fa858906420e6c1b783cd05f24c3414294fd004a45c2089caeb02261cac97d916d02260c5c18781d705ca22fc1bc85fb06f631d463684cf0e8e356a45fc74500290b968b68113062e075c00a874505ca0dfc3308d188227044c45f81d7119626244c98015066652242c484c318461d0c4cbc76502f71a9c26788c902f621bc2c89213004e4f3a4c9c37b131322fc08981d711960ccc4c48c6f195632743a1939a931326240eb498d8e8623745c5498986fe3f9a465c1d716f20dec391430d859e0ed2089c8bf03ae264c57589890642044c85280150bf6268c4cb84cf06f60c346b4898d11950c361868014932f00541bd89971195268e4c4811313460b961728c6e93470c8408990a5002a0dfc186c9ad0619264e45f8321214a00547ad89931195262600a894587564c7a186d2fb0d4e1c94147830c91d30eac41748cb8b5e1d6414548bf83ae1984a8494b08bff22fc0cf41d78bfe1cac97d81d68d0316bca4d41d78bfe1a045e58bfd178600543a281d6917f16243bb8473292d22b60b58ccf0af1226e1ad876a912300640958fb68d0300543988680907f0e6c98f47458b4a4f2a2ffc7450bfe38b238fc1190e3d17fe68d821f0bfe00542fd8bcb107e130c0ebc7a711060fc433181d7111b33d41148d6e91073834440c665187520fe00a821f03ea2b342c494fd0bee1644287851128ee20fc0ad888119aa3524587948f1bc92206267855f10fe21c490983f11c2235f43eb8d2c907f4e4c1ca88828f4f39243318de483af075c9094745802a1c163a986818aa21da233ed411002919de5bc837b19dd17fe00a85af263e)))) (q (q (ReplayFast.packedGroup 6 0x9bc3818e1c83cf17340f34fa181ba0adc0584f9f87720aec8ed4f9b8a1652ea7cace5304d2396a7c9c73f20653e166dd92fd22e53e062ca92e69edb518c2c2854d00a213f22b8c57106e93d96351827d06e60dbc39a810b2a5a1a62648c60b19213d6e36793529eaf01ec16b8cf69eab1dcc0ce4f49830205dc7a44f53858a093a7a6c4972a5121ee06980668ddf1bbc37984ad0f211c662ca90f710f61c643be4f4b8bde03bc2f84f459e8a05f40bb8f649e8b3d4c0c090129ccb399479a4e5d9cba3ca27a1cf3b1f4605e47dc4ef59f3e05e47d84e659f6605e47d04e5d9f3605e47d44d0198ae399462d8c670c9a31825fdcc5b182608a45fd4c8d844608946ae4c579cba3bd462c865518ad31b66368d0104463232636c227044a31b277ac64f0cc2317a72ec65d0cd219bc72e4e659dea399432c8e5e9deb194c3328e689ddb19ac7324ebba8f6033a729c03d1ca53abe137806a9d5700f40324ea982ae05348014ea584c63462737c25d04b20d0c8ca4e6381f604e2730c55702e5396e91e82ec9caf0aec8db4e5384d2018a724c03900c938fe93b939306c138d603980711e9538ce35386a127a938c67988f211e5248d47954e29835249ec09b4e2180e60adc14491a09c3b0adc1784e078d5a187a6f6cba3172e16545ca4dd5839644326e6c0e325b936fe10a82d304ad336e9b8840f19af0034009823a8a5f0b44931852e8fcb1a7c3f24c7d8d520ab2542c45126d129b616d825c93cb03744f28066948b121c25a4a35822e13c2517c60d082e191a3c0d44b0f0127c62c192d693d71a8496b49dd8c16190a4ebd5810da61a4a4e6c373079a06ec67b49bd80a62fca4dbc2b927c526ae923849d0a4d25be0dd807901de474a49dc0e5250924ae0c7817292431a3c013491b807603e40bb80db02be32ec032491980f60b4c0674905891e0f5c20648f981f2069c0af48eb8b9606b495a48e7820a54b23e9c03b0fa523960db813e912f1a3ca9d47e58c0a1a523c4c6d10e1d1d0636886948b33030c05a91ba8ab30374033450f8c1635c2268c16b11c90d7e268835682671cc4397816b0f124f32063c133018e27c41bc8763018e1d841af875913b90d7e4d58717018a030c05a8779070e0ed410088f906be078481e4503887a1a4a268c38511b10916142836e82b31ac43d640c7818e04ce3a98a14818f1d741f68a11018e1d4c3b0875913621cbc1f68717143a04cc3a08023002e056428184fd0a66143c3b281252796336c502415987da1634826413387da10043278a0c818f1d4c3a0871700ae008c00b81332816164406389d7136e14dc47c812b1786074412240c782661c5c0638159281616443ac87610ea61d0448289210a6e31f2122c537229d056638b80c70266502c2c8874100ae008c00b854502561d944b78bc2818f031c3ac80c30266502c2e287610ea61cc438b80b500ae28bc44b891b023214e45e18fd325be2b0c0fd41338eb21d743b087530e82143c0998a6d13ae27ac1888717150a28bc02d80590046005c48d812b02b229149e5891882b304642ca93a7099e3f1c7f1855910d904ce28785330eb21d743b087410e621c5c47589ab136e27744e687651192233c43787e5112604cc9e589bd0b2a335a099c023002e04ac47c8717136e239c06180b500b207ec49d892b09da55fc8c981db09a216642ec81591f5200fc06f8247048a04ca475c7410a661c5c3b287530eb21d844758dbf1b9a23244378cdb146a4e9c4904dcd87da28126dfc50f279523ae1c08023002e04b406180b503f623ac1b090009b6b1b447b94daf8d520bf43874d8b80b6016402b875f1952362639a83569b0335c413e8be29ae31a8c9cf4d6b8c7a268a6b3c48924e1358e15e8f948f3706c4957414982921e6a5d6c5911759324634e8c908cfb026433e45bd8b0616f26adc6af1d51010e06b80429ab303549ad4c958afa3252652c6ad1949353e2bf8eba9a930f9481f4d45859246c269cc1ab26a111f63a893e488f711f43ba847a9a5310c401f80649a33201c3da8063000a092a686c14d24e2109c89a88bb0022000c8574d0980e2427a682c1d700290bd617d82f5019d1bb63ab86ed0f1d340ea4d86d7105e4bf43874cf781de47ea67ac78f05ae07741b9810b02e533ce36e93b099e30b44a0f43a5874a0e8c0674cef83ee0f32671ce3f0e1933862d28fe51baa150470e4cdf9fa6052c8014cdd8b2a461266ad393072a0a641e64cd3811a55f2668c07700fa1202667c07900fa15e2666c1430a5a2d842954ccb82860d4a664c9a91579331e36d8712998b181c1ff861e99771fa43d84cb58c761ce2655c1f5269932a63af8646990f41b4643907c994b182411786209947068c0cf80ff27f932763b093d299374f24ad24c978cba365264ac5a5122932463678694991f1d74acc4c8b80f201ec1ba4c839906432a5f9c07d17e532260e68370990f1dec83d4c859352227a641d0dd0ef6437a631c6730cb6318a44fc4db113d314694f8576860703341814c3f8aaa523255dc6050c422aec615c0530c3d308e06491b4860702ec1814c21808a54c2108c7350422513a262c31109892fde017936a97e70f6c01a4bc397863ee40a68f9297df1b2441d883897d7002444a4bcb85fa0aca5e1c14b02a63fc25d6c49121c12e7673683609717366c5bec3791a59) (q (ReplayFast.packedGroup 6 0x1df446e88e310de21f444984ed0abe174c0bb896baa7a2a4a49ac9350efa1d243a58d7913c2254e6ca83791a4d24d646e88e310de224c8c9953d172a4e9c5af49179ba6373c57787490efa238c44991932a7a2e4a1c6c38d22a51d366c48a3e871b0e342ed8934871b031c34e870d0da6390c38a8917283e0fac29984f70d9e1ac42c8889112d61d4c8fc92310396153c4a989a70e9a0e343be88e3138e224c6e785d303c236349d094d2871b37cc6ed8de7242621bc44785d303c236749d0838c8e9b272c6f98ddb1bce3814909874d10de35fc44789e10ba607846ce49cb8e921d2ca738d78938f2374437921309e2046469049a795ee2bbc57f8af10e921df4513921292d71a744b1c58125ad13de4b1842b09ed258e286851f0ed1245e00c802d221a153c20444f794ae031c34e870d0da6390c38a8021283e1b3c448873b122e10e482b80db0eee13dc2ed89532132099c2c085c5246206940e590cd27e6401a4a9d43f27ea254c12f801d2161254e39d87550ed60964a56801d25dd031e34e88a1018d24d634e92d6818f224406383090b221c5c02d805707da28742ca853109b62812448c69d29fe3d443688f851b761c342c885e106111af635494668a8b02fc059807700f60c2c157419b80fa01ec97240218042066c44886bd246e066c35e80210ec601dc014801900f2516435388fb125e04944e38545125224d44e589d50aa924d60cd80210cd2258a494cf591e85066e1c089530d7a01dc03c8935033624a249ac6bd005200644b5492986f20dfc49a94651251254e01089530cda269c1c0893893ab162c2008cd0934f1af491b496ba46e04924a9c6bd070248dc4a946bd80421af44b58a170ce625fa4b5c0210cde19b44b5489193aa19bc4b146bd817a02cca2c820103f6519403d8c8b1fbe00541cd8735192245ba010c0bd016600a435e8a810042296c4d38a49127e276c4fe81fb0b0622424fec91f127e28cc29c807700f231440cd89fd03b62562628c93f0052006409549fd80ee01e40cd8fb9022e25624edc07d00f21424286857a934f00844fe802118a225644d3923700f63f7c1e19486934f00844d3837f13b53146010891f1502296c0ed80bd016605d40fd86bd18a205d448f8029003201e44ed8125022a3e5a628c91f14b6076c05e80b302ea07ec62880290032156c4ed8125022a3eec28694df22f63ee2628c17500fa01dc014801900f2405c0928f688057030405e807d00f23142010c6bd005a00a400c802b29961d443b5802122e20d6a7ccc26704de3f0a010c02d017e008400c802b00f22784a3e82571fd60f041df9237055608cc80a89630702248a540c70513fa3ebc5404f5f84ae190a75dc7310e6a1902532c07700f64d8a4c3d2f90d2d1af653291710d7925f6a2f8f9892f73d7c806817d1f4d23d687787148d7b23d435e835a91eb02f405f86bd00f601e4a7083b50ed61cc41bb46bd804202f406080b3017e278475d80770052006403d802b00f23f7c1cd83750e621cd48c2876b22de0efc1e086f9246e04941558233202a25f44c3897b12c623d449186bd022a28da80ac26704de09b482c4a65818202fc05e8021016601ec03c898314ca2a044fe8faf002a45c41ba94651d76461480a4a8192b20e044ed4a6580f6443453286530cca29c46488a809ec305f47b049fd93b60de44fe5015a9022a02732d0151cc94616398940ea2ff3c9c30c8f32a2f714e45194bdf80f601e41d58bdea2e301ec03c9300a2df030405f807d00f651aa8b3c17903c9459606c928ca2c7030405e87050b89456e93e95329c8b1aac72251598d56187a8a7c6a925ad44ce3579104a25700d40b88feaa21b01ec03e92e8a2171cf4539510986da1ce2865c73d2195441e25392d4a1f7485c459509d886a10e42158f0d213a3c5a87cc4271db943862258692a1bf03dc2ee50dd82ea41ea6d2c3c1258131de6048d4b044a31da521cda514863362865c2a3046942de0b58e6ca167014c11c90b1806610225f8c2f517e142be2198aeea14f49fc48250a583ea17c284fc27d272542760299062a0fb1ebc03148439096210a83dc0d91f573eac4825073836a1e5a836c0df1a51419e10789bca0c333cc920503f8b824ca2711d061207e1c9439489ab019d274639d873f22661cf44e882291c46556c72850659bd2556c6e850638e7a1cfc94350618e4a1ca40e081bd0a5541365d8811916dd40fe392872900ae016c296501b99e21c32809d013203640fc29d853f155540fe80d90130e76304c08c8ab6a037404c80d86690cd640fa824cb1d0232359281fc73b207b497c6964cf78db633da819c6db0e1d406e809873d0e76406c29e853b1631406e809873d0e76406c6ae81191631406e809853f0e7a2bd2809c73d0e761cfc809901b1c4619cc6e8501b8e761cfc334866b1bb1404e39e873b0e7e310c62386671859400e20c8528a0031d7c1ab4ff18d463f9e30586949f0b1a743688f850e193f963528b6b1f0b3e143874fe394da53443874fd9837649ca504c1c1037628227e6c36d0ada3a022b5c73f265d0f961f2856b08ad3f26a1e82849f6f1b84a784fb38d5a188223ec47d1b753ec62c5840109f9332666480349a071b5c3528d030e1933c62568cf09f531d642e187909f4b12b425293529913071c6444fa38eae1b843214e1d81ba) (ReplayFast.packedGroup 6 0x2bc40a98c51117e17dc2f88901252522fe39f8d89054651c417e8ec915e2054c13a8c510c82171c3b98bab1e0217cc0e388bf07da16b450b48bf82a6036c37d8eab0f7221ac25d46418546362439d873f05fa51c457890130aaa3c0a151c2fd117e275432082ff05fa0a1c46281750e761cfc1b2812905462bc2320c64101be275413a803d05fe0bf414388bf123602043df87b304da019a48dc73b06ca1cfc0ba89a702522bc40c0814b1d9206f4758464193aa09d401e873b0e7e0bf4143864106ca22fc78080d304da21ec3d887bd010205d40948af117560554781464193aa1cec39f82ff05fa0a1c1b288bf118a05d4320812915e121761bc8c0a8c833a0c4628175054706040be8ec92ace3af213ac6a9054637fc13a84af10b909d64ea82a31bfe0a64513873d1ec609d43b987270e520bfc17b86a912363a343848695140a3a2c24d84570c8206ec0e085748c831c9c39288bd24da190452d4a058e123a4c14c86a90e4e1a5473f873d1ec61c9417b8679140a22f4320943f14b5281674987730e4a1ca40dd81bf038239dc2ba878f1d0a3a443bd855b1c8d246e17e8d8904ea37fc48d82871397034ca26491b8e761cfc1b293fd15e23c040aa814b1e062dc475848bf8e760d94741412d809204b213ac2f705fa09d406d80d31d8a482473c427593aa09d242ec7731396120a13ac85d1b120bdc17e828704ea3b847679209140a513474642759bba21746c4873f05fa0a1c1518df304ea3b2c7438a05118a05d40c090191d4109d63b9873b05fa1aa423f88bf0e7a014c11c820d040a009439f8299144e362417e82870df6281474a9019289a39fc73e8e73057e00ec03287af0f722034435827511ae12d473d86751d2202b473b912f0aae246a74ac773050e05d40cf88c51cfa39ec43287b304ce01aa73dc6fb11ae12d47488485038e285a73ac051025937fe17e8df29bbb3774151c2fd054637ce39d8dfe9bbb21741f587730d52120a502c73f02a64ff457848bf86ca3b2242ec85d117e3b444fec73b0e7e277245fc73b0e7e0bf426188be90bb27f44ea87090e4e1c9417b82fd0d521bec6ee86270c86190402c849d142e0694257828710ba482410688b926ae0c9c0a28037009e281403287af0fb204f46f98eb2940b055c5024df3a4721ebc3d887d90f7a04f474a8d591ce921760d28edb10ba36fc19381451d5a053409e8de7a35e48e242ecee705623b54161845f1dbe0f5433c885c9bbb2754384873d0e760bdc6ee943f04b23b9c019932b1dba18a46f34ddd93aa1c2417b82fd1bba482414c8a272656296e39e873b14b6379e7018c350cd237d26eecee71da618ac1338c349b9f0b1c6d3c2670f8d285e39e82ff0d5249d493b8077202127f64ea82fd0d520a1c2378a17053239ec01c88b30f7e1ecc4fe4537985a14dc6184d8985fa1cec1b2873d299e3b5c018801b0e7e1024a228efc98a33af439e873f1d923d540bb94a1151a089c5444c25a37a3bea5d5c2fd0e760d944ea826d1556052c0a98eb11d922dc60de91ee95e31cec1b28e9c9547037c21b84b9248a0192540c1c5021d296e52d862b0c5a3c7252dceef0c523baa524c3791a4927f639d806704da37fa4eac9d505fa1cec1b289fc942f1cf439f82b1144e2d324fec42b1dfd275621a87270e4a1cec17b82fd13aa1c244fe835d1dfa418c889801d1ebd2756010843508721dcc17f82f70d521c34786909d13b60ac44ea847e93fb0bdc01088bd08760694193843508720bf40a28a05142e27f409e4a33893244b2513c033003e512250bc73b0e7e3ae44ee8eb6940b1cec51383651d6127f621d843905fa0a1c50289fd13b63acc143843b08721cec17e8a27142e281419389fd06ba276c77e4a278e761cfc0a683651d923c0c78085ed0aa9285e89a87b50fc2222441b87db0ffe10e417e8287087628144fe829b0546276c7798edb1e1a3c3c01e820904da1c242868063045a3c4c78880db0ca2351476581bf1e0d281689a87b50fb61ef439d80d30072020403181750ce6312a4fec73b0e7e3a3474789dd898615524edc04d20c52756347872b00b612ac0678c89004d272e3b9873d0e7e014c23f83db0811269e39f812903f20d9476481531d39245e16193f091371b3c4ee4891a39e5394008840c8e9b099c136905a8e9353446df8c908bb70dd40e2836e8a0f2a745d5811916d113b65518da716e1031e1c6869d0e7644543bb85810ea6031c38787490ed2141c28892310e9a13b444d40c789da1a74448838d0e7644543a987690eee1444283876b093e031c384858108b6458c2e28f5b0d264bf406485db122d24d64d389349377099c81244ed91220e3434e873b0ea61ddc3b5849f018e26ec38783bf09da116c3498735191126ee34e873b222a1ddc38485811375271e39a868d06e926ee88792310799157626791870ab9269e4d381e103b62cb24d3cc2503b22cd249acaaf1552077c54449178e6a0d5c1ad402b8b8a00ac06747498ed21dac36a86cf0a0e176e39d8e6e89ef300452a8c26871b230c34e838d0bb64b5a276cfdf22bd0e3629984f70b22153c1c6889109da37cc6ed8de715fe54f45d1855f822e464c8c089ba89db1a7438686cf0d62245c2af8af31bd637743a484cf0efa237443784ed022e54f45cb455f8d3a1c3436786b1126a2bdc5788749099e))) (q (ReplayFast.packedGroup 6 0x1ac406d81a523ba20dc4448d450c4e1e4ca1f8985225a3c9a1c8c0db077209bc94c8390a01b032431e94369fdb036c0d280b7019210ac24a884f1a1a0b2415d82c11e723cfc7968f2b0e120a6418341cfa00e069403881cf1e6a18a424b842b0f3e1f2c55ec26d041a3c9a0e7c1d10262056c0e78e73142e03ec80380c90f9612342498f391e6e2af47f64bf38dfe0bc255ec3e1034a032406180211ce6535c19394431e66014c8898bf3135218dc55e47cb81f601c40d280c90f95401e06580b70192030c05082c305920af47958f311e5a0854a4881c9038a3c947908f23029a3eec7f6cf27007a09b49248fc3864e095a7ddc3a911713ee6163862b04762254002907c9f6b0b1c13384850952127425186cb1e7a3ce479b843901be30942cd84b89e87037c9284a33837e07347928a331e7908b61618f3f056e3cb41168f429d6f3adc3138a6c9d6f02847da8f2d11723adc7934fb5856e3e5a743c0211f4e3cc47da8e871e553e9e15d82c91f4d3ed615b82c31f4f3cb479f80f1094249b2126c42b04ce18b41264f979b7e3caa7c4ce9504da3c9c797834111713e16076928e9ed3121c1ea84429ec70b6c25586f29ebf10d4458c41b07b23cca2b2cf3f0e0212340728627056a03344588f21036a395479482d30c6e3caca1c88890d8e1b2c33c877b1e6e3cf49f6850d0ac939560da832d12da479c8f88805001e09424b6c009001625b2717c2d91cfe3ca2458c41711611e8e039820b04c653522b2c271115a3cfc2908f210c4e15bc7918e2f1e5a159479d8073056a39cc3d194eb1e7138be15a82cd059e3ca4798820b065a38ba3d1c1af0e02039467087a30a863422717c2510fbe52d2670c7012b5522b679f84970932124c79a8f3d1e6e143479d88ad0c164faa456c50d227e537c2d285b9257222b435f8ce11c12395429a8e2e96e33c840db8f3d015a189c1058f3b1ebe3cc41678f2d05ba3cfc3ae8b710a593d7e15a81b5065a09444039135284d3d6678981e88e373c841a48f30845b0824110863d1e6a189c068803d085609b4033930f0f5e1ec43db8f370e361ffc40e8f2d056e0a2411682ef22fe1c0c22c8f388e3703c479c871b0912123479a863d1e7d1c6e0788f39007a189c7ac871b1e693d660768f2501a201cc31e8f3f058644b444a8f21035a31ca7aac0f11e7212242458c731e693d0e0768f2501e23ce406880b91e863ca47ac8f5504b13d6606880f11e7203b47928f431e5202e47af8f351eb209627afc0ed1e4a03c479c80d11a193d6601980bb08353d56739848909163cd450b8f3c9e8701cc0a681a9057e098486a912d12aa0c9c245848d1e5e3cc479e8f3f1e3b0efc9604f13829a3c460a38f209e0f0adca044f05836e06cc0d68f211e464d247924f0190963a1487e90f31e6a189c77fc42b08253bf624591189de73cbc8e18f26958350cc5608ef197563cda777c00f04953bae0d582bb11293b7e03982c123cd3b7615c82bf1e5a49e47954edb9e5e0d047944ed5a4b64f7a769cf2f06823c82767d1e312093b2e9af842704d200f474a4eb784da00f49874eb3877e3cba750c1bf208d3a761e28f2e9d2b037c0334e9381ca1c0c25c4e9186823cba746c49708253a2ea6b8f269d0f36fc742c33d1e5d192603986489d0718c424b91e3100a103c00990349cff039416382631cfb109c7a64bab88b23cca5b8c6b105be2dc473b80e11e4a2eac73dc6a70e1d2dc637f862b04ca0ae473d8f23035e2dc273dc36b1e564784405883b0d8e19d433c8f371cf315bc89f4e778dfe18ac1328dcf1c8f01cc0388dff9e5637761b58f229b9f0ae411d87cf233e08141058889050e3cac363836b0cea0d9c68b4d898c5631446e74d639e4231ce2908f3c98a3000400591ac984b01d424387c69757039488e8f3896e314847904b499e42504c9334b438b5e3cba586c2691e4d2c0e5818b0d04de358a586c26f16060af438080e51ecd2c0e2128489103e21ac49d4af18a2210a479d45af95e23c947da8107020a3c8c0d981b11e7a3cc41e092df0b2e16bc0fe858f20a52bc60d393411e4522c6164848d0836148428a86271e7a3cec3bd81b90d96414444388b0958318c41e984970829265e210842721b1263e4c789971547475c2a3854116050bfe17f863d05b612ac509841b00660f8c12f92e507661be252dc71910d9289e28985090e71285e28c851f2329281682081511fd90bfe31e8a1305fd275626c8d84934f05440aa81571f11246e06d91f2918b13b45864055890601542c78128917f05143b0852a8c83190445f8b4902322d0a45fc115022e31ca320cac11516046c55c41658b06059217fc63d05b612ac17f869d1f521be22f7c0df249e291217fc2db05fd12de0a6813c85ff18f42558d6b1f52086434c86f884eb1cec17e836504e90a8e2d9932884eb0a8c14d807704ea362439f82ff05ee0bf4320812d15e222fc75884b703fa05d40c593ff1d7912de37d88c50986171c0a5803d0ee63c0406f84b71e0617bc551941f0912016c77f48c58b8e052c01e86fb090a130478080df154612dc78148bf9de201dc02b928f037a1214a6381f9098205d40c590611e023af498180df01f2309225bc5c70bc63c1424588bf10c212da45fcf05036e1f643cb412d832604b2320c641054609d46c487730e7e0bdc17e94711d92) (q (ReplayFast.packedGroup 6 0x30c10c8abd1e6250a44028d450a2a3c826a2c2c5065a092400791f0957b06fc0e48f25029a3c82061ca6d1e6e01d40988f2904ce2abc79e824f034a030c05e8e731f723cfc55e8f3b1a8a48e40318f33006e0f64889875d0a1218cc7de87389a8b01d40988f29034a1ebc3d987e728523cc40e481c51e423c8c9f394b6957b04c47948267155e3cf421d806b0f5e1ecc3ec94290f363cc2536c3e102623ca41338aaf0196284c89c862708b23ccc01f843500ce1ebc8df91e11e5629b489f816f285929b6305868f0c85093e0988f2904ce028c5578f3d09223cdc12784351755093e5368f3f01462abc79e84951e6a093c3d784911e6e019c01f8baa955f04c479481a5039607340e08f21157a3cc2536c0a3015e04c479481a509321e4c79e81cb039a2d24798424fa37e1f9c3ec80af02623ca4536862723c2092c1278f2b001e2abc790832d1e6206fc5f9c8bb1e492abe0d280cb0386072c7918f3d09223cdc1f0868f2616115a536c7d9014604c479481a5155e3cc45368f3d039607047908abda7e63c92557c1bf039207147928f2127ce22ea536c4911467284c79b47cb8eea1c523cdc1a5039207145368f208a5f0af45f9440f80c601a406f843508563ce410bcf3322263cd20e7c1bd03763c848e08f22828306fc0e481c51e4a4044790413182620324739814100be086479f8f2f0682097431d8f9a8283050409881bd1e4a036c0e58f3d03923cc429781a5016e032403187af0f6e1ecc406881d039e095c6df8205041a3cac79392611dbe54bc796849909160a1c1838f3f0e123ce20e7ce910261050609880c9018602f4739803d007e3c9c799820d04b2095c3af834702823b52098c52f1e42085c79f81cf00be103c09842ff9d0a3cc20e7c2171e7e3c8429781a500be04c406d81cf1e76509c89a87b5087601aa10bcf210192085c12b879b064e05347928f2f037607040df93e71e7a3cc43e588e4842f085c790814d039e0bfc79d47cb8fb61f8c8f488550f96081410682151e4e3caca978287051250d479647cb84b235ac3138f35092a3bfa098cf25037e3cc40e08f3d03763c8c064821704b2095c3cd8627064e3cfc8e0849905921f843e588371112037409842179e4a06fc0dd8217042a0dda0e7c52f01b605345198f3f0f360834793803d00c61ebc3ec81cf034a0714536d3e7027128ce0a680db0a5e06943c9840f14660004001803d23963c9c15e81cf1f763cb2519c14d0a5e103c06d81a51466018c00494409467017c29781a501b6103c924919d1e460b240e28f308a5f14bc79080c91e5e1b2c1a094d68a5f032451983270a5e017c0a680611e7e3c9436581bb03820834a1b93e71e7a35ac3138f3511ca12543f18855082528ce0648abd04ad14be0d280b7019239cc297826d04de3cf47938f2f1e5a535ca1b8341067a0ce419383431e423cc40e78f2503760f14a1a8f2327ce0c2c14c91c119221f6c3f087e9106e54cc0b0924d1e6e155c6f18f3e8f37032412c8d6b1e6a095c1938627034a10ac2978f3d092a3a447908413226e04f2297c1cb039a070479081cf1e490bfe0d2820d1e4e00f436582ff1e6206fc0e481c51e4a3c849f380db1efa018a17fc215042e0e1417f8f2503760dda17fc2151e560b041c2820d0d9601cc793803d034a036c031919d0f6a1edc3fd881d24c23cb417f8f3d0396073c79042ff834a172c55784951e6a07a431e82ff076e4c7c29746cb84da3c9a10ccf3b2826055c0de8f2480bf086479281bd2826017c797421982ae3cbc79d805f8f261ac406486cb1e52017c790834104ae097410c85151fd11e4e24b84991e6a143479e46cb8c56099c16381a50d963c840de8f2501b6362421585151e691b2e16381a5029a3c940dd81c1037e3c8c79e8f3100e20cb412791cd100e202c06e8835107604c66a28f2c80bf053479281bf1e62070479e877b1e5e04c4a0986b10d96017c3c9805d18791b2e0df8f310592070479e877b093206ec7918071034a032405887d1106a20ec51986cb0c4e0974a2383270f363caa519c0cb016e032437d911b1e5a1c049528f38881f0c9c06482571b7e08347958f2700e60b0c51981ce87cb003479584150c4e511a0e7c0db1e62069406481cf1e7e401c1f2826d1e4e535ca1f900d064e189c79a842b1fda3cf40e38f2327ce4864a2187e3226a3ccc42a87b500ca001c45a840f1e72123c9f443e5a00e073c79f80db1e62069406580c91ce6409419388b91e4e00f453682571b7e018c313863b0c7a081479587af0f66465479a82c11dbe203498784951e6e3cf41f2867504ed409606d81a5204a3c9c01e806320a71ebc3ec84b6a04b073c79f80db1e62403479a842b1fda01ac79e87af038e1f64808d2191e45401e0e78f3f01b63cc40d280c91e5a09bc5f5832723ba3e5641b935897d709bc79883b90576036ca6b8f27007a3e5414382891e56085487e90f3050a3cd4313868f261e3cda0e7c0db1e6206940649007039e3c8c0e38f3d0ef62fac79686ff04de0e4446a83271036535c3d98e531e4d2fae06d81cf1e46071c79e8499200e3cc40d280c9018602f4739901104da3c9c797820d29ae3fb4a1f832706860ce479a86370e72043476a8f332472510c5f587aea0233cf424c9011064e22e4793912d202f36fc0398f2aa0233cc479e877b0932) (ReplayFast.packedGroup 6 0x33c06880b10fda08ec79a86f51e6e415c084810701ea00c473986491e5605842ab84570d22149439c423b86963cfc82b80290046017c12080cf01a21a3479481051e4601c42228631092e1e1c79281a726e208ec401c01308291e1e0688e7d26bd1bd61a58f3f092600a4011805f0482033c06881051e4601c4083844501ea1bd479a9145116a3cf237ac34b1e7e1a3479486310f0d0d2e0828109020e39cc37a834b138e1ce22bdc80323d209da1a5c57b04823acc37b86fb00be0414083900d1e621bd466d8f3720ae00a401180cf01a23c8c22280f506960ed41db915f1e5a0bc440c87e92a66148c79e4eb39ce6041408381090dea336c79b862726721e1c79a4cdb8d1e0dd237ac57b048240347988109020e04140188e7310e61bd431393391e6a1e1c79b90532a36115a3c3d0570052008c02f8241019e03443468f29020a3c8c22280f5091e1e1c79e8cdb034e3c949af84270f31336e5788cda8f0f01c445a457b8052008c02f8241019e03448068f31020a3c8c0388109020e111407a80311ce61e1c3c587391e7a06cc7598f37092215ea82bc68d1fd3099c7944eb38d16414a2d7c33f1e5d09060828107048216bc1ba48b5836615ee05887ed2a6509068068f310d1a3ca40828f230212017c06f90111e723cfc24e849f09363cd479e857b1e6e18c42ad80dd01b63cb479283c323de3cec21482411bbd16be8068f31116a3cbc19f85ae916b121405d900d1e621a3479481051e4601c42228e7301621f3c8f387ed235222248f18fe91e7e415c251849b1e6a3ce431888b500260f4c81a8f3304c63cb482c86750d8e1bec759830aa0b300bc14286af149d415e0828f2300e21114242868d1e5202c43f68fe91e7e479c8f180f51e6e54cc79e84a9093e3cd479c863124b93fa607a84ad094e3fa479e505388ae15d62c08574a04b4ce4a645011804600a402f80d101be033c2508f38a01b04141c2810706e1401e08381050932125c79e91451e691a36748868c8c7f18dc31f8738968739cc2718f3f092e189c038842b16861e7a7f6c02f04b11a360178256888b111415a802f0d1a095a7f4d5331e6d1a36222868d1e7e0b2417f4cb5827e44dc482479d919a3c82346c029056a008c2228031003600bc7398fbd09be0964271c6351969111605082b501ea00c400d8023005200bc02f8f29058e0b1415c82bf1e7e3cc47968f2b1dba3ce42229423019e3c947de836b1e461a3414290e724ea3c9c9ea86f3007a098479e85cd0f3a04242718f2108ae053479b923f197654ca3cec0af1ce64ce479a842729991a3679482bf1e560b14798836b006200a4011801b1f7a0b1c79f802f1ce61a343ce8f3d09be568c291810e8f3b3ca415f8f2b058e3cfc3478f37058a3cc41b58f2305723cb401484450046508c7928edd1e7202bc05580f50b9a156ca9987f11116167a222cf29058e3cfc2538f3709563cd41eb84ad1e7a008c15f8f2b05723cb41628f31015e029c07a8031003600a47de836b1e46156ca9987eb0fe2217c222867521ce3c9c103803d0f393b761638f3f00be128476e4fbb8f1a1cb43494dbb8b2239cc83a91a51e4603d408384df0a2a145c79a8739084e36ec79b915b120936ee8d28031067e41d415a8fbb1e5a0efc3788fe906c736ec1b14fe9894e1a2ca164fbb857a0adc79f90ab1e553ee60dc85af067e3cc277ec1ad1df93ed631582c704ce092c405886b10763ed27cdc6791e553736246849709263ce479a8f3700fa22f26d3c2d119e6033c18584ad29290e463bc8f2503520c9c0598f2d00be05340798f2f067a3cc47d383909ad706d43d980df1dbe3cac3d7884b0012004444a82c51e52511c313863d116a3cd26a2c1b5029a2abc8298c6b81be2af621c8064955f06d406f8001000e000c01e81371e4e1f8c8e8943f10aa189c45a8f350c7a3cfc469c48d0592479a2acc2630ab11e6e16891fa8977098c796424781b6055c032424188161ac43224219a5223cba0e5d4e5081905061968c6b1ea504c68d4922e80bf04c402f84391e7104c602f8f390282122c79e82191e6a04c40e2c50d1e7504c60988f2900be3ce40a0848b1e7a073479881cb1e420cb40e08f25038e4f9c06f85cf029e4cfc71487e3038a21ac37d84ba838b02dc06483b707720c2c796414184823c9402f8f3901be04c4794814100e200040048f23038607147908f31029a4d8499f414180be3ce406f814102623ca40d282670f361f1a120c05f1e72037c0a081311e5206940dd81bf1e463cc403882c51b4d050631382191e6a04c479481a50196050420d8a1307b23cdc7998075007e099c928414182623ca4162824704823cc455e8a6d028108660988f2904323c840e48f31058a017c79c81bd1e4a038c213848911a6099c3cc48d3826218b4794440f883a4bda10cc05f1e720864792824f8912038c686421980be3ce424481311e5206ec0df8f231e62037c46941cfa3a21fe46e6837d03d1030e89a88ba80bf04c479482670186036c79281bd037606fc7908f231e620cb402f81cf242a1f8489a800523521ed420786271ea5017e06180db1e4a037479680cb016e017c10c8f3f0bda1c2426540c3849e04c47948267034a030c79a862d0856336c3cdc2c51e622af43cd8a6da35e01aa061c1311e52099c5578f3d049e06945368f3700ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x115a408d37119ae1052401c029004604240ad803100363ef45a7478782763cd40848f2101ea008c014805f01a2037c0678f39093e126c79e88cd1e6d0946742825682d3127479c413b84a2189c09d81091e421114011802902d23ca41968f311006027c0db81a9035e04d479e8f251e4612a41b594231e563cb41058263049646fc3d7806b0a1a1e1a401c1691e52099c01880290046006c0848f2102760cb4798844504a2189c401881100be20647968fbd117a3ce406f86491e560dac5a7481984a220cc3198639103120ce06e880302123c8409d832d1e6239dc79f48198062006c0118029005e39ccad14811859e0b547968f2b01ba098c324416982760c9c01792071b7e095c7968f2b05b203740b48f309007094408480310036008c014802f1ce6204440194130f263cfc31c86332b452046242813b064e00a4017805f102202e413782671e5a49b4794481184ae3fa2401c803014602b4128862702123c8422280f500d604e489a8d191e5218f479f87930f0d200e07a80ad02123df479047ef9e624fbc79547df82123c84011802900be1f7a128c03104a2106a3efd2fd01e23cc4936832d1e511f3e37d870125c23cfa3e3c0df096910fe1b58f2a84a304ec19381091e42111407a802f019a02ec24284a90946127412f8f3d1e6e3ce479481b700ea037c1968f311e5e473c96f8241829a3c9209dc1091e42111407a813b090a12a4251849d1e7a3cdc79c81b700ea037c8f8413b84823cb41288f390062137c20d81091e4203d402f8e730276143479e81b7027e44d421f814d1e4a4d7c2f684cb25f607ea21fc0dd0c4e042479084451ce63a94794863f0c7a042c79f8f230932342209dc2411e5a037401884df2272042479d852b282604ec89a87b508763aba120c2511e7200c420d80230052017c12080f10f3649dc45642518062106c3138109088a037c3e38f3d0a1a3cec3e7813b282610dc79687e1226a10fc8d487b51e52019400282508f9f1f1c79e850d1e76042409d9135282610dc3da86cc8f8f037c018841b0c4e137c0848f21088a03d473981b7091647c4038896d1e463ca4085863e8d9b0374757443f805e017c12082cd087d1afe1318559000a092209dc1091e4203d42869413027509ce1338c51239909060848f2101ea00c412082cd059e0b2c7948f311e56106c31394ab04cb1f7c917424182123c8422280f5004600a402f80cf117a03440768f391e4a05340d48137239644d400087b5157905a603981091e42111407a8029005e017c0da81691e5a090479482cd04ca49b40768f25029a09cc8e5843f9b9a3cfc31e825884e70b340178fc284cb05a479682411e520b340848f21036a01cc222802f090a12a425184ab01621f3c79e8f371e7e20d44448679249a1dec19386cd0c4e097a120c1091e4206d40398445065a090424284a9095602c479e8f3f106a4932120c1091e420cb410581691e5a06d4039844501ea008c014805f0482204441991e704ee0e4c35f8f3f05a2033c11dc0ed1e4a0534133880882d3042479081b500e6111407a823b1e46099479b82731e520cb4120883323ce0e3c1c99359090e12441db87791e4a3ce479e930902d2443a139c23b1e46043408581091e4206d40178e730c7e09cc0668485095212ac12f94391e7a3cfc1938837249909ce739823b1e46042c086863f254d099611d8f23021a042c0188e7309460994794863f083509960848f21036a111407a820b065a0904408883304e60e3c17391a3100e44d4a554241a3a204fa11dc1091e4206d41c2827101ea08ec0b0855704823ca421f8f37227e19d41328e30887f03d40848f21036a08ec0b0844500e6155c1208f29065a082c8f894b5087e47fa1a5c4a909463cf42ad8f36848301cc22281091e4206d4138815b069602c489a9439111200bc1208f3f0f8e189c31b93ed1e6e1bfc33c86c68f8f042479081b506ef111407a802f23e20c9c12d424185b618f4120434b821200bc1a593f906362d3a1a5cf3f0932124c79e8f3727da1cd48a2423b82123c840da827100e6111401887eb0fda4744058848504763ca41a5841b05b622b21a5c48502123c8407a8023005200bc02f80cf048218f479f848d26be2fca120c25f064e52d211dc7ef106e204c3f5880504160cb4a97824905ce4aea084c23b02123cfc16b810505ba0902084c23b02123cb408282cf05960906083837682130424083802f1ce60904794834b1e6a18fc0a1825a8697090479480dd04de3cbc0828f23020e0424222802f06822d0c12d424184c603741a58f3d093209040828f2300e211148f391e30f9e46a43e38f350c62200c81a47c7848204147918071088a08ec06686f50a2a1e1e21d8f3a8deb1f1c92886270d1b00fc458434b8d1a125c1a5468d81ba09040828f2300e211148f385211e6a2bc4741434b8a423cd2120c23b019a02e40828f23088a008c014809f0366069c0d88f3d1e4a3cc4893942305b23cfc7968f2904c6148479a8af11e9908ee0828f2304763cd412081b318e50906014802300be090406786f51e4a4d7c1a58f3f1f0a3cb4380848d20ae03448068f310d1a3ca40828f2300e21e1c6e746f586963cfc80386f48f0f08ec79a824100624bca37ac1051e46069c120823b1e6a00c4979868d1e5204147918071088a00a4011805f0482) (ReplayFast.packedGroup 6 0x3ce4343cf2f064e0d0419e8f211a8a3cc22b3c03d01a2091c0338f2504d203b479645178a660424a0991a51e5d12ee13182b901ba042402f87b3100a01ac35f9413064e051a25bcf33007e10dc13187cf0bde28ca222cf21036a2d2210bc4290866085a1f2d1131e650e46302862286ef051c2858517140d0d8e79883b724650c0e01080dd1e5a037c79c805f028222f406d8f2501a20c0c99091ef0a510c0e06e8f2d01b63a74792414181ba3cb406f8f3905a20b341658f3f1e523cac315826723c2202c42a81411e6a09941eb83d31de1050606e8f2d059a3ca413382d11e7e18ac1658f2b23c2201c41a82cf1e62050417fc10900be051c2908327249a3cf20a0c0db1e4a037479680df1e72017c7908f2f078a05048f794128283037479682cd1e520b3c798826705a23cfc315809f02810a9602f80d101be3ce401080dd1e5a1e6c79f88bd019e3cd424d826507ae3cda128c2cd04a1099621593ba827f017c02c89191e561edc40e87af10ae0084067926d05b60b647968f3f1e62037413786ff09264dbc297838b122d04ee0d6942a826303c43cd40a39e4a053405180ad015e04ec02c81311e523cb43848f2f027e3cc41338f1d064e202209fc05b1e6a123c79b80a3015e016479480c5016a39cc19690d51e4e0c1c15286c08277008402f813b05a24a22098c14d014602b4084805f00b2016c7948f35116e5434131848f07da0c9c7988f3700d64b043c587b5076e04c43fd93e71e463d642e3813e82773c94796810d029a028c056848500be033c09d8f2904ca3cc41dc8303064e0e4417f85c70bc24dec71481e91e761bdc00187f90c7a1ecc79a842b048d0bfe1938f25021a02b4242805f0b8a0bfc2ab93e71e4640e425b4303821a05345f542ff9ce60c0a132cf2502763ca40868e730f16099417f8303a1363cdc2478f350c7a285c12c42ffa7ce04fc791426580be048209dc10d029a028c05680af0212017c45b950d064e3cc496083b702764f9c791813f0b8e4dec7ac92e10ff6189c752413f815a48c42ab9039117504ee3c5848500be033c0848e7306d204c479b848f1e6a04ec91885190a3e159c99c87390eee1a1ca61413ba6f632ac970856d267104c684d8cab2a59043616d82dd027e3ca2084c05f1ce600a4011803102123c8409d8f3510063c8c085810d0262121424b8495091e122479f8f3d1e6e3ce42b784570d161ce43c2910f21363c9409082db05a20b747948f2d027f5434798413190063c8c0848f21088a03d4011802900be099479e8131027e3cfc40c84ad019e0bfc79c935f25263c94796814d14a10bfe17f83031e490bfe09d8f3505fe3ca42138029004604fc79f82651e7a33c479683630c5a26da1b1c13f1e7e0bfc79482651e7a008c01483031e4a33c425d43038262099479e836302763cd40848d0d1e4104fe1328f3d02620d8c4018f2302763cd40848f21004604fc79692931e720c0c6868f2486070ddc09882651e7a008c4018f23027e3cb49498f3902123c8417f8f2906c6111409d8f350c6239547988029283e0f0c0768427094a0c0c185943104c23cdc37d88531e4e222414c8f9b0d8d0dde09882651e7a008c4018f23027e3cb49498f3902763cd417f8f2906c6111473e413f82763cd417f8f290c62099479e813106c604247908445004600a4131881103523c949238e7f1e7104c617f8f2902763cd40848f21088a04c41bb8f3f0c62395479882cf05aa3cb479582631c5e478479c880b10aa2b02098c0cd05fe3ca41328f3d02763cd40848f2101ea027c06f80dd1e723cb43ef82d1059604fc79f8f2b0fc218c4098437785fe3ca40848f21088a03d416e82d71e623cac0da832d25010bfe1bb862702123c8417f82cd1e5a037422282d31e5601cc16c8f31036a479c8f1813b1dfe3cd21bbc2ff059a3cb406e81091e420b6479881b505a63cac039837685ff0f9409d8f3502123c8407a802f084e3fb4313841310a244d412b832729560bfa1f2c2651e7a0d8c0848f21004600a479c92471e4a06a40a6813b1e6a0424790844501ea473c427807508423bc21b1c0230052017c06880df019e127c79c4265805e0994794836305b23f0c1328f2906c60b640848f21036e200c791844501ea0f948f88073087d0f96017878686c70994794802f06c60f9406e8f2d059a1e1e3c3862704b10f9679883e502763cd407a81091e420d8c47287e310aa47441328f29036e200c791810b088a00bc8f88edf001a3cac20a82d30c4e4e2c12f43e582763cd407a81091e420d8c47287e310aa47441328f29036e111441b91f11dbe0f9241bc8031e46043473980dd1e5a0b3473786270f0d0d8e1328f29064e042409d859110063c8c086802f29e6096a132c1091e42099419683631e61099641b8f2d02763cd445a8f3f0c6209940848f21036e111407a878712da47c21b1c8371e5a04ec79a88b51e7e18c4132859100be0c9c79783bf06c60ed2132c1091e4203d416582cf1e563cc4196826511c922d641b8f2d02123c840db88031e46111407a805f05a2404440c91f1116a0cb47928f31078603b40b381f89033200c7918031103122d641b8f2d05a240440848f21036e111407a814d239d22c63188263102120de06e81091e4206dc09d8f35088a098c419c62d1021206603980751e563cdc253868f02e2)) (q (ReplayFast.packedGroup 6 0x122c2488f391e6e4754509810d0db64a9479242d384be143479a428984be3cd402d8141027e3ca4131810900be39cc0a383270a3a14542908f3b1e7a122c24c84911e723cfc79b802107c2475421d82d71e56468c8df87af0ab24d5401b8f3313520cd4889425f851202b412f4135864e042402f81351e210a260a080dd027e3ca415c82630c5a18ea12fc28900ae0b4c247825f1e6d0b4e0a0813f1e520ae413180dd1065097e12f8f3900be4754169842117550b4e0a0813f1e520ae413180dd1e9a3cfc16b862d1e56478440591bf10aa1ebc20880070ab10a2612f8f39028204fc79482b904c603747908f2f0512189c1698f3f004210ac31d84951e7a028c2f283371e6216648934363a85e543a19bc263065a3d4c40391bf226a1ebca5580030ab10b4e0a0813f1e520ae406e82d28513050409f8f29057203741448f3f05a7125c45842899e42097c79c8141027e3ca415c826300be18b42158187136e47148a18f371e7a028c1448f2b23c246fc3d78336851328447ab425f828204fc79482b904c6037421384890c5a1e6209fc25f05b63cfc0a0813f1e721c0416f871304de10e461c413f84be0b4c79582db1e7e050406e826f0dfe04fc793880f051219e440d8f370f660cde22c8273a6aa3cca09fc14104be0b6c79f86ff04de0b6479882d3056a016406e81091ce6083409f89bd1e6610d49aa8c3904e61edc40e852f11aa0bbc1db8f25050e009c3538d05261109ce61c8c91142630d43148f34827f08340a0826f04be0b4c79582db1e7e0ad406680bf00b2042479b8679027e4d547998053006a0f641ef8f350d3610ac61b425f80b2017c12f8f3923aa3cdc19b82731e690cde12f8f3900b2017c24e833684e7097c79c805900be09cc79e849f066f00840674303857a47bc1db82f10d66110a139c25f1e7201640a0805f0042033c2508f3f0c520af48e2826b84e63cba12fc05902820b7c02f802104de10e4067830304d63cd45818f3f0f9e12b4253825f1e7a3cdc193871b1da632d4482800310aa1ee410c430388720504381826f095e0b7c1818f350c7a1c4c61c43038c4e121421c81410e0609bc06e805f16063cfc25684a70dc63cf479b925d10a6478c40e88651d26235c2e38f2504020edc70e82f31e560a1c8504289856e0a220a0c1411e590bfe79882a5865a3c4213bc67904ed09ce7dc81b71e4109363438f248433109c74a41699e263c920a0c0210282189c3ce824d1e521e1ca1f82191e4e00f40b48f350c5210ac79f8067094e1ebc79b884b120905a616685ef02d109360a0802100be18ac3168f3f1e6a090616892c68283050402c8f2904ce25e40a0805b00b23ca41338057230a09343af835300ae3c84062805f1ce60904478424d9e5e0504126805b00b21914062805f1e3a0efc1da949b0615093602c8f2904ce016c79a805706063c84084805f1e62362c1628445036a18ec4aa84891e263cbc79c8f25078a47ba0a0c0210212017c739814104ce09b47948f271e5e49b416688b9041a0d0c1a0848506720c0c76a8f33049a3cd4537878525563c92126c4a3093a11ea0a0c24d1e7e008402f868d066e3ca432282c7054a49dc0678f2b02820b3c03991e11e62201c40291bf106a1ebc1b1806b05fe3c84a0981b5065a1e4c139436388763cec286879328523cf219bc68d049a3cfc010810900be49b424284191e6a3aec4088f390936127c7438f371e7a0d8c45c8f27066e051c181436387ae0994428883500ea10ac166805f1ce60c9c38d879f01b60c0c792834906c6411a408c42b0042042473980df066e3c9c45c820d0ebe3b547998811007e21543dc8e948d1b008402f868d1e521e1c166943f1e4e086419b8f35117a17bc79c42198212036c18182191e4920de8ca8258866f10ac01e8485066d1a361268f3f0042017c16382a524ee033c795814123c246fc3d7868d1e6a125c31d468d9ebe1a3403342a5858e008402f80cd090a0a9431d8f35117a12a42518f391e7a3cdc37e8439184a3ed40d981b904163c8c21f8f308c7710ac3cc42a58212017c18182a510a646a49768146849b008402f813105a23ce406780df0872121425584a7095a3cd479b8f3d24ba01d442991e310aa46a43dc863b0f3a4c3c01e8f27287e3ca4a1491e1049a3cc479586e706d60d9c873479d84ce09b4794943f1e4d18ee02f802102623ce42538f3709563cd492e88550f72214c8d491e300ea12b479e84850872037c1688e730dd60934794863b0f3a3e240328f211e5e090695582408f3b04247398003007e00f47998f271172083476a8327068e1e72126c10900be099ca14824d00d63cc41938f13076a0f0c792481990ca12ca217c3d907c23ccc79b842f14890a2614482ee839712240d4814f0846072c00688908397053c21181a903952046244841d2599200e8f1840c8fbf06b479247cf9e7e12b479e820501be121410682151e4e3cac1448e4d0e363c12135cf2d0e06037425584a31e7e3cdc12c820d042a3c9c795826b280d1c6e0db81b90e3517bea1f8f27007a1f3c25584a31e7e3cdc21c826d0dfa17ba3e7c6c100be52723cdc05f09521e6c16686c129391e6e2868f3b086e39cc7968521142e3c84a0986cd0f5e1f6412d8259064e0b6409e81b51e611e1e02f86c124d91e160a68ed28d8353440768f2501e2) (q (ReplayFast.packedGroup 6 0x43400680ed1e4a03c479c80d1002623cc8d187b31e5616bc79881ab1ea60b1446983930c4e225479f8779135a121c3478f36842f17342d1420b801a043410b8f290d821d741054217821a00340768f25042e3cd42908f3d035a03c479c848b0a2a3cec2e78437242205840688c311aee282c11f8894842f0584425810d001a03c479c8427091218b4209420b82c2212c086800d01e23ce405c8e730d82189ca5d851d1e6a3d54a014161821a003473981611e521b043ae820b1e76142c8ca920702c23b6a105c10d001a058479486c10eba1ebc0768f2501e23ce406880b501660424739843702ae159c6948f271e6622e410683471da905863d782670027043400680ed1e4a03c479c80d100263cec28a85111e6a3cf424481ad02820b147978dbb1e61004e21b815700d50036796813f1e52098c0068f350a2a147429285211e763cf400987af10c2058479c848b086e17247494161821a034405a80b3021239cc0778f2502ae01ac7298063042e3c9c01b84172311004e0068f350a2a3cec796813f1e520ae4131810d01a2058421b8f3926be004c79282170ff6055c3138d1882c3003479a85211e7a145479d8f2d027e3ca408680d109761fe443280131e72122c2e484b2802722140068f350a423cf428a8f3b1e5a04fc79482b9021a03440778f2502ae06b42e5813b03d23cdc79783b707723cc419f85970ef2168c2d084990aae3cfc50986e1227d0036796813f1e520ae413181610f5e212c8df800d0c5a092c0098410801b05843d78f2d027e3ca415c84291e7618b4288800d1e790586084805f028e3cb409f8f2904c6043406880b50166042473983270ec2058479e851b0a223cec214856700ce3c9c01f82d322623b5479941618572098c0868495028206b4792935f084e086435f8007265a202a0a0c10d01a220ca09fc10900be3a440a3400d892a212c08680d108261054213800d26be1f7c44a410d84be3cd40b0810d095209ac79e410d85123ce412f8f3500b6050409f8f2904c6037402f820b1e624fbc795810d0c4e47848df87af04ee145479d851725b509de09f8f2900be097c79a805b04163cc49f78f2b021a058479081af036e3c8c79e80790a3214345b880ce821b082c798816105123ce412f8f35028204fc794810d1e4206dc79e850d1e76444425b410d85123ce4086825f1e6a04fc794814101ba14542908f3b1e7a10dc2e484bb1031082e0b0825f066a3cd20b0c2891e72043412f8f3500b6050409f8f290572098c06e810900be082c79581611e6600fc21882a524a21ebc03a800b237e3cdc12484a3064e4fbc17f416184163cac03d82891e72043412f8f3500b6050409f8f290572037402f83d902c2479c03a8f3709464fbc0678f3105ae159412f8f3500ea3cdc251911082c3082c795807b05123ce412f8f3500b6050402f816108364fbc0678f3105ae15920b0c80502820374086813f1e520ae412f8f3509463cdc03a92230fd2098c2548f3d2856205c1448f3909563cfc38082f1076e03341058f2b00be09dc79883030ef20ed4193836b04923c8c007834b02c10c0e0a0813f1e520ae406e810d04be3cd42518f3700ea1f4441d888b04c60a2479c84ab1e7e1c048cf828709523cf4066820b1e5639cc82886c91e7619d428485131f9109de0a0813f1e520ae406e810d04be3cd42518f3700ea1f44445826309523cf4a15881705123ce42558f3f0e020bc41db877b11aa168c79285c7298d082e1448f39021a097c79a8141027e3ca415c826301ba01cc10586492872479c31388130f660a9479983d91426532479b82771e7d0a9601f84311d290a26086825f1e6a016c0a0813f1e520ae413180dd00be12741448021019e0b5c7958073054a479c32487b30c4e4d541f242a58512097c79a805b093a017c01080cf05ba0cda144c25f1e6a127402d8141027e3ca413180dd00be0a9419b93ef1e560c0c31391131e6600fc144885b0f662014031813523450a2612f8f35093a0c0c313841b07a20a2479b8f3f00be016c152833727de3cac33c810d08850c0e1448f371e7e097c79a849d00be016c152833727de3cac33c813f1e52082c0a082b904c615ec8f042a585123cdc03a825f1e6a1274086805b028204fc79482b904c6037402f83030c920a943f74303828204fc79482b901ba0a2479b8075021a1f4442f8f3f26de205c12f8f35093a098c37a805f0c4e444c20d82171e660f4479d803f0a2a4674790814d06063c92152c10d028204fc79482b904c60374084805f239a0c9c15243379e620cd60da81b91ac50a2612f8f351426189c09f825f1e6a050479f82891e62043479482b904c6037472a8f210a2a148479d8f3d037210ec6c442d38212017c0a3833b1e5d0a2612f8f35093a043402d8141027e3ca413180dd00be4fbc7958a130c4e11648f087a31e6646fc01f87af0ab210cc79d85150a1a3c840db8f3c821b097c79a82d3021a3cfc2498a32821b017c12f8f3500b60b4c2428141027e3ca415c80dd04c60a2408684451e624fbc45642d385a63cf40a0813f1e520ae406e8263051204342228f3104be3cd402d8021224d0b4e0a0813f1e520ae406e8263051204342228f3104be3cd402d805f091612642488f391e7e3cdc16e91d4821b0a24790848504be3cd402d814100be1e4c79f82d31e7a) (ReplayFast.packedGroup 6 0x3cb415d8f31056e3cac15e8f3f05723ca405780a31e021eba051c10d01da3cb40098f35000a0aec79882b91e523b2c7794013800a0aec79882b71e560af479f82b91e523a1487e4005801a0434068800502123cd409e801301464d7c245848d038a3cf479f8f290a1a11147978da51e61004e0a08f2d04c6004c79440a3800a050408680f301463cdc79281091e6a003479081351e52030c3d787d9237e284c3138eef1175028e0068f210926124405140c39e4a04d4794800d1e4205340a0810d01e63cb409e800502123cd40688063027e000c79991130c4e030c7524135827a043405c8e8b001a3c840a681411e5a04340688e530f5e203410281351e5508163db881d0f5e215c0a08f2d027a00140848f35021a034487990fd0c4e3cfc37f852f05de23541db82871e62165c85087790cea1b12009c1411e5a00140098b0c828304f400280ad001a3c8408680d10172017c07880ed1b9a3ce47928f3f091607140a68f3d1e523cbc78e820b1e6104f600280ad001a3c8408680d1064e04f4794823b000a0c9c09e8f290282122c79e81091e6a02b40068f21021a0344796826310121434a094141801a3c840868f3926be03c479288b71e5904f619380ad001a3c8408680d102823c9c0e28f3926be03c47928f2d029a394c3d787d9027907160848f350916123479e8f3f0c7a1e6a0a0c10d0172042479a8013041a003412c863d1e7e1e4c79d941308762aaa084c00d1e4204342448497092a3ce49af80a39e7e028c79e4013841a043405c8259002609bc7964013821a02e402f80f11b9a3ce479f84890c7a3cd2002c013000a3ca408481379d0a46643654109800a3ca4009800d1e4204240a68f2f1e4a0cf49654109821209ac3d7880d001a3c840d78f23002600147948e47026e3cb41b58f2b1de604d61048f068213004c0028f291c8e0034790810d01a24674001803d23963c9c193824c800b00147938207021a0344009826702121ebc8df8249026a203411f8f2d1e0e3cac125800d1e42391c1b58fd7035e3c8a09ac0051e4e081c13381090f5e46fc1248013021a034409a8e47112904260028f27040e00f41338013001a3c8408680d10176018c033814d1e5e3c949af80ed054a08647968f331e6a0714888862729aa4b3c4b6400584ce0034790810d016a042412f814d1e4a4d7c13987af054a3ccc002880b235221540a0807300ea3cac8338f36828304340068f21029a3c949af941301a252cc79e850d1e6a109c9378218800b099c086800d1e42097c0a68f2526be09cc3d782a51e66014c002886101da3cb400980d104960924313813502823cd473b8703085e532479f4005854a3ccc08680b5016604241028005006a08641ec8f3484e7004c0068f2104be099c08680d1237e391c44a8135035e468c6ff425f84ce004c0068f21021a034411f8f2d04e60edc12f87b50f6e09dc3fd881d1e4a0bb40d483831235097e133810d01a2018c135800104bd09de1e08f2e84e708fc796826700260034790810d1c8e097c0d781b703523c8c79e8f2526be09ac3d787b9237e21ac1398f351cfe3cfc9608327234610fa139c10d001a3c840d48f2526be071438187c6838b04340068f2103523c949af81b71e7a10dc0e2426b821a003479081a91e4a4d7c0db8f3d01a201ac2138437038a3cd212fc23f1e5a0034a7d8f20847f099c0098e47026f0034790810d01da3c940d480d129ed004e0068f21021a034479881b5026e3cb40768f25029a004c794820b84ce2552009c1371e5a004c798816991723c9c01e810d001a3c840768f25029a03c479c81b501a236fc7958edf0f6631aa09bc013026e09a413181691e4e08347944137821a03440068f211e6206d409b91e7100a474411f8f29065a082c00794aa847f004c11f803d1e4e0936106810d0172095a11fc013001a3c8479881b5021a034409b88950f5e02e4084805f233a3c4c792935f29ae0934793413f807e04fa09bc0131e620034790810d017202d4084807300ea00040058f2b1e6e04dc793820f137a3ccc0b4813f0f5e46fc10594d71e51082e196824882d3043405c826304ae3ca209fc10d01a2042402f82a500c64d7c0b44137802600347908f3104d204dc794832d12c904de80b8013801a3c8479881b5021a034405a8109064e004c794820b00e601d40048f2b1e6e085411f8f33137a3c9c09f8f3926be03c47928f2d029a04da09fc10900e63cac10a80751e6e043405a89bd1e4e00240008327001a3c8409f8f2d049a1ebc3ec94aa849b09a408680d10872019a09bc137235e394a11fc20b00120004193800d1e4206d408680d1047e3cb407880ed1e723c94218814d2882019211fc20b00120c9c0068f21036a043411f935f1e4a053409b8f950fc108fe08680d108624d5411ec7b910d61c0c25a420b864e003479081b5021a034444a87af047a04fc10582731e5908f608680d11e724d7c0788f251a723cb2105c00d1e4206d408680d1016a02cc0848e73027e3cb4797833906860584793803d04d210e49284161841a3b5209fc10d01da0932009c00d047a4d2a006c10d01a2042402f800d01e203b479c8f2502c2212c09f80131e26055c3c28f2f1e763ca419f85151e623cd40d582c5084e517209fc10d1eaa0032009c13f1e52099c09f8f2904160c9c0b091bf1062)))) (q (q (ReplayFast.packedGroup 6 0x11941c845718e7604fc13e8a3f0eaa0c5c4ce857121ea435a48cc4c90e21245e3f78cbb00c5244e0a88a6d027123fe13e929a91f3448c3d448f380f65482478c07124b1239605b80cb0995238e1cd836e916322c489148d5879a292a468c249153e046c57048cd891a3382031c03b01b6054c03148cb80e60adc8f348c58b0e130c38a847f01d210b2321c27d0fc911e639887350c8510b623f842d08f114d629a88c5270a34ca29acad315b214d456a48c58a8614e468f48018086476440048bd917a349c3398c0c917f2e6c32e8b2e917b197446845b18b6222fa276c4ed118a2ecc08a8d3e917304a43d18124916f050c08748b5916a19a43398d92916b344461348b196c250ba456c0710ab61244627489781a6515211fc23f1602046c56b489189a6273a445c88b209a045c08a8d3c91172c2c550811b15c522261c2835090f731945fe485fa782238a42bc4c30e290b0616282c12101168e1b285a290a72dfc0f08b968f33069c3cc468d81de1a32365c5670d950a2618d82888397038c0e5483780e63e8241ac1c1264120ce246893a90631a744eb411d8c2e0472089c61702251e7e3cf882e9037123c876426d887209b2207c489081d204e14d904484c71d7413148118c7a3d8a407c60b1f4520360698e4890170bf463e4809807221ea403c75d145d1fc625388968fdf05dc47c47418d3a1d023f0c6a917950cf60c4833c8fbf1a7c98947d38eb240fa3e7c69d1eb51f1e0378e348f47134c7b643ad875a33d23cfc95f19251e760ab92688b7f16fc49244ff8cce13fa3cdc04f23111e6606a91668f2706bc7314087851a021a104c05700f6083c07e804f006a0b540e4939506ce08248d9426d807a09b474a47878ade44ba3c2c2d70d1e4e523bcc14f241d1cbe39793e08e3706e43bd94608e0f244c21489968dff3ffc85e46f585b20972375c6a90ad51b2e89980148d931b5ca7844838d520bf42418bca8d8b1d445df94dd29c60b6e16d94d68d8336bc13986b1095e3e4235fc58914a613ca359cb7306e11a6e2c491688d331624852468d8942030a343d5730ae519262c38dc8871b0e34671463b88120134892452d8eba14b2306c355028d05962dd81648bdf406c38a45b381da08022d7c9e11931168e1a8835305b220da2d0c6a50c411666818814d1ff115ee1bc8ab88acf1a8488244858736121473843918d3e0e422b2c5b91ce1156624484b48a4b04f43998a848a2f04343214483846a08e4354922a89034394972405b8a2e1cfc3b8805b05ba07343c58525033e068c07f80790906426c441848089071cf439f877102421114241451780b6145c2928e330eed0d8e6e8853f15e9016e29281a30b22016c382830880b71494a7a85590f160e142c883ed00b6015c50a8a1d11b214cc1b145598f1612b49708a5d10e514be0d481e48a4b160c2c492308a2f1e2c0e682dd095a449c9f780792606067c7d7858323f1141e383877689770e947d48cf2896f1d5c2d984ab8dd61e32242c3cb079233c43c7444580a2436c204443f81722d5a217c507085e045c08d8adc885f2c1c08a8d36882b120c2c0845708f5104635a943a87cb1b44a7843df8eae1e421e0c0f90fa50e4e2489400869708642448ffc86871f34439836e867f03fc0b9433d81fe06ec0b94337987a19a46fe43358da24d0a196c59511fd0c16350923a8607114498842ff8c2604f2178c6a304fa0ac2177c58b1b590b4e34e93a500a64c4a163c26d13760b1c2e6905c858f099c82f42bf8736529215cc6d10f1d0a267369393072a0414a23835684ef1b3c28742738d520bf438a426b8daa4bd2131c60d1aa5097e35782b284a34284800424d8062007c09242498492045c08c8b6c84932ebc08a8d3a847f08fc5d281151a6108fe08b811916c508ee03e84a5283908b666f815102aa3e3210ac72f0e6e0d42105c2fd079108263088c9c82c301640b04207857e1922102cea9140907162698fb082d336fc3d44141870a264a09fc6a304fa1a6209ec451262904de35086af002904d635788ca821b1cd4396834e8213122c0dc889481870b74a1040a3a20a47aa02fc0ff1255001e24580d90ab6057c3f887ed10be1f042208007010500de07193248027112c006c6a126a5001601b832700be3ca40068f21000a043400988b91e4e08b47cb4013806e0c9c02f8f29001a3c840518f25029a0014057810d01a23cb407982bd056e004c79f8f2b1e6a43cc75b86271e6e29bc5d54037801a3c840518f25029a001408680d1006e3cb415b82bb00263cac7988f3508563abc1b587af257a3c8a01bc05f1e5200140068f21021a042479880371e5608b4793820d04a100de0848f3100be3ca4061800d1e42028c792814d021a034410a836b1e46492401b803d1e4e0a641194109821a03c479c805f1e52030c0068f2101463c940a68005015e02ac06882c9155e3cfc03187af1ad64d9202fcf2f001a3c840518f25029a0434068805f1e4e00f400282c51e620ae479683bf057e3cac061835b064e49246ee405f800a0b1479882b91e5a0efc15f8f2b058e3cfc08680b51dba3ce4061800d1e42028c792814d01a202e402f8299041e0dac18282851e461b441da8439064e01ac8d7921881873fa40518f25000a02bc08680b300be04dc79882bb1f4e3cb479c868702d1028e002810d01da) (q (ReplayFast.packedGroup 6 0x5cc18f8e808267115c6858a6f122a04cc15148f3802a292a00bc01711e524ee00b893a932f005c4cb495f802e257a242c01709091a2e00b868a92f7005c4bd479b802e1e6a346c0170d191afe00b86be8bdf005c2f74481802e120211dc01704752fce00b8cf897e3005c6834beb802e4582135c01704d512ee00b84ba97c7005c8ea4bcb802e3b524dec017137904c600b8130977f005c6d340c3802e030a5d9c01717e12c3e00b8b0e975f005c8954bab802e4f0a015c01700552e6e00b95a296fb005c71f4b71802e340a5b6c0171fc92d9e00b8cf696bb005c7ab4b5b802e440a17ac01705e90e9600b83a492df005c4b749ab802e26aa5abc01719e52d5600b8cf0939b005c4e64b4f802e3212199c0170665048600b8120843f005c10f49a9802e26a25a4c0171aa128f600b8a3c9687005c7de4b21802e3faa586c0171b6d2c1e00b8e449607005ca484b01802e49da57ac017283d2bc600b93ee9583005ca114abd802e49d2557c01726d929b600b93ae93eb005c9bd49eb802e491a4e3c017224d246e00b92fc8e83005c94445bf802e457a2d4c0172251033e00b80ce806b005c01a4457922a04cc51f82a3802e1a9c3ac828f0fa61b2c906858f0e561c9c6458321019e131c0478b5308fe0f6c22b840905721d041b589c685172e841c08d2c826724541458d93148627d4099428b947e2454524858928e604ce00b81332a2a27ac39587250e4e0474190828f05460ae43a080cf06d64572099c0170b1216a409985bf0515245648d8a4314da2454542c73b0d9529b648d8d93122a342c5368a6f87022dfa536c73b0b1228ca48dc91b147d294e08d811715a5246e48a873b0d96245439d85891466292248ad4a7122a2df4a5386611235291651f8a4396fe0e046854a3f86f20df45af4a33a23e159c08e4a2f9a4e0e045cd4a2383c22bd2418c0171ea21b4435387250e4e09d415c878d0e8220c438881cd05aa494a506c0990cfa068421e8df69403026c00f912e93d7130c3539133013204d413a95811f3a4d9a4ebc58f13d526c66c683791a3d24566cc86611b350c2618489150e1925a6334864f186924de00b869d0da21c341848f511f761a4c97e872d0571245600b875b297e4bf43c64911802e2a140b88f7108a21a741b584810d2e449c263808b1291240613e8be3027d134626885bc827b04f41b58a84827b1a84228813d0d2e182c97048df9ee21ccc2c08451027a0dac2bb44fd802e4392201c40309f91e262be85f08e2f1b8428743ed8b024b0a184c69d0f11031648a9341292502d60dd818903f101661e18ea080af03b4aa8402581e249b2011c7d711bd005e00b870500ad005e02b802500b2008c00b80b507da26c44b4890112222834500812b044e04641338fbe816b015c1848591004a031405a805912d2542c80a85a11f660c1a012c3ed004a26c41c0858f126d17fea2d8a7a840f06b4103422d87a60fd202bc0570e2e17fc51190eb0046005c4d8836102560e044eb81f52a99015e48085ff1446015c01180170b8e15541b0812b045917fe2ff86af0ad628ba511c761144528be82789b0944743ac02c8057062e0e541ab4a159c4e08d2012c017004a28541194a1d94ba005250bce990eed285600b802526ae3e2a508c3a106ad282e04c825e940f027c0324a0589f6220a4ebc05712ea24022fac1f10be9271e02893c4938b1a8c2b090d693772c845118c78936f2d541c08c7e890b0e6c7ef84848ca319444db8e5f0cd6380a4dbc65f0ca637ea328cc3b18b6194463049ad8e6a1cc439b864728d23aea4cec2731101265e25f84c7005525f6370847c92f71cf473595a292f31824106862092db0ecc7d4495f8eb20a3c9a1870d0e1e1e341d79288897712ec1d2934292ab290c63b4931926225f249dc0792ac124c64bd818102ee3d1a497cb9907023492440c88102f6434c6fc867318b122064408e0d1dda319a440d0d11102434a495c409124b1aaca71491b86f234aa33cc6791ed120b624384b324160212282c5850a0915c61e985708d1732746644571892e47921fbc4e9008e0fda1c8c1752a590cc6246870109710c3e80c8e750c4502264978a4b126209f4044830f0e6a1cb4302860b21ae176c492957126221b4449d878d210a54b493a94cf20750c3e0448a4b04fa35c43a086e1125502265258b5d04fa31542b88b5b070e1d2c3458d710d621dfc46f882d0112176c187839104ee2da41988b288723292c13e80890bb60c7418f868b027e1a8c498957112362d9c1c889bd0c3d0226525868b1ae225542b88613027e09f44978931076a033c1b783730e560c7c18e817308aa44ac2b4808905e223fc118850716ce246cab849558dca1b54495c9252ae11a2e2b88a4b04fa1a8c39a860b06de176c49283b52ae20b7417b869711fe117c3884571949609f4351892f12620c5c4ce836f074e15c481d82f101d2033c309860b124a55c4135892b0d2d184e09f84a71ae115c652586130ae2312c34595710cde2ca2345ca4b04ee2da432e8b288c27292c13e899d0d4624bc49886130c0a182c49295710d161a5c369927511fe08e602582388d17182c3028a4b04fa0c5c1b783a721ae2674351868b12764b5c2b489c492772da46258a4b04fa1f943278b66925740ec2259274924b2da432c8b2892371994594439185e2) (ReplayFast.packedGroup 6 0xd2438487cf08b2310a212c0210b7e40cc0674403993a0e2426183470a6e00943648207098e12fc0108daf0d621b6c4c980cf070a4e840dd8e6c871332743538025004209cc12a8e430e2a1c3418086d9019e0e242c381ef0be6071c2d581f3033a1a9c50088c4874f008434e8c510d9e16fc38742518d3609421c5d4fd004e4cf419b4389993a009412a8273069232740128273062e0e5456189bb06bf199c3348c72869f02dc05d85c486930c5c1ca801504a10d1e6618c9c866f0c5c1ca82519cda4e4c5b9825084c71b3c3058d711495095634e86cf0e1908e61d383a9019d05063b88714812b0ab411c82ae804b0094269873f0f961d7c64e80950d621b5c10387ad0b22050431e8531068e138a0a0cc9d004a025435887cb0dae081c3d685910ec60d940a08993070a134c3af8021100e0d3c1a6810d230a14542f7858d080505062a685b0812b327404a88e9040d02560128263004202544d484d3116a286410a40958ec60d9464e802519061f2c3af80950b2214b446c85111111025664e802519060254269873f0ebe050412a8531069228740fe83371b51095639f8637144d050631f8526812b1d7c23c8c6b06a6050c5f94025804a16443e58c9d012a1ac436b87ad040d02561af825304aa098c012859102821f2c45a875f193a1d8c010855506ca4324353879f040e23641c2838b071217bc04a831706a102560108143028a148401a90bf092e1bec2c78095132e3de4862806f01b2109492b435f804a1f2c3af864508f214841af83570756081a2f7c1fd20820cde45a89350cd219cc5118de8804b0c5c0124207840e0cda012c02502821d8c2f7863d0c6a155429442078ce6081a31ac75f0ec6050401285ef0c7a30fc64e86cf0e52136c6f1802104a618d434586db0db2526c3e588b50c4e051428583490682338406790c7217e42d4861808b098e2eb41c5838900ea0f5c7bc9165218917be64e80250d62526c0a087cb116a1d7c3b185ef06ae0e144c98ce08bdf32a42aa83651e06336a012c1410ec61554012451784ea308a10ac37d06f229143398b28840f199c62e4025840e3274a4d87cb116a1d8c1b28ce116260d2480186a700421c3438783a90049081e64e81410f961d7c3b180210c8a23e423c8419028a0d9486490c7069e1a9c24c8207019e131c3864207a122189c05c851705aa080434290a9214641040708206828322d464e8c870d621a043e581410b221eb467041418bde1d8c1b288b5190e1ac43e5875f193a33cc31e88570a6208540a08cf090af321c64e86db0db200840a280cf10ae03b43244cf38d621d7c64e8cf113260e141a6834f0a2a4612678c68119c30de466b4c87993a320e3538d5498d71d7c32284790a2a0d4a621cc83288a321a417c6690ce629223e5c7cb18863a5c2a0882e988714cc2f7c5ef193920be60186691a4914b613184d300420d94621882f0a5a18dc2c584038e7e100c587482f84a6098c269802102860d2401a882f08061dd42bf8dd50e19310e322847921c52fce26980210f522fcc2c584028a6f1d8c62190650cd214da3e5c379116916c636d86d900421f2c06781450b6214a431e872e8f97484426487cb1e95310e33986670a76310a2f7c0210d4e130c72c85ef18d5337e3a1859522a10d7e2c8852106bd32a6399851d1951336e99c8c3e99af34bc3338d5e9993376c3338e2496372c6c3338afe9977525425694f0997347ac4944cb5862e0e546f08e6c993b1d8c4404c99872a0f2a359c6b306ad145e3af82cf05a2145a649c253195132162568bb298ff0df41c08d1298fb03f41a94c79873e033a5f8c9a90d15137626e8bf098ef0e149c14c7397da0e0c5974c718702350a44dc33316b50b9628786e30dca0ccc17280ce8e931d2444d48578d4e215a448c54d112131ae2618f4098cb02642c7819e8d7f07d47d786bf0d3128362c78a0c98ab1b8c37280ce98a31b8ca6284a326a531065978381180530f618b81c706e130d618b86a90dd60dbc1b88f93288e2dcc1ab4b9987361d6ca4a8b9929e1309e180917497333f349c9413799620e0c5cc401f826e330c00f4c2586fe32ca50ec6eb0e7e163450e4bfd8cba37d25a4c6d10e1927ae65c837f1a5921ee1c08ad2826f007c564813689572dd41c08cfc826f12ac09b8b9f0b270e0469544ab8b260e0443d84aa925f1bbc3c74593826e12ac3328b2e895704dc4974483826e290c09b8a3e888b02ec06581f88547058c17a4137803e163439f91331466238a099c7590b8212aa00fc133073611148b98f75026e0afc3a782b90b261cec00f8f6b038e16e4151401f87363f7c7ba82bf0e9e0ae414786a9274207044f58aaf0fc2120c00f80530829164e1cd8fdf169207ac9d08592826f04dc4978c2517fa0e045cf4c25a9f234aa5a2ca5316892ff6332891587022cba471d4db1a4904de48a813702651116099839b1fbe11145fe87590fa60cd499893431f5212ec2df85b9079a03bc1cd8fdf0bde09cc3b88f6b1f9a05cc18f88e297fb0e6c7ef8b4716a70c0425d4b4787363f7c72084bb8fa612ea222c915026604dc1458133122a04dc4978c41070221ea09bc39b0d9604dc395872506de0c84738878f002e07c472080f1011e2d4c222902a94df0e045cc4915907e04ca22bc45707020e0c638445796be0dfc5a342a38ada))) (q (ReplayFast.packedGroup 6 0x59401086a70f3d0596184820d1992335c58d82591bfa19b473386a9004a36143a38119070248145e88e3d06f24f2c0b581650b06370c2db85f50849096601286671afe1d1c08c853f0eca0c94464861910de3fda106c20d06c6199c3348258841b0c243b183a7110200943b18361071608321d3c3a70611083610688b4874f1d8c4408743004a199c3348c03182e30b461b918b0bf6231c1c08d6921ee2cbc2678c2f0e8a4f2c61885910d8254ac45a436386c6151c29d8b04873f47f400a433b83ea0052184c309063219a4471431988f6300a184c6730cce2fd41bf8c0a84b318d4555420d905e21720bfcc0b07022cda0acc3fd22b1049e3918126821b0bd4677402582b20eac0ac83090eb6009439e8791021a05fc30e88f706760c6410691310a360d5a0bfc15909b61d6c3c887d3004a1a9412c861f0c0e05fc20d85111e36451c601410d82b20c2426d83b10fa625b401282590ec616840868365004a056426d83b10b4252fc30489a30042033c2df8e41202a0e7c601430984b20564012802116e2408212cc3dd02b2009439e87630042136c352830909a6331420a8407135252643048bab04b2050c3ad8a110b450c260ac894506110cee0ac875b004a1cf401085ee86130f740ac84db082a1f4c4b680210762033c18480250d4a1d6c39e8763080a0ff41f789a90e2a1c342df80e9074e18745a78de328da0de41cf833a874f1a942d085ab0e6615541d34415804a0f7426d86a502b21f4c184873d12da0ec49c4902f0c0e00841f78715014610521d8c3b10dbe52fa200c40122b10f76012873d02b2180c47b875b004214dc1ee866d0cde0dfc5f68ca51f6617be18b8bca87bb14dc012873d02b2180c47b802116e21d6c355840507fa16ac4d4803502c2329440783dc8a6f0094301861f0d5a14dc336866f08f514de0108159004a2dc4301861f0fbe1ab41eec37f06f20f7441f8ca683ab0dfc0ea44f1823214fc192447998f60e0c00a8b6887ff0dfc1c0801516a10f761bf8015136d05660ac847907fe0f7223dc37f17d90ffe012873d0042134c2a687a309b6273c30183ff161d0f760ac84db07ba19cc3378159004a11ec3568d2b0ce619bc0ac8dd715f6383c65b853f02321d0c111832488f705641ee86730cde34ac012860302b20f74339866f1bae2bec707853f02321d0c23d43dd82b20f7426d43258eca232443788230e420c9223dc765119221bc30f83eb09e1100e1e585f1123617da1eec47b004a11e40ac876320420f741b284030eea1ab42f781f51946489c9c94403804a407c23c43dd82b2408423d80250c0611e41ee861f0d5a17bc1bc8bf708064ff427981f50a6e32aa1eec47b004a180c39e863707ba27fa31bc02100a626a4587863704a61a2a31bcca90e5d18d629f8547185917be1f9866d122916c62ea8c108807100c3368c2888f3056423c84da8b0f032405b83068a6f0e7482183ce89ff3044275c3811679136e26d876321d230e432e8e0089b719cc336865b18bd11e623c8025099b180c7d982310d5a187c652873d00420ff45f843398672201a23cc0250e7a11e434f87df149e2aea23cc763004a180c39e847908f60094301875f0e7a0c5c00a8c0f22920ea4916889f21e911ee492802488f30d9418b889f0691100e60f866f1b3105660128ba902b1096612c89a31a390436304825902190e9e3b08ccc873f19cc32d8c0d06a30e0459c433b992e307a0bfc6a50e6a05fa0ffc7350b0d05fe3048357134650fc38741598a6e05fc0128ac702b21d8c01281c5131e0d940fe81291fa64104217865d126905663b18537004a07144c7876102fe2b1c352873d00420e9c094835123162324437839f080605140a1833b0b5605641f583fd080a18745a7873916e6133427581ff08f229ac1e28cb888f311bc26381fb125107fe5c986731661056635285ab0042187c3ef87330c0e2eac025815908f607fc3864159804212fc99585bf0a4e1c3c2c8815888071d84352873d0042100c81783fd080a26a423c8bf0873f00841ce839f077e13fa1a8c025038a1a940948763131e1d8439e802107160d440a281430b56465c10884db07d62f2c30e81612262227c1aa84cd0a3a2dcc1c2839d07de29ac4c68a5723d60164437892909d62e4a26dc6a50b56008430f87df0c122eac26d804b021a0e741f784151b0611ea2d5c0210c4a0ff458343518ec2100c1a885878422188229bc763004a1554296c6a526690e2e80580211b5e09cc346820a86a30d4c1c5835089ff0fbc53544db96f250fc1e4447992f20d5a201c60711610fbe26384bf019d0e9e6318acc871725e45bc417f8ec600940bf8a772722014c01083fd1352180c3af873d004248b447b816119520fba1c4c27308d6389a0bfc02114ee4e4402983fd13521cf430186a50d1605fc9c9430980421a743688308868f17148fc8255893e1c32128cabd0e290096012820682cb136c0b2420789fe25a427f8bfd1865009664e8025040e130c9c98395062e1d7c139825521420d5c1c585a50a220942103c207004a1d7c64e83951cda0d1c2018389025200540b183a6871300846d793a107122d9a201c27304aa00540944389873e4e840f58128840f327401286c90ec60d1c3538389098612fc26382070a6e15542018235084a03241cf83171cda05bc644893b079a) (q (ReplayFast.packedGroup 6 0x4f2506ca0d07022d2c5064a7584fa4e8c30993d106651b9613e850f0dca15e2044c37d011129ce36892408907120c6ce4a118c162c3a4facadb07022a6a488cbc10702352a466c73f1fb9184630888cc821b02cc08648ad836622b20b2c2c902c9237e0718efc908f2e647364059859e016209ec911027a237a051d0cb01451bbe2108f0e8d67005c6e3456d86c228f2271ccbb292a53c43ad83a1213e45c49c983171cda0ea413c856d05ea27d437782b30ee2138c50886b289fb09f47b2884685e31d6410640938d4640ec1788cd300ee024c15183330c261cd427e816721ad265e2b58395132e4e4a151c27d12020dcc6c084a70545295e1b083ce8d771aec5fa866f19c929561b083c885b30e046af425d84ba0b641e4464187061902527c2dd0799114e2298026946716fc19983c88aef01e403e8576905b036441645038d62140a516c3ab297e372c497423f847e2a5a1a6d3931cda511c1a64a23a9e252541d48bbe861f1c8c187434d96e60d3250cc5850a9a17da508c5b929291a7e2588cde8c5f1a7c31747cd89421f32506cc7507062d8a500c6d10fc927fe1cd833493eb0e6c1e6913b14122aba4f3c9e707020dfc54549e795720e0c54645658eb215922dac5b5019d273e87d8896939b071c067475d8eba2e6a4dbc343157a1c4a4d6cf87077e0dba4d5d3f50225246648c80ce93471b843f2437786ee0d5a295d0f516e614aa4cbc29d23f91ba622580ce8dcf1ba437380ce8ddb1a747ce43a387461bb24bcc6a905ee0b5415784710e21096e34f897904b5264e0909124931b0fbc38a4969894e1e3249acf451dea0012498c555131e2f0a10cc03d04311a561358694925300b42048cd0890324a40cd4455806a115424049298e66333a468c8d1125207845e3492995da23445c7492581920a142ed48f9a6823afc474c1c906e115e61b785db0769077e0ef8aa089c305ac2c184e108aa15e2066c0cd1649236605c80bb0ded19365918b1d0c9a2c62468c1db03b236f20efcb1503be2bb2466c44f2629231635286228b5b16b4a7e48bf889e4ba21ffc41707fd22f638a870f098e12fc16e92b71502033a45aca270c8d22c61218a9c89bb323c26e80349047284ca648f728f9700c420441698d9e05a46484261926209841ee462d90461f2a0a8d09102a23fe2315cf4324a2034c7bb46298c5218ac31690c08c53422c3149094913f422c213908e848b0be41df8244824f0144093488980a2102242ed11724d50a4682d8f6f0522420242bc1fb01920c1a41ac03b00720012411d1ed104520be06d81e88dff1bfc7ff90b8904740b4707480785a21bca3e5d1551c151eb600f8d2e8be345e490981110be1111e356844685e7207417947a386f234ca3bac37f1a8515ee1bd857a8e170de4385472f86fa2ca2390c73d0d951c6e1218d148e170df4546422594aa13dc1128c6e849323441248b088e13294c5a28b5e8c0318045ac4667819a199a0b6c02902d919463538c2687530ea461e43318b1e28ca103c2070ca103960728330810f034c04342178916085a0f3c0e303cd1b6e0ac8b068db303bc41a41598c0e056227cc19509f204a2360cfdf13991a360188d488d030af44664667818226aa1d6c0c907590d2e213834a878305541e0464581c23baa01bc1ad006d085e0d68216800f06cc003463f9fbe2eba0f3c1ad03cd18f60778e228c6f1a7c55d46359fbe2d6a2e0cb8320f10e969a185c1074918761cd892e8c3352bc69a45f187d628322f7d34106e5176653a938f14c116ae1cd83de8b470e04598454783b6176229bcbd3070228b2278c6611719136e63f89e7170d11ee13a92fa88f3170c964442582de10542bb8737191110560b78578880f2af414c85da82db00c400d8b5b164209e40b680ce8803009c2bb43ff8e5626b21eece5d1e923d8480743a7875e3ea2184c38106fe2c9a108c211164e0dfc594421187020e0c5f3416589321c6a089c11309b60594563830883ab0bf45a3416583aa044c0b241d583aa084418483638e7a44ca184c113040d084608988bd022619cc32d835083ab044c26d811303aa0c2400a41d588ae044c45e865b0cda044c675811304220754184c5891c4e081a0eac65b02260752108c65b02260ffc23c4165917a0e0445f411382ca0844089858d0e7e1d8ca808a73110108460b28363004a0844089876311020c24522420d86c21212089c1650ec6044c1b18880822708440898137958e115a089c21122fa0e9c0b285850e7e00843bb81130a6604dc106870b0d3504de10884568227084409b811311c504de108835f026d0e9e108801508ad0e7e357933487170d842794211842219b4333867302ca31641b1c603080108562c286a926650846661816582ca180c108821520420e2c1b181650c06084410a902107163ecc1108025073e19bc60b874709e22aaa1cfc6031f6608846bd874709e22bea1c5c6730cda31147d98221004a30743a384f115690d8e6eb866f18590856108821506c60dfc8104363a29a32da10ac2110ce619b41f99020842308440b28ac7042a19cc5224215842a3004192c381165909665638a4a84230964108430986c20e2a108c165272229dc0298ac70d4a1cf43bb8bf7244a08448a4836f07323e0a12cc38b004a4872106c015073e1a6434d8397073227d20b2c7631102) (ReplayFast.packedGroup 6 0x112e6b283ed86fe33b21f2c0db23710f2e1e58b5f14a6347a1e5c70917260454577438f87022f3a1a6c3d507263fcc04140c58b02031216cc62d0ef9016e4e3807700b507de009801483474bdc20990bb0c624222009c02500260f2c9c982811cda0e5434e81f70d1e0fb418b83e508960b64348909f034608d437d828313c20edc095834d071e5264094888b1f810d3676c90690eee0f14a8a845b06990fb6388896f07990e3e33a832707da0e3a225cc8b1912426c2df891887db0b2424c924d0ef62fba1c7c2c90cea0c9c77287770ad22dcc7fa81b5071e20e441d83ed091a116c83b43ed85920c5c3638627160a54621e5c44b03ed0b669c981f700260a0418b8c8b1cda0e540b1844b05b10d36813906f20d6173472542d997d607c406741f780260c5c6458e6d072a07dc0b182d90da609ac2df8e4085b3004c0fb869d22ae1a4a0fbd39305060c5c00987cf160a39b41ca81f70e4e1cb41ab83ed16e507de9c9831700261a741408c8b1cda0e5434986d303ee05bc2df80cf079a03bc557894883ef004c3e78395272639b418b8283160a2dcca8c41a38026427c563863700264e4c3478e6d0ca20c5c64581f7038e004c713909f07ce4e4c34781a30d3a118422d8a7710461c44661812908b61184736856916e627841e286490aaa24c4383820390f62a4a0fbc6050991068e0098e270c0a4e4c1408283062e322c84f8e6d072a0f241e58301037606341358a33283608ec229834c8027004c4f0875f0e7a3402095c12b17f501563b086ba802728449c98281062e322c84f8e6d072a004c3af877126a62c9c3718c5500aa2d141e64055902603c423f4013a7260a0418b8c8b213e39b41ca8055164e004c067412b94ea32346b68c8080ab4e4c7db86890e822844140909f017602dc9c987f1062e322c73683950eee1cfc39e823500aa05cc16c85c503ee04843e583cd1026080a02ac1671c8207c440980f1034604ac441805485b31cf411a873f016e0cfc16c8ee71dca3b6474c877b09d90b6639e873f20aa0b643208e9e85b32e1416c474188a21d04394875f94224b0a3a0ce6d02de1d7c18b860b14224e4c1408c8b072a15cc39c877126a63e945a283cd10261d0423f4b458ee22d74557847e94231dcc1f687730ace0e54736909f164e1dcc18b8c8b02e643d400d803114221d841444b278b0e560a53acc5b191a339a4c9cbc517a922fe4a48993069d0ffe01683ff09b91b961b5819e8b27164c7068b271939176e3028d5b0e7a04f413e8d71027e22fc31a8b43220e435c53a85db0dca43d450845938b262e7c5938df9166f1cec19847898aa21e22597c53915992c9e69583811b722e7a592c74f057e39c439d86ad0bbe201e28686c48bbf0e6c58e86ad0f1e39c4497880701720b5c1e682af24ca177a497c92f163b36e427e43ab875612f2109c69d04fa0bf4405809504260c7453a4b1b87022e8258ac231045e00d241ac83500c90e3606d806a83b31a941c640e181c20a4c94a81d905d913de07e925b0f35089611284f71a26088c65043e987f6105c1f44b13a9924cac3864a158b1e285254dc39b054613f2308c72b06e912f639e813d0c0a190c13e8d5b0c2218d45a182dd21ae176c54d90f509791e262d287889557146c29191308a3f147c28c913089df156427790ac8a072324463887d21ee140a06bc0d7119508161028aaa8ab3121c46d441d883a1562587c03f00ca41b406d90369613116ca75430b81920c2a4d3c9a717850c2e05b830a951f36fc80a48b191622a3a492c5b3019224923e5c01b0f952496076830a90a724940b98d168edb214c0ed81d91b2109363aa876c824b093409289a918f9230646083ce892b422c24a9092960f2abc1594b05a88e2de41b746db994a00d411886da95f716548c19178959b25348c09178916f1d8445b44df88a218da04dc09b0036012c36d431b8636137a55cc05300690c163028304945b187c31080530d150ff61fe840513510d361a6875f196913062608a2c954b142c9754a2d954a089c55c48b78636332a374c317075628b234acdc506f235921d5c31707564e8a264c6a70d2a09ac14086e90d251306114952483e703c406784c1060d023e26486a7011e07ca112c6170449210e421822c89bf137c45b42518d5e25b41d887d307de09421d9c3b307dd2b0e00c89289517032406586f88ddb1b4437682b90f1a07341f746bb872a20520bdc17b02261d8c30b820702d3182c0b4456d9efe0dfc35d401398aa004a227c44f00690fce350858f2ae615b20cdc26302260fcc0fa8763033605ea1f9c1130042185c54582630b1e044c3b183f3198629741b08555131e3c0a334c58f0d424edc24243f38cd219843b1861707e63dfa55dc46d03ad25a611d89688643163c3579453276e447c395839b064207747388c850f1d23fe019879a85470a8c47f456d88a216f20cdc6a122ae066c55d8399158602ec2b64ac38732066c350833304d6438255dc58f14ba1cac52a83710602058c3509157033609ac8708bea8ddf1bbc78c40338066566a278c12306650d7e13e812284c7098c1af84f084c70d7c08982630c9e0d7c29b4a9b84fa15e21afc1130042185c1af8a8b993a0bf41398daf097e131c36a833304fa1b02178c76305e12a061b0820a8a073e04281948a827b114409f89010e66))))) (q (q (q (ReplayFast.packedGroup 6 0x18e84082df009e003c8478ee901ce40c434286cd04da018c2cc905b1f8a0a7c104421d801e423c849848b01e23dbc07382ed2062003c847804f01a208740ab848f8b320eee28a909085db013c007908f04570344259421d90ca21843d9803700020192078c00f211e424c245804f01a201bc10e8ff9036e03c210ec06f001e423c849848b009e034405d80b9016608748188f8500720a5484683e1045623c4084901d210e533401c9083009e0344059888d05da20343d887bd09250bb60828ee926821d8428a851d21221e6c0aa8fc4852b00e4841806f001e423c245804f01a220b4259828d10c242044788109203a0dac843422b809e003c84780d1258908768498121835a01bc007908f0916013c06880f1912a4b1206bc1212119013e0078439211d003e07880eb21063dbc06b800f04de225a007c04f212a03bc81880eb1ede03c484180b31dd2003c21d9091043a3f14102822b086a4222115c4fb22260f6402886390c6624ac28482ec840b10ac845400f8f621ef40758f6f007203bc81880f12106034400781ab034e421c249901c82771484845400f8f6a1fec3d887bd0f5e1f9c06b80ef206203ac7b780f1210603440078fc50302078c04383b92102421c1b592b1203904860ba8179203a03fc7fd400f81e2420c0758f6f009e425406b87b10f7a003c081c9cb00860a1c146905b01c31e14840400fa11a429c845804f212a3ba400780310202040c812400f801e42443da87fb01ae03bc81880eb1ede03c484180b704de03842e38799256a40740ba933d02e5038607790912062081461885210b96424a007c0ef20621714090800f211a04ec070400f81e2420c0758f6f01de40c4027909501ae171410e8fc5024214547fc87b10ffe1ef43d787d9007202ec0598ee907c2284c89c850926721a1409c8101001e1e6c82d9295052608aa09dc0ef2062171406880f1210603ac7b780d70f6a1fec3d7813b05760adc8439081052a078c0bc836b20390a56078908301de0eec818421d8f621ef414a8d588243422c3da87fb0f5e1f6406b804f212a03bc81880f121060344090848f092a42342f085111ff21e4c09c901d01ea426ca96878b02ea4a0c84341218f5e212c97b89050a56422206bc0eb1ede00e403780ef206203c484180b701663ba40ab859902a613248488fc501fa1454288908b092a424c0d6849702421ebc3d9884b0c8a035c97b840d210e420484483d1154a08740288034892f03bc8188157212216640a98fc503a7145407e81a3940a5212090c0d104de019a027c0eb1ede00e407780d103a613b4848804f2126068ca42812100ca0b9e28885988243068c8458497009e424c0789083057a03ac7b7806f01de40c406887af024222540d3901c834713b4848804f01c31434849404f89da42440e980f121060af435880eb1ede00e403780ef2062034424c81ad297a488c44a91e30f661ef43fa81a3290a147c8ce804f1f8a06046ac82e703c5013e0779031035a03ac7b7806f093203440789083057a13b484881d3211252f43d986b123c6068ca42851f01c202cc774804f0a2a3fe4284851314a244c407a8035269e0a1c8cb451f81de14542cc41a3901a166428a81a3211513b60e9908901e2420c15e80eb1ede00e403780ef2062034421982470f5e13b48498499035a2252276c0d101d63dbc077903103a6422401c8433048e1ec43de8121203a05e404141218f621ef43d780f1210603ac7b7803900de03bc81880d1024219148438493810a0a341a7c36b2101048605b80b90166125c249908b211a39e42b78121069e203c50942ed8e461e6a0e9c0f121060af40758f6f007201bc077903101a23ba4276908b092e147c8488429048e1ebc3d887b70c8a22543de881d210e06b40d381a9212640747fc85db20b64a5414981d3111a0bb22edc10501664c5c3b0834515562f2a070c06f112a205c91187bd0072420c446905b01c2467228fc0ef2062147c2e2c1ad0352424c2b4c5111ff1147e276908b092e03c484182bd01d63dbc01c806f01de40c406880b7297a1ecc28f919d00c616642648fc50286281228fc0f104de420a276c0f121060af40758f6f007201bc077903101a202ec0598ee907b244e4276850d0a2a14248498ff90b3212640d6919d14a2223407a9131157113b605d83d9227203c484182bd01d63dbc01c806f01de40c4774909102ae13b42908ff90a3e124c295c4592119147e0d483d901a202cc8ce8a51111a03d428f8ab889db03bc818909102ae03c484182bd01d63dbc03780d1016e424c2e58499035a46e4627817502f2155c295901c899340c42cc815323663f1222dc8610fea03742e781e905d6433a22ac3ef1291114e0b589c4888b0fcc00a443f91f214c208acb31180a0454556410f888a10fc49d928f021d112e0a589ce86ab26a41aa435f9b72176a096c6951aca355c096839b0896114c3548a7104e636bc250833306be21ca096c44b08a604b454044539cd231843388e0282e305c422a43ed83b62cba144caaf0fc104b66b28c61025a39a41c08bd70cca36e472f412d872a1bec6b2812d27420fb2096cd6507da0e549c98e69288e01541e28e6d0ec20a246308d6508a61aa461a8e2b209204b49fe8f98825b0acc073812d2096285a229c2210446089c6768e5f27421f8488580e72095) (q (ReplayFast.packedGroup 6 0x3f140579031067a155c2b790ad211902be2e792b50ab205d4a96908c800300dc8448003001e423c057908b0912035c0838511262e42441a2841f210e00047b740d7806e4224007908f015e422c207884d0f7a00fc1e9834b017602dc05c8599155e0ba47b740af8a1a14840a84037801e423c01b80af015a1224243908b211a143429090911ff2054400187350e621cdc027800f211e034405d80b7017202cc77480d720622abc57a8f6f21061a1401c87031226279407d828d203a0396884908081af003c84785cf007a1ebc3da87d90ff622ec3c992b501ea0e4480e403d809e20341c68f6f01d21a1201bc003001e423c01b803d21221434288908b1ff2035c6b3913501c9035e001814b1f8a0404502403d806e000c299803d02ae05440aa9031068a4acc7e2403d806e000c06b803d1ff1035e007908f01ae40c42e780d10352073c09dc0e50005035e001804f017602dc05c8aaf1ede20343d787d901ae3fe4072c79306d2407206bc003007b0d140839316806f000c05d80b90166421c0008f6f006e40c457a9083057600f40d881b5203a3fe418b9340807b00e4841806f009e03441379250806f421c0d580011ede01bc001804f001e423c0688039007a42442e78157048e1ebc3da88950ff60b043cc836d20390006027800f211e034407480e7210640c41dc81ab007a42443ce8037000204ea01ec50d05be422a01bc5cf02ae47d41234003801e423c06b8f6f01ca422400184870579000e06b8f6f046e42440739031001e423c2e7804f01a2000c97182468007039484480d71ede039c8188037001e423c0598ee9000600ec01e8fc520b608ac845824f1ff2148c28d84f68457035c7b780e7206203a411b9091006e013c06885211ff21a140d489128277055c0d5864508b5039611b909101ae3dbc073903102ae003c84785cf01d2420c01b804f052a2c3c3da87b90ff621ac072909505da02b441783b70772421c3c590e30b2d035e11b9091006e003c847822b2112035c0a8841f0275035e1159089016602ec01b80b901ae40c457a9083046e4244027800f211e20344e587af0f720a1c149828d108221ac82d908124864e5484a86750d1e3da4846422b816602ec01b80b901ae40c457a9083046e4244027800f211e0b8440689cb0f720a1c149828d10d6416c8409243272a4254347822b067f121c84642e1816602ec01b80b901ae40c457a82372122003c8478ee902a205547e280fd0a46148428d925b0f360f1c84542a59dd21dda06bc039046e424401b804f001e423c2e782470f621ee43de886b009e003c84780d1016e547404184b31f8a121c06b426d867e407211bc2a51ede003c847826d2116122401b80bb017202cc170903115ea08da174c0b3017602e457a9083001e423c06888b305d2107443291e3081d0f1e841905b0432485c02142e1801e0b7c84742a5806e013c07480e721060b9c366800f211e09b48458489009e03443d787b910d60a9425a42df8a22093c7fc42a5909600dc13680e705ce0a54844903101d2420c007908f2116122402786fb0e024254152908725c2189c92e82bd88ca4232152c385077219141e389f2852b422c02780d1007e01943d7800f211e212c207426d8a1a00da11ec02502f500de007908f017602dc05c9093091600dc2e69031155e03b47b78237a10608ae027800f211e034411e820880c7424c031908d016e02e405d800f211e17348188aaf1ede01bc07690830916013c115828705260a3482d90810f0a4e5484a8675057a1c0434091df0b364b44434422b816e02e405d800f211e17348188aaf1ede03b4841804f11661efc090c7b30411018e007908f0b9a40c40769083016e02e405d8aaf1ede122c02783d700c622cc76787be80c7003c847804f01a202e41438293051a416c84093950cea110c42d88410f66218440482e9096900de007908f2126122c0278063211600dc7b7822b206203b4841803901c2423414a882d05c25332070c03901da420c090800f211e122c02780d109665334431888d0f7a22cc143828d01c108ae007908f0916013c0688819043b00e40e8804f001e423c8f187b3101a091c2cc815321223f1407e840f042f28148444121a12a087484180ed2062013c007908f024208dc46b886510c208ac44286c3042d08de007908f0916013c06886b9103208ae02791e31d1904860909030843b01bc007908f0916013c06882bd01ca218c43087bd021223c4843901d0072124a01bc0632116424c027800f211e03a40739083206200dc8468075043a425415e870111bd08760749083001e423c849804f04560874844422b891600fc13794cc843b423403a80e7206206b40749083001e423c02780bb0172087484082b70f4a237c31386fb11b21bcc974801e843b013484680e9001e423c05c821d04320a7c9ca8637046d0866446821920b508761eb800f211e122c0278ffc806f00dc3dc886b043900de007908f0916013c068803709650876027800f211e122c115403781ce40c4007908f0916013c432886123c608749c38036843b03a484182b721020af484a800f04da423a031d09300c60872136c09108ca1e14844888d0549018e007908f0916013c17688650f66018c84180e901da3dbc8188039101a091c2474063809e0aec15b908700c63dbc104c26f1011) (ReplayFast.packedGroup 6 0x21402c908706aa06e41608053112a0a449fd40858ec202141b58814810b000c81881a10b12425c40a4077800640c40de800100aa07e2033c03900a212bc1ed83d9211a422c44f90dd2279018e01b9089116e00f400190311dd2008402f83fb1105017e028805906a900f60019031007a42440a8843702aa3f1495986850ede009461d404f8d1a0f64846907b2115010e03e908b1dd21e6c1e3403d895e013c7fc803d0a2a227a01ec03d02ea3dbc01c90830086416c4469295242e3a52021c03d02ea3dbc01b90890072420c06c805304121ec43de808700860202027c03d02ea3dbc01b90890072420c06c814b1f8a014434284391d2a1ec43de9295010e020482d8043a1020a1c912403da1061c0c00090831ede0364257800320621a1421c82090b261ee4389886b007a4a8c849848b096900f601081510ede06f461d826b022500de2188f6f000640c47748037007a01647ef403d800640c400780d900de3ba402c9087007a0a1c99d87c50f7a21ac46d84b50b8e1bec492804324e606940de92231ff20544160814b053a3f1427c87768087000c818828726761eec843800f1dd207ac17a804305820b2414e90950eee4e645aa84a7031a3f14849908d252e4072021d08701b201bc44a81b503623fe480e810526820c5c306403d800640c47748059210e003c06c806f000200f40ba8c210f761f1443584b50df60c1c15a82cb112a06d40d88ff9203a4e349a0403d800640c47748059210e003c06c806f00022e2401e886310c221ac42c87bd1842010c0278307056a0b2c16888950212420484a81b50362424c33c8ff9203a239c846404f83de003c06c806f1dd216fc02790950592225408481b50362424c7fc901d0b4e2dca027cb550a0e17a472c4043800640c47748059210e01bc9398fd9034a06f42c3901d0fa205440be82c91f8a425427c8506807b236c25a85c70df6215a01bd0831ede00dc3df885b10ca22cc0218833050e0a3482d90952102083c3c282d7050a423433a8f68806f048484140358a2a422a007c48d091642545aa9092800707440ab85992122145400181d10b3200d4474803503a2055c84882e7092a422c00181531f8a166407e80db1dd213243b0850b1386003c7b7807700922eac5029089290a00fc97b88550f72019c47f874c801f407424a908b212606b406d8179007203f40388001140a074c84492f7069a21348f1800f211900d60e8815721220b9c24a8003212606b40a98fc50b3203f406d800100f2070c9a0860d006e3dbc037803502ea076c5b9836b0aae4204627859f0586221c84a8867256e423c44f84b2806f01e402f9347047100d68458039006a42340e98faa806b01bc0e180fd000228140e9908925ee21348f1800f8f7a479c61082b517c6423a001c31700063dbc0e8815721220b9c84981ad02a63f142cc80fd01b6132490d93410a2a032480e908b092a05e40d18217203a421c01c806f212600041a692f7211a21348f187bd1dbe479c040908105760b241439083212a2484183400383a2055c84882e7212606b40a98fc50b3203f406d8049010a07240e1901d0a2a450424a908b00e2421c06580c9009201dc39a873700023ba40ba8199001e086c01a83d1000610348f191e705760b2484190950536141c983828513ae13cc998868f0aaa0fa437b400fa11642048de8edf0022478c2068003913e11bca424001816602dc0018731006e40c40318f6f007a05d4000815309923f1402481248003018c7b780e92106000484980372062003c847804f01a202e40579080817306b42e6848b00e60adc41b88cb11be1fec3d981e905d60e32057c0631ede03a48418001212600dc81881ad001e423c2e6848b00061cd4398873701a23ba48848367203a421c03883b91cad00f60318f6f01d2420c0009093006e40c4007908f0b9a122c027803d0ffa21ac7494085862e132201ec0631ede00f407490830002424c01b9031035a003c84785cd0006034405b81e703ca0ee484383450991018e0009093006e40c4007908f0b9a122c02780d10966218c3de940500c63f1401b903101ae02dc0ba817904d9018e007908f0002424c01b90310b9a122c02780d10082060418a8082806f000484980bb016e02e455780ed1ede420c0708fc500c61fac0428037203a06cc0be80f902b9021603187bf016e02e405d8aaf1ede00e4068808480c703847e280b7017202ec5578f6f0002424c02791e30f6620340a581551ff2424428a908b00c6241405740e181da035c0009093067a40740d98685000602dc05c80bb155e3dbc037803901da420c007908f0002424c245804f0c560aec15b908706ce420206bc00100061cdc2ba800f211e0004849848b000602dc1b4908706da0c5c0dc908101ae3dbc07480e7210640c441b85cd07721fec264882e81af000c1b4908706da0b048408001212606e4007908f0916034406b908301da40c42e680f11dbe087484540d780060db48408369210e0b04000909303720a34007908f0002424c24580d100721f72057c0e1211900f6007908f0002424c07390310b9a03447fc85990a5e1fe43d9803c806f000c39a87310e6e3ba414680e48003000c007908f006e4224000906d0f5e1ed43dc884b0fb221043fd886b081e422c286852121223fe409d8793210e407483981b50216))) (q (ReplayFast.packedGroup 6 0x423c2f69031035a07943fc87b303a62032034c175008a000c219805e80cf1f9c9fb4063a0621fdc297405f901a034c98c4059856a033a02bc00300d22034342874d23d63dba02ac0e3000600e498d4051a6ba1e4a027c74d08ee028a003c8fd000d012684480032471001e02480070aa9012684880070ede263a021c46f1edd001e0018007211e0154848843715e6010c845804f07b213d4003908f00aa42440248ff9086e000c0008ee90b9e17248189093095207045b0913900a240743c991350f6a20347b7819303f50146028807901fe2c32027c007211e015484880491ff210dc27280032112353c83687af0fb2013c2e78076809f000c83687b510f21522024c0552122001c847843700aa4244003908f0086422c29090930b920162021c0552122001c84784e500060004774840b0846134c03380fd00c6173c2e490312126070402492b30a463dbc48181fb00ae00e401b81752112013c846805f0085019e0338007211e3fe40018d67049e44d403bd0310f260cf480e406780aa4244003908f084612242058003000224fc0338ff90a5216ec2db80cf056a072c81880df109e34240da901d210e06241cb8ec680cf01546a78051127e4244003908f0002018c2e785c92062424c0e08049256616dc7b7820100ce033c1ce835480c701548488007211e108c02cc00315e5015e207804510850156003908f09f6422421884e500062bcc01f906d0f5e1ec43ec8845045a0fd41fc908b0022185c00f850d15fe1454849859b02723fe201ec5d70f6100de2148030800f001c7f0846d266900c6853880c800f139400184fb211200fc00380312116521411688490f7220340328f6f01ba4cdc8414031893a00f2003d089206210d406d803f000601943d787b10fb2211411683f52116004428a88bb1ff1000e00080032062001c8478037212205440aa81bd1f8a4acc3b08031040246344c784d30cce00f66618b648063000c8188007211e00dc0a8909102aa3f14959800101fa22e4774911700aa05d401e85e5212640740188f6f0072034c4419089069a2c24846405588da224201ec055016900de00190310002001c84785ed006e07ec77481bd1ff2052c7e284f9260a239201bc0032062001c84785ed00623dbc01c80d3000205d401b84cb093a126c250908b211a425404183d70f7e478c1324037800640c4003908f0bda00dc21a842b2112422c28a858f0d4e3fe40a58fc509f64b5c2aa403782ea001c84780311ede00e40698ee90b1e020c3df87b304124c348414031800e423c2398003206200c40cb82a48063001c84780032062000401881fb0bda42440a8815500923f12018c007211e11bc8448003206206940dd81c1037e06f480e9093210e3fe4038814b1f8a4cdc841845f01ba0aec84683d509221f241c94007806200dc00190310002545c01b8007000640c40df81bd00c63fe40fe814b07924cdc7e24031806e00c48458489000e12bc00190310002015c2e3806303f200f444f809f00b2000401b80032062015c03181f9007a027c05583b71dd2001c018908b050e1ddc15482a72106223472d821880c7000c81881bd1ff200dc0a8814b1f8a1534094403d80ae171c01b80312116122400384af000640c444f80df007a01666e0804d0966422443283d3100500f6774800701be0edc018908b09120aa43bb905b05420a9c01e4057800640c4000803703f606f47fc80071dd2052c7e2911f238d00de018908b0912001c2578003206205d40c9818b032e3f1480e80f9113e037c0a581551ff242440de803700b2015c84483d30a22424c0319087081a01c442691e30fd2479c469815f056a42542ad8aaf094e4232031c03b212e1a141a540598366144484940579dd24b6201ed083111a38848404037800e000c81881971dd21ddc01b8477211100de00380032062062c80e81931f8a055484885e32126171c01b908d0ab613ba01bc0032062001c0cb8ee914d100c600384af000640c47748031006e3f148e386af007a01260249228807b054454c91c70092064c95092a8806f052c0aa83bb1ff100c600380299dd24c9a003cee9006e42240148ff9000e032c0a8814b1f8a13ec01883d9111244e420d86030e462812018cf6f000640c400381bb203a070484980291ff200dc844815102963f1427d80fb037e421c01e80bd001e03640378ee9006204a40ba819503d646f428380572101001e014800702a100c684a86290dfa0592003c037211200f40148ff91ede000c81880011dd2052c7e2805100b200c40fc85b3016a05d42f1901d212603ec003908d07b62c82018cee9000640c401b9089007a00a47fc814b1f8a016427d8051006213cc0974031807a000c81880291ff23ba4000814b1f8a016484381b51ede03640fd817503124e6480e80fb0062424c2458007237a42348408689053a0052018c0d900de0004286908b091246f48408017212a0b248e494048053000c81881bd00c646cc7e280290a2a055484840299ede000c81881bd00c646cc7e28041268240740be803d095e422c014908d113e41ea014c003206206f49a081470062006c0008b21037a051c01482cf07862b04066875912d1018e7b78037211200f4031807702ea3f1402080d900de12bc00190311dd2055484885150a22422c44f9093092a41ec846807d07b6) (q (ReplayFast.packedGroup 6 0x1c7e2803f1ede54743de803c807f3ba423992be807b00f4008908d007212440d6807501b6488a01ec0a1000e3f1401e9089008e00448468003007e3fe40218515211652140424043a11200e40038fc5000642442e584e908662bcc2828aee807f001c7e28149226a1ed40508049007b00e40038fc5000600f401f8ff901ee05243ed91d123561fe402180a10ef214bc84885c70076047c27288fd0aa9010e01c803f1ff2001c7e280f70022423424881ad00ea000c804403f807a00448468039092206b403a80031dd200fc80e807903860144848804f0aae2dcc02183e50b8e1b2a028c0db0022423401c8491035a01d400180010b96021c02c83e4809f1454845803f203a013c008908d01b600e424881ad00ea488c42c881a809f070c021c07900020ad406784a1212a0b24161834f210d00d621d842b006a424201fc0db000e3f1401d803d0022423401c8491035a01d4001855b122e1fbc3f687e70f8202c43fa82b503c60edc17190831722013c14380811edd00f60038fc50302010a01cc0512122004484680071f8a00e4844804709d20f54219803d007d00e602890910876001c7e2803908de3dbc0c08066807301448488011211a001c7e28003211e017c07185cf1ede00ec01b8437048e42243dc886b0071014684980510a1a0812028c0512125017e0038fc50302017a028c50d2116004484680071f8a14444828ff9226e0522008c01100d1003e064908f01be00040289087036a01ac0078b011dbe4202035d08f0006420c3428703198e2ad2028d08f00060b7456090950e261a1437e8ab4802301fc008908900a2000c069806b0a1a424c6f3805480d700448448051000e3f14001908b290a20d43d7884b0fb24bdc05684950f2e15a2008c05108ca00447b7405180a201a67b7846908ce0a92028d091000e3f14001807f00a240c40c080a300be424c034901d08b24224274806b1ff203dca89406b8ade01da034c0512062001c7e2818100be01ac3ea806880a3000c8488051211610a440687b510f21ec442287af1096001c7e280ab08b2422427483d32516152c32783f680a310f404f90930382000411d84a5212201f400383e100a240742b78e79015e017c0ba90f502e6006c08582811136043a057ce79038201f42f2909b0dce0e9436c405181a6001c7e2817d0782019c02890888157001c7e2818500bd028e0038fc50082424400180d5035a06042e592f0813f034c8469091013e423c2e484370916000c0038fc500764b8c032409f9dd22c22043c0071f8a00ec001849b093a42348458429010b429c032405f810a000c0038fc50082423c848843700bd021684780d9000e3f140208003280a017c3df889f23a2143402a909280cf001c7e280410006017a02ac0071f8a000c28a90df1ff100460038fc500060044028850d0a2a424c7fc81b70f2e44d43da880c8023021406c8067211612240038fc50082000c6b380650fda1ebc3dc884b10d6103400880871ff2144484980552062027c80e81b302fa057202ac0071f8a060402a409fa116019c06c8003000e3f1402080650f7221ac24487af1096103400880871ff2070c288909300de01f4000809f094e033c06182b50212421a04fd08b0912000c0038fc50082036403287af109618a420940878006359c89a848900fa001c7e28001049e41cc2ee9031210e424c11d89c7059e4254942908280cf12bc44f4051810e424c02884a308b211948478f6f01b2122c04180671ff1020e03780071f8a000c00080f7036e473c3cb82b50fb624ec3de951d206101460038fc50076000c80e845908ca423c0338f6f01b23fe40be80510105021e2869091086e021622c908e80ef40ac5b94069800e3f140bb80f900064244969806880d7001c7e287eb256101a622c908880c7156ca6040458042000425c8e930dfa420c1209094806f41b49228558800f011401b8007112204a201fc03f048d01160318045006e001c034908f28f239d427a84c31f622202034c0691ede018c0018045212210dc40687b910d61ed43fd87b10f7a034c01b80070b8e12cc245848d090e424c84a908d2a5a01f4081901d21061e64007903080d301148488037000611bc84780df086e01a443287b31d5601ac82d91eb0d09018e00180f501fa03fc7fc901d035e018c7b781390fc621ac034c46f211e011484880070b8e037c21b803880c703f47fc80ff203a06bc07a80452122000c09c91350f6a10ec4064045800e15340948037800e171c0018175006e3dbc0c9818f206240740d380452112018c84780e303ca1fe43d9906c80c7011484480371ede064c818818f203a069c00381750b8e000c774803f01b607943fc87b300ca10cc2f39090808b00dc7b780071dd211dc0eb403988ca0cfc2594037800e05d401b90310072423c0318054807300dc81880452112001c7748039212211b4877403982ea00e40698ee908da020c88a87c121261fec47540638b1217dca4b850d113d00de01c8045211205d40038003031240740318ff9192a00dc02f8067a11e10dc1dd889e806f034c2e380030bca17b422c90932122423401b88ad0ab6422c15a890b093a29b2031c0670072034c3dd8082808b034c0038069212201dc7fc804502ea171c001931d211e17b4031407780d2424400381750b8e000c2889093263a) (ReplayFast.packedGroup 6 0x1aac02490f115ca00445708d430d6a1aac024873b15aa2a340428ad909620df456889e10eee2b3c2c0874b15ae2bec0c1832c810b1aac450404995c600440428ae080232b940518ad50d4e00c456d8ba915b2027c569801115c6021c3a187650c0a012456b80a1060900460188adb17522b5400888fd05a618143ef93f502b2027c5d48ad90e7a23ec055822f07122fc41ad40ab8fbe0fac31b84df087a326c56b40a385de2b8c33f852d15b5028657180a11a861b3c32d8adc814319d404340119a8600dc5728011014200c456d40a19a86028c0508ad681472b6429a8ad30b2a1a9c0188adb14ee056456e8b131b62217cad940118ea600c456d876b11862b5439e803715ca027c56c86a711f60fac0518ad70b2a484c436886f21ee223c6d885d115ba12bc301939116d629ac358877d0f061d2c1c28acf13c223dc1fe8011184605841bb40a380622b6c050c5811c4d027e5698533013e230c571409f8cfe150456d8ba915b102463318ad2810f044c57140858cda2b4a041c4070e1d0206550838115c501fe615862080ef2b2c1bf8ae280cf2e443864027804e465c9954027a656444c1f1862280371cf453e40178b02389c2c086a7002e019c00d844d004e1e1c4a3406b98da2ffc5f482291835018e5c28c5d19d2088c6af401b80361a9c2c08062803b04ac76b401b8b021a9c2b0801a800f1304003401b802e01ac26384bf00360ccc1b7401b802e019c353801b003a292a035c6a70b0211fc00b801b00ce007421680e90e2901a63bb872b06dd019e353858108a2120429282ff06064c5434b817102de1ccc36a826b07de15cc04588be80c7006449f8928803b05ac3088d04802f330c2c086a7002e114400d80630eee1cac68b827f004e322419484491b5a11343958c890e56345c00e827f00f60fbc20488a91b82292c5ce8a3c80c715bc01340178d4e16043bb86a70b021ca420a857300c6252425f84c71602005c38740659d32404c77140638e5216042b9841500c612fc2638b01002e39ea031c7290b7a4da400d836b0b021a9c21680e901ce235200dc6a70b02019400d84251c4e1ddc35e827500c60acc156809104f2005c1f7871080c7006c35385810eee1ca42de8e270d7a04f421280651b5a018c13c829f08a9018e13a872b0d7a1a9c157836f0122271c38884bf066600be0898c4a8037019435385810ade112400d87770e5609d4644837106ea2bc404884c700c5006e032844d089215bc03e86a7005e006c18f863f19120dd45788abd01220acc2c08e27299d01962c08577027a009c2c086a70d0d018e35382af056622a413d89bc80bf1b94157405988e6067a02bc39b1639015633a811280a309e41cb8372809f16049564049899e140a023c02503350116009819a808748943f2403b806e2b82018c03115a500de47d80370076010c36b8add154e197c569404387621a9c38883b3297d00fe3858ad0807700fc01d8ae2807f00dc353871529c2131c47d84bb06b500e61218000806f00dc01d803915c500ee353817b02262b6c5a4893708b21f7a01cc45d11f62d4a01bc8fb006e0c04511403795a21c2c23d857a806b2b4c55388fb006a2b6c5b8867115c100d63318ae10dae36bc8b9839b0af62b42018c66b154d00a626785f0801f34cc007873b1bde32fc1c09133174d0046301822f11ee28b419c8b14801f00a470d8e1f001e066c00840299bde32fc69983631d3500463d18da0801f009470f400d8b06114a003cac515b6088c55840038ada346a000c001211210d40069093000242240038fc5007600c4014903100063ba40078055226a1ed4836880d211e3dbc239926500ad003e0009089000e3f140019091233613a4577400d8002422401880071f8a000c28685192122140427490ae800300c4008908d000e3f14007908f093a444c01a8ff908de3dbc0698001087642442869093092206dc02a80830fb640743f480628003001c7e280f7004200440018001101a1ebc3ec81390f2641cc0db901d210e424c4e3891b00721a140068c36806b00c4889849d00420f640038fc5007600a48188011211a01d40018001037a148428a8035251e424c3b782b5092200dc84381b9007e04c4841868501ba467201fd087212600c489c90950f521e543bd860b0226384201bc031093a008401490310022000495b8b0315821ea4a4186850c1630da007c0071f8a00ec0188029206200448468003090e037c21c80650f7221ac0078ff9037a148428a804521261724848400f800610e40038fc50076037c03287af0fb21ecc257802100620f64014903100021e5c3c981b7203a424c2548b61001e24ea018c03f1dd200c4a829484806300fc01b8011211a422c014903100063ba40188f6f08e6499201fc89f211e037c008908d2116241442a87b9000e3f140018ade806f422c008908d000e3f140018037211e227c01d80df010900de01b8029206200fc2f685e50bd6424c0218011211a001c7e28003268227e499e901d0ab608fa021c029206200fc00385ed049a17ac7e289f9004a222a01fc029206200dc0de800103f500f65e481728073000403c89c700220daca4140379ff2422c008908d000e3f14001803b040a24144288855226a1ee45038796805300f402f8f6f006e00a48444037807a00e484785cd002242340018036807b)))) (q (q (ReplayFast.packedGroup 6 0x1604520405f80e201d402f4069850e540c0368a5f07362a6c13e84fd06e606440344143919204c4039804b0336231c87b806d0286278c52f8a670e8e09f40a58149070a026415141498efe55a40a4414b92960e044e441498d623fc40c341438262232403986fb00da050c01b8d42828704c4464807306c6544437d806d006d01ce025819b114601d40398f7b0d0641fc9dc871d030e1ac49be8a6713be1ab439e887d00e201d42b18a4d070253bc4ad41318096066c46488a300ea01cc0a18f7b20fe4ee40c386b102624df453341318292262c6dc813082930e0c1bf8db91259050e0a18775133d050e025819b0286266c464887d00e201d426f899926ea36cc4ca414386fe258409dc66f0095045e4dc9375137d0306012804a811b012c046823d13ed02360608db91265017e9ba839f1455012e02f804b011a24cc060c381135d023602f83790181017e02f808d13b103e64189132811b012c02f837913f5017e02f8a8480b70dec4ae404b8096016c02f804b00b6230c299808d01f20a5c008892d25ae045c2be93d9137d03e6461853301f104c61c0892681f31cec4558a2901f223b4510890881f304649ec838112810236025805b1186154c4a789b880bf22ac3d3405b80b604c44ab405b809601b407c814300b629e40f687270c261a8c13e84f080b7050c07c8385009616240fa807500e60e6c1cc8395072e2a1c4f6874b2ade29fca8086a905fa1cac02f821f011a525c02d871081f32764025858903ea04ec9d0910b14fe26043328a628097012c07c8149123a012c07c8149148e27640a8814b1461054608c853927b1052e07c804b029227641cf813a829305240a581510702230c39d854f0d9624f20a8c8c30a9e26e20a5c8ab118614cc9ec814b0022045c878892c829701d4038937510fe21c4461853327b21cec9d3811b0d9623b20a4c73b137e22ac1c09105128103e60258a591472230c299854f0146003c487811927b1012e02588ab12c5024e07c80f68097012c53c813112ae160c2b28a8700e201d400a816b216e01442fa89ed0e96024c53f950108021cac7618c89094a00aa049c16b150e01c403a806f00e61bec35a956f070a026426883730fe23d72025c9d90262255c03684e102d60dfc4d2827d0126435c3e3804b1685050e4ec813b86fe2692098c38113b104be0f0894c824b0e7463c40c186fa24b203ec07b00fa02fc0608986824348ac159411f9896098c26d4115930600e44f7410f8ec2050c18d836b06ad043603e844e82171bfc4ba80348213222c7d6410791a2077a082cbdf076225b41f787d301da094453585bf11e5040e4618360820304a4486842f04ce3f1a07fcb5f0f5a347c07a8d20809b1024026825e81fb0e0445840fb81f637ac29c8dd28067056401940ad87022a5201ac035002100de1af8057015900d601b8afd006a2be407e80c306f201145744037802200d457c838113ae2a4a01ac03701fe00d42c980f71206196406d8af681ff00d42c980f70cca030a01ac0ff006a25aa01bc037157d03fe02a8afc81fb0dfc55f8363040503ee2a1853d001d03e608a811702322ca207bc0f7156200441bc838115522a2407c80f7166e2ac207cc047156d03de00883811b722a2202ccc110baa016463380f7004a307207bc05918ce0c9c0cd8c5918220e046dc8b3c80b313fc02c8a8481eb045c1f640f18c1e324a076c69d169103a67f78d6e81cf100c1e740e585ba25e2070c2fd048902de05b810c81bf004c19b40598b6225fc27f80591822037c62280e106c2038e0fa8395272639b4009899723fa3e1c13f816303e62862070c4ff00b2319c60880df188a07d464c819b1b66316202cc4ff156a03848c68059183903862a98c451822037e27580df18ce1cec1bf913317f1037e275883f0e8a31a4626874327ae2ad202cc32703ea162402c819d268225d490189a680b304440708c4500b2319c06f853f10ea45e43a28c4c80b304442c481f50aa217dc3c48699189a164496b84cf01a6016429e815b0bf903860fa873f11222aec50c40df919e319c29f84d881b7180c39e86ad194a01fc3ae84dd062e0ffa06cc3311b72030a06bc64b274d034e0698c0318821cec1bf913317d9035638b92251345034e61d8aeb0632300c012819b01860d8c48a40cd81860e046dc8b748187238c69280cd1bf6030c53740cd819a29246c98a0f0426044a068d4cf02e503366928a6f193a37ec061c73b1a4a0dfc8998cb081770a6438787cd0e29020e06683431916020a05cd10d1b7212f205ac4750fc102ce6d7827309420bf4a3286ad06c6131c0ac8db30db60e24094902f0e661cd445e816c8163090c10586f5000102be1c28a54805321bc43e8028815b0d8c1d540ab8e9e1ba2051cc091a4602860308010813f0d6ca3e409187361d5c3c785ab0dc216e41a4408782b21b6a042c1190bfe3fda024d4d104b900fe1c08aa080770dfc565403786fe004201ac381002100c61bc801180622b6c01f8011006e00d45698011007619b4571403795ba004401d80370caa2b8a01bc0110e9e00fc6dc873d006e0afc2ef89e6807f00c456d8db9007d004602480850a9e004457081c5010d021604285350122408c56d4091954e00443328ae0810b00445708085010f024456d408595a6012400888fb010a0d7c4eb89e6810b) (q (ReplayFast.packedGroup 6 0x37b41ee8e65126a1eac51b82c504860174004408380de009c0418087877e23f2041c8fd00de278401686a503fe0564461876700361b140628083019612fcad984052a7a2c849a090f50a61020e352806f13c2230c016815903fe006c362803d0e7a1ddc04387330c3e11ac0418ce2810f01bc46186a5005a009c39e81ff0ece1ce4304860501c1006e3528b130a12006a041c02d0e7a18dc2308a5c80df00b412c40698e7a180c45a40278d4a1c5471b846b1c6e01a4016803d0d4a1c54387862514ee187c3ef8bf7004e1ccc3968a8b2b6901a601689e10b1e292a019c02d0d4a07fc39e95072722180c2028233144e03c2016c73d2a0200b43028018805b381c00c8461027d006665280b30e7a00bc00c802d063e021a016c03319121cf40598ca5005e006435680db005a127c55e83430e1d00b6652873d016600bc019801901b632244db84ad16d5006603d8019005a02fc8b8806880673294356873d006645c418b8a2d0c0e180c041806f1629020e3568625080a1ab401991710e7a329418b8a2d0c06181c5d5806f962641c2019c0b3005e1ab401993911f661ccc39a872d0c0e2c4c21f4033805e01bc15580db011609e401982ab046202cc01786ad1686020c31a408b805e01bc15580db0d5a02ec118802f194a02cc39e803300d101be1188ca501661cf417b82990af21cdc39887351c0e01a41ec85310de217ba034c5790e6a1cc45cd8635017a0ed2017c6ad00be00bc39a872d191601a40458791075e01ba045cc8b0d5a017c644806e805f00bc08986ad00be2ea41d387d3011602a49188fdf00df2af403740a98042257a045c0c101660d6ca7087d30eb20e9c356805f194a095c03f8e070e7a1e44a4d812d022a022c55e8b9b14d6496c0758367055d00fe01f81c70b5100be060844701661174017408d811a3002053c361118102960668cfc813b030405540998e7a356c3454095813236ac04a817b1b4502668b6873b22662e0204acdb91701023638d8cfa811701a40678b570e1e0b3c3c7406780ce1c3a034c6dd04aa4ca201ec03d010201a201ecba9007a020688686d116da181404588c5142a0202045cdb507ce2804302910d0e7a1d642028283173502066da83e7221a2dc43688a010c0a1a945d4873d0eb20cd408284790f1a0b541f789ff16c21bb41ae836722d6233467f87770102146c230810a807b1d649988f6b0736159400a83ad0b8605cc727803c81031cf418740778cca034a004c0090ae101d6004864480e7089c06940719fce04b2037c6a7131901b6504949e80d32ea4479405f8dbe0bdc387405b81a239b2025c94503ee211a020c153035a0604559804106f6487a023ce13009638641bc80471b3d012e39d837f070232f48998ba4807f127c4e6403b97c22f7435a8be4806300c42c5873f0022447c01d4031802200fc03b8363163200c4591866315f900c60188aed009610f417e86a90b1e0264505934502423f52025c05b04e201dc585804b163e004407b808106c62c649bb8227114a2274aaa8afc80b701dc008805b06c600fa02dc077163200c4576801101ee0e04550939306c2016c3328b2280b71aa440582fd20160254157818b2295012e008803f009636e458c404b8022012c351803a8097185c025803115da004448f837f07022b2c550827d0246193413e82e480af208441390f71126337463b85d28097004401d80f700622bb413b8013025a2b9c1b080b080170d9409481fd020e0422004c04b004a01a433a804b0012198432a81870c1604c4a81805b135601fc06a800b00de2612005c0570016017c02d813100de237403493b50d62190c4ae405b8262002402580570016017c32a81870cc22374034899b0e2e143c5ed8a66801701bc4b2400980de2594037805f11ba01a402b806d070e4ed4358800900e2190c02d400980be232402b804b09b220f441580690cea027400580090152029405386c7115e20ec8e88805103e092c1978139029e3d9c1de40718096193c4bb406d809601bc03681870c9e196c4bb805700de01a41db80b913660dfc4ae406d80de0164034806f00da1a743cf898480df012c0378673143e012c02b805f00e219cc034865d030e182c46e93b506f61ac46b8899080e304ec03989e880df012c337806f00d2012c32e81870e2e26847f7406f80d2015c025865d030e1b843ab8763076e0d74305806d00e201bc15c8c91026611e41b5836715e20a0c7a78ebd0116137202fc08d073e01d443e805700be01a4036813c80eb015c08b805706f6262c03a807110fa4dd44cc806907020fcc493413186f6015a08bc37b132903065d48104811b015c1bd83791315017e1bc805e80d3044c02540578096044c046804b008a045c02b804b018205a40c3865d12ed015e08b8ba900ae2b1c0348073809600940394069809600940344117822e012c337866d01a5045e02c804b0ce6164a039c04b0cba044c0b4818680d3012c620896512e21d1c9cb4057811a2324451805700d201cc00b88c9114621f4025807100ea045c9c7804514824dd46618a2a822f01c403a8a3b26ea330c51240738096298402285d880d301a456380171986232443e807100ea017c1c08a83127901a64e989a107020d8c4a8405f80e201d408b40579192023402580c1033604c4039814300d2442c02b887d00be) (ReplayFast.packedGroup 6 0xd601a873b06ba1cf411a8ed7025608940358003061a018c1c38efa806b145c18540078e4a1cac39d8007059e0b3433b4007807209d45c8916b0e7a08d43b9873b06ca37cc7648225006a001a01cc73b0e7a220201ac14d02ae07847588f0312aa14442f9402b8e7a1cec103401f803e00ac01e88a0803f007c01e856b00cd007e0258327003e028c1bc805f1b21007e029801f006a34bc02b8044806b012c015803513c226c201ac051009601b401a803909ad00d6036806900ba012c015947d25720d6401a853302322f6457d8acd087a12bc09a876c80db01b451f802b2a7a014c06180770b2501b6025806d005501a6028804b005601a470b806d93c2342a034d4b9006a046429c837f195e2b340f085af0055017601a8053003e017470280511bbe374c0258d271bd600ac07d8119159a07844f08d9480a70144025805d0056014c6f58d271ba6377c01a80fb274e21bc1bf888f196602744f08e05025e3652029c02b257200f401594e30096541c4f080090eaa1cec02981ff0a8a0ff2029c0530c0601a412982330a8a28b2028c05102ea019e52280578072012a028c03d00561cec02894ef16bd0146025803906f201445bf404b8056230c0338751007a012c061860300fe1b1420b850900ae26d44bd40578056019c02580c3007a538ca83822107d6029401a88c30a66021401580670096030c564837f1406036c656404b80561cec06c806d0056230c2a780d300de089c299804b07960e0422b84ab17462e5c03b8a7b0b26005c17e8ded00ae2e52037c02b1186153c051802b007a1cec96b80d90c2e00d42c080fe80db01b4521806d00de02542c6803d25ae00aa037c06d1a1635d46c8804b1b3a019c03780c30c2a0c443a58073104a0202039c07d10fe01446c784cf2b4a1e8421e889900e6186c1f5867c81031d2c30a807d113a1f5c03984e714f501f62fc85fb1b2e0034287813f1b1e1ac421e8d4c80df01b468583630c2901b606983b7005645f4522836301861994a9e859280cf01744a9805d1af2012c033805d145e01746e98d270056230c2998e051bd61d2c01e873b29de377c2ca80350232035c9d3855d159a0e14436837f087a074487b8cb312024e8416c4067807a15ac033404b80ba012c4a9802b0096027a033c05d145d012e02e804b1a4e019c612404b8056007c004803d0d8a11f44be947d1022012a033c02b003e002459288c2809700ac461874f003e2b24069803d0e76541c40386031b72049c1ef83cb0095017e01589e11aed0176069802b0ca6030c00486590b25014601e89f1005500de03e8036809f0bf4461873b11e9012e1df8f98807b00ac39d86af01b2115a01cc9e1005700ac012803d1b7200e4015404586f2120a01ec04b005600f45228457136a0112025c02b007a0e0452284571272011602280130186006401b403d822600ae6968b1b005636e4440402b943600f45c583951cda0a2c0b1802b23fa0be417e85bf03e616b2015cb8b007a0e54145802b1bca37c40fb8a1d131e07549d08dd91c22074481e8acc807b34b44f586a9007a37642b58b1a807b00f400f8e11005637940258df10b2a034c4f5955905fa35f4188874b0186133c329812d04ee38242fd80af0f01012e01e955913d6130c4ce403d826e006605980b9003100ae69691911a5a2e2c354802b0b3a2c6a015cd2d0b4a16dc2dc85bb163605ac2c180510bea00aa01cc17b018500b605680108007044c001801b0ec6047c001801b005a443401b8a4a800700e401e804b00361d8c39080028097044c6dc871718ad00f6012811301f2006c0bd8113005a38e201cc039007a012c2c481130e2e442c62b404b928a05ec01c81130c5e006c71c403d94e6044a01cc01b1496251401c82630036136a01cc01b02261c5c12d80390036044c38b825b0ec60d740008089011900e61bc876306ba56a41c0853700722cb2019c015132500b636886430101006e178802d003602cc3ad83a1062e0774266892e805b1d64242801b0e7a012c90e401b807a00cc00d8015005a006c3b183610cd100f6190801a80670e6c3b1801b071600b64a2801b292a00b40f594f103e21aca016c02d003653c4a4a83a1197648dc01e8bb3038e3192016c1f70037159400d802d00660e6c27e8759075a1872026cb4d009900f61688a4e806700b413982fd1b5e1aa402f839b0d82527c0368b5c805b0094013c19b1375006e2b2801b01be009a00dc01b096e0e8c1cd85ab1fbe02dc2da401b8036009e3ab87630419006e2b286c9292a02441d4805b09c50026004802d0d4a00f400d89e10eaa1da406380270192019c0198a8a804f00b401e873d009e009a00dc0090d4a00b401e873d1186201c3f98027019607644b3801a804f00245d486a5068d006e01680090fe6031c35281ff0c4a187c5fb860922ae214a004c06f1186009c01686a502b207fc04388fd0ece006c00485310e6601fc2d0922506dd0026713806f13c24d0435288c3005a05640ff8ba9004e021c00d86c51fc6153c17c88fd286a3f7c04180d306021cf42c789c3013604a43028009019612fc0a38bf704c20b1c5cb4009810601bc461854f0b1e0f2c09489e10d4a2ea401380871fbe00b4180809b02b207fc00d86c511fa1d9c0628fe305f250d430b803d014a00d406985bf0df2338c0d2810108d6))) (q (ReplayFast.packedGroup 6 0x92402380928027044400981f50b1232ac2f984730095004e08881f5007a016c0308511006225d401b8faf00260d82030c55100b707d402d83cd19561a6c0fa8589033a071c23180eb0d7e230c5be405b99561a6c075858903ea118c7d7812502061afa00fc061003d0076331801e802b05bc00e401380260052027c04f0051015e8a780288037006c01b80a3073e01fca9b801d073e01fc02b8759006e028c02a8075011239c42c8855f0061015e02b805b01d1015e00d801d00fa1abc0378057014501ce2a39181146901be9bc836300cb01d41cf807f01ea00c201fc659012100be01f802f00ca1aa438686dd0e2a0e9c55e403f807e00f4032874f01da00ca01fc6a7007a019407688f300ca1c5414780ed07363dac73883011fbe00fa032c3a700ca1d64147406587de00f403c807b1ea20194479802f9ea200bc35e40638252024c7e7405b80aa0224014c037005100663548471003100a6014801f0166000c35480310aaa263c00c8055011a04a4030807300de327c1f88221016a3f6a014c6eb0052085402d402985fa1aa438a82fd005203bc52b402985fa029c014405b805202cc9c98e6d072a09e49d0805b227606ec14440038006018a020c0030081002e001800a8067000c019403b800600ea018c00300610246001812c811f000c4c9408d8006222a045c0031a3502260018c4a810f000c4ac408580062cfa041c003178d02060018be080ff000c69e407d800635ca03bc00317c901d60018b6e80e7000c609407180062dea037c003188d01b60018bb080d701ac02a800318e22f72035c0031c590096001811d1b72018a001c025000501a6258801e80b739b42bf8cd50376016a02ec05d0039019e0df8ac1160d01961cd837280c735741c78313006e018c7284017802e0072031c5c7004d017e00d801c800f001c42e405d800e53ba02bc00721fd014e00385668087001c88f4029800e5402013c0070d95006e00394d88007000c00f86730cda016200cc0070eed00362c0801c8007044c006801902d20034661801f17522a8c01386b10006361c3ef83eb17521fcc3b2801d1192231c43790f70035009e30286a500fe010c9fa401b8006484c0078f81065500360bd801b1c720e7c00d801f0ec6000c0898619023e38e429d800d00ba007401488c88037014c02b80270336006c4dd953f06fe1d0c5628cc127ae00743a28444804f066c02b8763004e16144dd81f51f5e15341b080e6804f066c013805700a6007c588801b03360074a9f837f1376336450e869f19c9009e0cd8057004e11144dd405da3162752013c057000e15fc3bb84d5004e16f40fa816b08d2515a02bc0550036066c02995c1003e0174029803700aa015c3b1805f003a0c8c440405f8a82462c46390f70336337c34f8f81095e1ac458b8b4080bb00dc02a819b1221015e0cd89111546006c0cd95c12316233c44988c721ee1abc1c08b7700ae00744a68cdd0d3e07441c293a11799015e003917680ab001c89940538336302c050801e803b001c00e9133066236e470a40518cd6007a026c657003d012e00381d6808f19c400f4015872a005427991fd06760c5c9c98e6d135a204c0b380e31311010635886b700e100f6003951480730fc400f4037800e440201ac7590909007600e8381141a0df468780351a8202cc6a389c101b635846034035803a007c1c0866b180d007600e8bbd16c62a5c50680351666230c00f8bb5044e14cc38f839f008d00d64a1800917762ccc06d8659176d008600488c3164a1ab401b401d803a2d8c8148943141a006c1318bb5003201541af8bb8803b2d8c81489e1004a2ef2003c0070072130c028400780960074003873d0e7e008401580351df23c3c4ed83d90a423a3c4448b4d1d723a9c137805f1dc500d6286801c805710d400f4021803e007439d873f0056008401a8431084200f478b4035803e008439f801d0e7600f402b402b803a1cec39f80351e3200ac01ec5e10aa900ae39f873b0aaa00e400387710e223bdc39f873d0ee62b0c00f801d0bc63b340208f1507b611944448b4d01e63a24751803d138e0604134802a808300742f18ecd0b8e3c5c01c80070ee21c4477b80dd0e7a1cfc3e587731586164437d843d090e448431d886510c621841e891d110b201d422084431e12155c33a89c7039a023c0b985111cea3b0475a8f8f0f250076392872900ba007429340218dde10cc2148f0a803b014c01c84c3003e0174010843b00390086033805d00c6014c01c86fb000e1dcc39e873f0ee211bc1ec8ac311122d34026826f00ca00847478ea71002010415a863d1da1019e02e801f000e10ec77c406380a600e439d873f00c6277478f40638876007a02fc2930895017602989fd0071015e78584271e19014e01c8051800e0502025c73b0e7e263a022c431003d00f687c8ee0806b10ac00f402b800e3bdc7848ecd1f3e3a22010c01f0e7e2a8c4e8401d886a3c3a003c007006a0074392803d028a00ac3938647083200842df8038807b007401a800700561c943958353077e400200ec035003a0d0400383c50e7a1cec0128031007209d411a812b1d8a0534756401d806a1cf439d8025003a09d4440401d8e7a1cec11a801c806b00e439e8275046a00ac392873b006a3b5c0958749022500d639d8360800f001c01a82750071) (q (ReplayFast.packedGroup 5 0x141ac8a8f10150016001800700b254f40038059000a00f410840058006001c02c800902fe08440018001000e016401780f711860d6429980751b5e015c358800518323124598800f0e9600340ed832c800b001c02c82fd04e6015c1438075012604a41db801908d600e40028fcb1166037417987c2800f001c03a80150026009c0164013803e001c03a80150022009c2d140078022007408c80210026001a010c01d0022046407b80750236015401086652941008603a8055120e009407b401d80220e0400d8029003a007c001800122160d640088031005601544918021001a036c59d93a7099e2ce4300886c8057000c35688c30a6600cc01b805d12e6133c8bc80db10da21dc6298829005500ce0018705166900c6001800106b20154595401d80360154014801f003a05fa014c01b00aa00a2015c01114f638ec5ac4029802203dc1c088ef0cca27d4012c0db0cb22a7200dc015000e009c00f8210800f009c4f34001800e000c011801b0022007c4f0804901fa0002003c023003600441a880230022013402c83090006002401180750252024c80586a905fa082c53292d7009e06fc072913b000e019c7e890b3008a018a00dd47d0005005e011801f153d005638280028023000c00a953d002a005c008801f0006005401788c30aa2028c0088075180a305407a8b28802b000c461855101460054034801b0021005600a80238006230c2a880268037007c02c40158006230c03a855101460044299801f180a2ca401580728017000c023805104920024a50400380de012c00d8003004a0232001c00b0052012c0118025070201c40198083010e00c4001807704fa1a8c020803505f6021401f850f18aa0e6403e83730562056c00a82210e32208453d4035809600c401980030d46009403b827d008200a401180710e964a6c81d807d04420e142624033806e012a018c02900f203a41c08025010100a603080888017009402d800b0b1e014c02180328017023c005803506c2008e4f0802322e24e4c18b827b005222043018098804727841ca9393004a39b418b805f288e01d40948761021e0d5c0e18e60800701ec014805500ee00ec04180031cda056c03a806d0062006c02f8a5b274d000e02a807700e2020c03d8029007601ac03a806d0006017c02a939d0b2a133c33d93bd00460192001c05500ee01c43a580870006229c470877d0b2a017a001c41120fe000c06d809080fb09f41b7831d063e240404b810c80f7015404440798052012a03acac900df0e7c025c08f004b009c01286a10095009602a802480c30154045405b806e023a01ec6a9009d004e01e8013200a) (ReplayFast.packedGroup 2 0x36015400883810006001400f8000800b0de4008400380060154002872f000d00060008a90800f0004600400580020de419240038b82000600d8075004604a400280031b5e0bf4004800100163e62001c0110702001400380168003000c000835905b5002600182fd0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39955 : (runProg 6 (evenMask 217) (s39955,get4 s39955 0) p39955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h52 h64 h76 h84 h90 h93 h100 h102 h107 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s39955 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,(R Z7252 u28 28),(R u1 Z4 1)⟩,⟨(R Z809 u76 76),(R Z4474 u100 100),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u102 Z1755 102),(R (R Z5075 u84 84) u90 90),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u57 Z2518 57),(R Z5699 u100 100),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z268,Z3738,(R Z7568 u28 28),Z268⟩,⟨(R u93 Z1064 93),Z4724,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u102 Z1975 102),(R Z5206 u90 90),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6058,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4002 u76 76) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1228,(R Z4860 u76 76),Z1228,Z1228⟩,⟨Z2186,(R Z5321 u90 90),Z2186,Z2186⟩,⟨Z2888,(R Z6550 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z663,(R Z4183 u84 84),Z663,Z663⟩,⟨(R u62 (R u30 Z1519 30) 62),Z4981,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z5495,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7017,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3563,Z7373,(R u65 Z24 65)⟩,⟨Z864,Z4559,Z864,Z864⟩,⟨(R u4 Z1822 4),(R Z5117 u84 84),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2608 u116 116),Z5773,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),Z3782,Z7636,(R u7 Z305 7)⟩,⟨Z1112,(R Z4749 u76 76),Z1112,Z1112⟩,⟨(R u71 Z2013 71),Z5241,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6138,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨Z473,(R Z4046 u76 76),Z473,Z473⟩,⟨(R u30 Z1293 30),(R Z4900 u76 76),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u107 Z2233 107),(R (R Z5355 u90 90) u100 100),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u57 Z2947 57),Z6884,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z703 u94 94),Z4243,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1586,(R Z5000 u100 100),Z1586,Z1586⟩,⟨(R Z2424 u43 43),Z5610,(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨Z3323,Z7061,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R Z7449 u28 28),(R u1 Z40 1)⟩,⟨Z924,Z4635,Z924,Z924⟩,⟨(R Z1893 u38 38),(R Z5150 u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2660 u116 116),Z5829,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z3837,(R Z7753 u28 28),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),(R Z4774 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2064,Z5271,Z2064,Z2064⟩,⟨Z2840,Z6266,Z2840,Z2840⟩⟩,⟨⟨Z531,Z4091,Z531,Z531⟩,⟨Z1375,(R Z4920 u84 84),Z1375,Z1375⟩,⟨Z2259,(R Z5391 u90 90),Z2259,Z2259⟩,⟨Z3018,Z6910,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z740 71),(R Z4284 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1638,Z5036,Z1638,Z1638⟩,⟨(R u107 Z2444 107),Z5641,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3376,Z7094,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3689,(R Z7512 u28 28),(R u4 Z161 4)⟩,⟨(R u4 Z973 4),Z4683,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u102 Z1955 102),(R Z5185 u84 84),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u52 Z2677 52),Z5857,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z342 7),Z3884,Z7818,(R u7 Z342 7)⟩,⟨Z1183,(R (R Z4796 u76 76) u90 90),Z1183,Z1183⟩,⟨(R u121 Z2126 121),Z5297,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2862,Z6382,Z2862,Z2862⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4127 u84 84) u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z4942 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5408 u90 90),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6933,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z777,(R Z4322 u100 100),Z777,Z777⟩,⟨(R u65 Z1698 65),Z5054,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2485,(R Z5683 u100 100),Z2485,Z2485⟩,⟨Z3428,Z7154,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3505,Z7274,(R u1 Z12 1)⟩,⟨(R u1 Z817 1),(R Z4486 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1762 u100 100),(R (R Z5081 u84 84) u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2542 121),(R Z5703 u100 100),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z285,Z3756,(R Z7589 u28 28),Z285⟩,⟨Z1077,(R (R Z4733 u76 76) u84 84),Z1077,Z1077⟩,⟨(R u7 Z1984 7),Z5214,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2755,Z6074,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z428 65),(R Z4019 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1232,(R Z4865 u76 76),Z1232,Z1232⟩,⟨(R u107 Z2217 107),(R Z5326 u90 90),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z2914,Z6574,Z2914,Z2914⟩⟩,⟨⟨Z679,(R Z4190 u90 90),Z679,Z679⟩,⟨Z1562,Z4986,Z1562,Z1562⟩,⟨(R u126 Z2390 126),Z5503,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3256,Z7038,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3570,Z7403,(R u65 Z28 65)⟩,⟨Z882,Z4574,Z882,Z882⟩,⟨(R u4 Z1827 4),(R Z5124 u84 84),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u52 Z2619 52),Z5780,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u7 Z310 7),Z3808,(R Z7693 u28 28),(R u7 Z310 7)⟩,⟨Z1121,(R (R Z4755 u76 76) u84 84),Z1121,Z1121⟩,⟨(R u71 Z2021 71),Z5245,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2813 126),Z6158,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4056,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1352,(R (R Z4905 u84 84) u90 90),Z1352,Z1352⟩,⟨(R u107 Z2237 107),(R (R Z5359 u90 90) u100 100),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u121 Z2952 121),Z6888,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4250,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u93 Z1591 93),Z5015,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2430,Z5614,Z2430,Z2430⟩,⟨Z3337,Z7069,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,Z7458,(R u65 Z66 65)⟩,⟨(R Z938 u3 3),Z4644,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u102 Z1899 102),(R Z5156 u84 84),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2664 u116 116),Z5835,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),Z3859,(R Z7765 u28 28),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),(R Z4781 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2076,Z5275,Z2076,Z2076⟩,⟨Z2849,(R Z6310 u28 28),Z2849,Z2849⟩⟩,⟨⟨Z547,Z4098,Z547,Z547⟩,⟨Z1384,Z4927,Z1384,Z1384⟩,⟨(R Z2264 u43 43),(R Z5395 u90 90),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u57 Z3029 57),Z6919,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4291 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5041,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2459,Z5649,Z2459,Z2459⟩,⟨Z3384,Z7106,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z3694,(R Z7522 u28 28),(R u4 (R Z165 u3 3) 4)⟩,⟨(R u4 Z982 4),Z4695,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u102 Z1960 102),(R Z5191 u84 84),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u52 Z2681 52),Z5866,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u71 Z363 71),Z3955,Z7824,(R u71 Z363 71)⟩,⟨Z1195,(R (R Z4826 u76 76) u100 100),Z1195,Z1195⟩,⟨Z2151,Z5302,Z2151,Z2151⟩,⟨Z2866,(R Z6410 u28 28),Z2866,Z2866⟩⟩,⟨⟨Z632,(R (R Z4142 u84 84) u100 100),Z632,Z632⟩,⟨(R u93 Z1485 93),(R Z4947 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2330,(R Z5412 u90 90),Z2330,Z2330⟩,⟨(R (R Z3118 u116 116) u128 128),Z6940,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z783,Z4359,Z783,Z783⟩,⟨Z1706,(R Z5058 u84 84),Z1706,Z1706⟩,⟨Z2493,(R Z5687 u100 100),Z2493,Z2493⟩,⟨Z3443,Z7166,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3521,Z7298,(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R Z4494 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1789 u3 3) u43 43),(R (R Z5085 u84 84) u90 90),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨(R u121 Z2550 121),(R Z5707 u100 100),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u102 Z289 102),Z3760,(R Z7593 u28 28),(R u102 Z289 102)⟩,⟨Z1082,(R Z4738 u76 76),Z1082,Z1082⟩,⟨(R u7 Z1992 7),Z5218,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2764,Z6090,Z2764,Z2764⟩⟩,⟨⟨Z440,(R Z4026 u76 76),Z440,Z440⟩,⟨(R u57 Z1239 57),(R Z4883 u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2222 107),(R Z5345 u90 90),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R Z2928 u128 128),Z6618,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z687,(R Z4207 u100 100),Z687,Z687⟩,⟨Z1578,Z4990,Z1578,Z1578⟩,⟨Z2401,(R Z5591 u100 100),Z2401,Z2401⟩,⟨(R (R Z3260 u125 125) u128 128),Z7048,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3606,(R Z7413 u28 28),(R u65 Z32 65)⟩,⟨Z909,Z4583,Z909,Z909⟩,⟨(R u4 Z1831 4),(R (R Z5131 u84 84) u100 100),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2632,Z5785,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z3822,Z7713,(R u7 (R Z317 u3 3) 7)⟩,⟨(R Z1127 u94 94),(R (R Z4762 u76 76) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2047,(R Z5252 u100 100),Z2047,Z2047⟩,⟨Z2825,(R Z6194 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z493,Z4070,Z493,Z493⟩,⟨(R Z1363 u28 28),(R Z4911 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2241 107),(R Z5374 u90 90),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u121 Z2957 121),Z6892,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4266 u90 90) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1597,Z5019,Z1597,Z1597⟩,⟨(R u107 Z2434 107),Z5626,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3352,Z7074,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3647,Z7465,(R u65 Z70 65)⟩,⟨(R Z943 u3 3),Z4654,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u102 Z1905 102),(R Z5172 u84 84),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u52 Z2669 52),Z5841,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z334,Z3864,Z7798,Z334⟩,⟨(R u71 Z1165 71),(R (R Z4786 u76 76) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2091 57),Z5288,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2853,Z6334,Z2853,Z2853⟩⟩,⟨⟨(R u4 Z555 4),Z4111,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1390,Z4932,Z1390,Z1390⟩,⟨(R u107 Z2274 107),(R Z5400 u90 90),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u121 Z3046 121),Z6923,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z758,(R Z4299 u90 90),Z758,Z758⟩,⟨Z1659,Z5046,Z1659,Z1659⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5666 u100 100),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3390,(R Z7132 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3710,Z7541,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,Z4704,Z1023,Z1023⟩,⟨(R u102 Z1965 102),(R (R Z5196 u90 90) u100 100),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u52 Z2685 52),Z5871,(R u52 Z2685 52),(R u52 Z2685 52)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z3978 u76 76) u84 84),Z7847,(R u71 Z370 71)⟩,⟨Z1207,(R (R Z4841 u76 76) u100 100),Z1207,Z1207⟩,⟨(R (R Z2162 u46 46) u58 58),Z5308,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2873,(R Z6454 u28 28),Z2873,Z2873⟩⟩,⟨⟨(R u93 Z644 93),(R Z4163 u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z4951 u90 90),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2339,(R Z5416 u90 90),Z2339,Z2339⟩,⟨(R u126 Z3204 126),Z6967,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z798,(R Z4422 u100 100),Z798,Z798⟩,⟨Z1726,(R Z5065 u84 84),Z1726,Z1726⟩,⟨(R Z2503 u128 128),(R Z5691 u100 100),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3449,Z7198,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3546,Z7303,(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R Z4506 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1808 107),(R Z5092 u84 84),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u52 Z2576 52),Z5766,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u102 Z293 102),Z3775,Z7613,(R u102 Z293 102)⟩,⟨Z1103,(R Z4744 u76 76),Z1103,Z1103⟩,⟨(R u7 Z1997 7),(R Z5235 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2770 u125 125),Z6114,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z456,(R Z4038 u76 76),Z456,Z456⟩,⟨(R u121 Z1276 121),(R Z4892 u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2226 107),(R Z5349 u90 90),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u57 Z2940 57),Z6638,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z696,Z4223,Z696,Z696⟩,⟨(R u93 Z1582 93),(R Z4996 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2409,(R Z5595 u100 100),Z2409,Z2409⟩,⟨Z3318,Z7054,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3612,Z7427,(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z914 u84 84) u90 90),Z4623,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u52 (R u4 Z1837 4) 52),(R (R Z5135 u84 84) u100 100),(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨Z2656,Z5820,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z321 71),Z3829,(R Z7743 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R (R Z4768 u76 76) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2055,(R Z5256 u100 100),Z2055,Z2055⟩,⟨Z2832,Z6218,Z2832,Z2832⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R Z4076 u100 100),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨Z1369,(R Z4916 u84 84),Z1369,Z1369⟩,⟨Z2255,(R Z5378 u90 90),Z2255,Z2255⟩,⟨(R (R u121 Z2964 121) u125 125),Z6896,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4275 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1614,Z5032,Z1614,Z1614⟩,⟨(R u107 Z2439 107),Z5631,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3359,Z7078,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3663,Z7490,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z966 u84 84),Z4667,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1951 102),(R Z5180 u84 84),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u52 Z2673 52),Z5850,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u7 Z338 7),Z3880,Z7808,(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R (R Z4792 u76 76) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),Z5292,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2857,Z6366,Z2857,Z2857⟩⟩,⟨⟨(R Z569 u28 28),Z4116,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1427,Z4936,Z1427,Z1427⟩,⟨Z2306,(R Z5404 u90 90),Z2306,Z2306⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6928,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z770,(R Z4307 u90 90),Z770,Z770⟩,⟨(R u65 Z1689 65),Z5050,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5670 u100 100),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3422,Z7145,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3729,Z7560,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1051 93),Z4715,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u102 Z1971 102),(R Z5202 u90 90),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2735,Z6042,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z3986 u76 76) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1217,(R (R Z4845 u76 76) u100 100),Z1217,Z1217⟩,⟨Z2175,Z5312,Z2175,Z2175⟩,⟨Z2877,Z6518,Z2877,Z2877⟩⟩,⟨⟨Z654,(R Z4170 u84 84),Z654,Z654⟩,⟨(R u62 (R u30 Z1513 30) 62),Z4963,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2346 u125 125),(R Z5449 u100 100),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3211,(R Z6997 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R Z805 u76 76),Z4451,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1738 u38 38),(R Z5070 u84 84),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2507,(R Z5695 u100 100),Z2507,Z2507⟩,⟨Z3471,(R Z7217 u28 28),Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,(R Z7253 u28 28),(R u1 Z5 1)⟩,⟨(R Z810 u76 76),(R Z4476 u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u102 Z1756 102),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u121 Z2535 121),(R Z5700 u100 100),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R Z269 u38 38),Z3739,(R Z7578 u28 28),(R Z269 u38 38)⟩,⟨(R u93 Z1067 93),Z4727,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u102 Z1976 102),(R Z5207 u90 90),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6062 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4004 u76 76) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1229 u84 84),(R Z4861 u76 76),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2187,(R Z5322 u90 90),Z2187,Z2187⟩,⟨(R u52 Z2897 52),(R Z6554 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u30 Z664 30),(R Z4184 u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z4983,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u126 Z2384 126),Z5496,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7018,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3564,Z7378,(R u65 Z25 65)⟩,⟨Z875,Z4563,Z875,Z875⟩,⟨Z1823,(R Z5119 u84 84),Z1823,Z1823⟩,⟨Z2611,Z5777,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z306 7),Z3803,(R Z7648 u28 28),(R u7 Z306 7)⟩,⟨Z1114,(R Z4750 u76 76),Z1114,Z1114⟩,⟨(R u71 Z2016 71),Z5242,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2807 126),Z6142,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z484,(R Z4052 u84 84),Z484,Z484⟩,⟨(R u30 Z1305 30),(R Z4901 u76 76),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u107 Z2234 107),(R (R Z5356 u90 90) u100 100),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6885,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z704 u94 94),Z4246,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1588,(R Z5001 u100 100),Z1588,Z1588⟩,⟨(R Z2426 u43 43),Z5611,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3326,Z7064,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R Z7450 u28 28),(R u1 Z41 1)⟩,⟨Z926,Z4639,Z926,Z926⟩,⟨(R Z1894 u38 38),(R Z5151 u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2661 u116 116),Z5832,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),Z3840,(R Z7755 u28 28),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),(R Z4777 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u102 Z2070 102),Z5272,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2843,Z6270,Z2843,Z2843⟩⟩,⟨⟨(R u107 Z535 107),Z4092,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1376,(R Z4921 u90 90),Z1376,Z1376⟩,⟨Z2260,(R Z5392 u90 90),Z2260,Z2260⟩,⟨(R u57 Z3019 57),Z6913,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4286 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1640,Z5038,Z1640,Z1640⟩,⟨(R u107 Z2446 107),Z5642,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3378,Z7096,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z3690,Z7513,(R u4 (R Z162 u3 3) 4)⟩,⟨(R u4 Z976 4),Z4687,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u102 Z1956 102),(R Z5186 u84 84),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u52 Z2678 52),Z5859,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u7 Z343 7),Z3885,Z7819,(R u7 Z343 7)⟩,⟨Z1187,(R (R Z4797 u76 76) u90 90),Z1187,Z1187⟩,⟨(R u121 Z2128 121),Z5299,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2863,Z6386,Z2863,Z2863⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4128 u84 84) u90 90),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z4944 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5409 u90 90),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3071,Z6937,Z3071,Z3071⟩⟩,⟨⟨Z779,Z4347,Z779,Z779⟩,⟨(R u65 Z1701 65),Z5055,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2487,(R Z5684 u100 100),Z2487,Z2487⟩,⟨Z3430,Z7155,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3506,Z7275,(R u1 Z13 1)⟩,⟨(R u1 Z823 1),(R Z4487 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,(R (R Z5082 u84 84) u90 90),Z1765,Z1765⟩,⟨(R u121 Z2544 121),(R Z5704 u100 100),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u102 Z286 102),Z3757,(R Z7590 u28 28),(R u102 Z286 102)⟩,⟨(R u30 Z1078 30),(R Z4734 u76 76),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u7 Z1986 7),Z5215,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2757,Z6078,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z430 65),(R Z4020 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1233 u84 84),(R Z4866 u76 76),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u107 Z2219 107),(R (R Z5340 u90 90) u100 100),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z2920,Z6602,Z2920,Z2920⟩⟩,⟨⟨Z680,(R Z4191 u90 90),Z680,Z680⟩,⟨Z1563,Z4987,Z1563,Z1563⟩,⟨(R u126 (R u102 Z2391 102) 126),Z5505,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3257,Z7040,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3574,Z7404,(R u65 Z29 65)⟩,⟨Z885,Z4575,Z885,Z885⟩,⟨(R u52 (R u4 Z1828 4) 52),(R Z5126 u84 84),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u52 Z2620 52),Z5781,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 Z314 7),Z3809,Z7698,(R u7 Z314 7)⟩,⟨(R Z1123 u94 94),(R (R (R Z4756 u76 76) u84 84) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2022 71),Z5246,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6166,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4058 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1353,(R Z4906 u84 84),Z1353,Z1353⟩,⟨(R u107 Z2238 107),(R (R Z5360 u90 90) u100 100),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u121 Z2953 121),Z6889,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4254 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u93 Z1592 93),Z5016,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2431,Z5615,Z2431,Z2431⟩,⟨Z3339,Z7071,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,Z7461,(R u65 Z67 65)⟩,⟨(R Z940 u3 3),Z4646,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u102 Z1900 102),(R Z5168 u84 84),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2665,Z5836,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z331 71),Z3860,Z7772,(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),(R Z4782 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2081 u100 100),Z5276,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2850,Z6318,Z2850,Z2850⟩⟩,⟨⟨(R u4 Z548 4),Z4099,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1386,Z4929,Z1386,Z1386⟩,⟨(R Z2266 u43 43),(R Z5397 u90 90),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R u57 Z3031 57),Z6920,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4292 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5043,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2461,Z5651,Z2461,Z2461⟩,⟨Z3385,Z7120,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),Z3696,Z7534,(R u4 (R Z166 u3 3) 4)⟩,⟨(R u52 Z983 52),Z4699,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u102 Z1961 102),(R Z5192 u84 84),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u52 Z2682 52),Z5867,(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨(R u71 Z364 71),(R Z3974 u76 76),Z7827,(R u71 Z364 71)⟩,⟨Z1200,(R Z4834 u76 76),Z1200,Z1200⟩,⟨(R (R Z2157 u46 46) u58 58),Z5304,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2868,Z6422,Z2868,Z2868⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z4144 u84 84) u100 100),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1487 93),(R Z4948 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2332,(R Z5413 u90 90),Z2332,Z2332⟩,⟨(R (R Z3119 u116 116) u128 128),Z6942,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z787,Z4362,Z787,Z787⟩,⟨Z1712,(R Z5060 u84 84),Z1712,Z1712⟩,⟨Z2495,(R Z5688 u100 100),Z2495,Z2495⟩,⟨Z3445,Z7171,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3524,Z7299,(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R Z4495 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1790 u3 3) u43 43),(R (R Z5086 u84 84) u90 90),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨(R u121 Z2551 121),Z5762,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z290,Z3762,(R Z7594 u28 28),Z290⟩,⟨Z1088,(R (R Z4739 u76 76) u100 100),Z1088,Z1088⟩,⟨(R u7 Z1993 7),Z5219,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2766 u125 125),Z6098,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z450,(R Z4030 u76 76),Z450,Z450⟩,⟨(R u57 Z1250 57),(R Z4885 u76 76),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u107 Z2223 107),(R Z5346 u90 90),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6626,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z689,Z4214,Z689,Z689⟩,⟨(R Z1579 u29 29),(R Z4992 u100 100),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2403,(R Z5592 u100 100),Z2403,Z2403⟩,⟨(R (R Z3261 u125 125) u128 128),Z7049,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3609,Z7415,(R u65 Z33 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4584,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u4 Z1833 4),(R (R Z5132 u84 84) u100 100),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2651,Z5786,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z318 71),Z3823,Z7714,(R u71 Z318 71)⟩,⟨(R Z1128 u94 94),(R (R Z4763 u76 76) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2052 u38 38),(R Z5253 u100 100),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2826,Z6202,Z2826,Z2826⟩⟩,⟨⟨Z496,Z4071,Z496,Z496⟩,⟨(R Z1364 u28 28),(R Z4913 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2242,(R Z5375 u90 90),Z2242,Z2242⟩,⟨(R u121 Z2961 121),Z6893,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4267 u90 90) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1598,Z5020,Z1598,Z1598⟩,⟨Z2435,Z5628,Z2435,Z2435⟩,⟨Z3353,Z7075,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3649,Z7467,(R u65 Z71 65)⟩,⟨Z958,Z4655,Z958,Z958⟩,⟨Z1911,(R Z5173 u84 84),Z1911,Z1911⟩,⟨(R u52 Z2670 52),Z5844,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z3866,Z7799,(R u7 (R u4 Z335 4) 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z4787 u76 76) u90 90) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5289,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z2854,Z6350,Z2854,Z2854⟩⟩,⟨⟨(R u4 Z557 4),Z4112,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1391,Z4933,Z1391,Z1391⟩,⟨Z2280,(R Z5401 u90 90),Z2280,Z2280⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6924,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z761,(R Z4303 u90 90),Z761,Z761⟩,⟨(R u1 Z1663 1),Z5047,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5667 u100 100),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3413,(R Z7133 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3712,Z7543,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1044 u29 29),Z4707,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u102 Z1966 102),(R Z5198 u90 90),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u52 Z2686 52),Z6030,(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z3979 u76 76) u84 84),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1208,(R (R Z4842 u76 76) u100 100),Z1208,Z1208⟩,⟨Z2166,Z5309,Z2166,Z2166⟩,⟨Z2874,Z6462,Z2874,Z2874⟩⟩,⟨⟨Z647,(R Z4164 u84 84),Z647,Z647⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z4953,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2342 u125 125),(R Z5417 u90 90),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 Z3205 126),Z6978,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z799,(R Z4423 u100 100),Z799,Z799⟩,⟨Z1732,(R Z5066 u84 84),Z1732,Z1732⟩,⟨(R Z2504 u128 128),(R Z5692 u100 100),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3452,Z7204,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3547,Z7309,(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R Z4508 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1814 u100 100),(R Z5096 u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5768,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z294,Z3776,Z7614,Z294⟩,⟨Z1105,(R Z4745 u76 76),Z1105,Z1105⟩,⟨(R u71 Z2007 71),Z5237,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2771 u125 125),Z6126,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z459,(R Z4042 u76 76),Z459,Z459⟩,⟨(R u121 Z1277 121),(R Z4893 u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2228 107),(R Z5350 u90 90),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u57 Z2941 57),Z6642,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z699 u94 94),Z4231,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u93 Z1583 93),(R Z4997 u100 100),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2411,(R Z5596 u100 100),Z2411,Z2411⟩,⟨Z3319,Z7055,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3613,Z7437,(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z916 u84 84) u90 90),Z4627,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u52 (R u4 Z1838 4) 52),(R (R Z5136 u84 84) u100 100),(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨Z2657,Z5825,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z322 71),Z3830,(R Z7747 u28 28),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),(R Z4769 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2056 u38 38),(R Z5257 u100 100),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2833,Z6246,Z2833,Z2833⟩⟩,⟨⟨(R (R Z517 u3 3) u43 43),Z4082,(R (R Z517 u3 3) u43 43),(R (R Z517 u3 3) u43 43)⟩,⟨Z1370,(R Z4917 u84 84),Z1370,Z1370⟩,⟨Z2256,(R Z5379 u90 90),Z2256,Z2256⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6897,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4276 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u30 Z1620 30),Z5033,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u107 Z2440 107),Z5634,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3372,Z7079,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3665,(R Z7491 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z967 u84 84),Z4668,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1952 102),(R Z5181 u84 84),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u52 Z2674 52),Z5852,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z3881,Z7809,(R u7 (R u4 Z339 4) 7)⟩,⟨(R u71 Z1174 71),(R (R Z4793 u76 76) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5294,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z2858,Z6370,Z2858,Z2858⟩⟩,⟨⟨Z599,Z4119,Z599,Z599⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z4937 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2310,(R Z5405 u90 90),Z2310,Z2310⟩,⟨(R u121 Z3057 121),Z6929,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z771,(R Z4308 u90 90),Z771,Z771⟩,⟨(R u65 Z1692 65),Z5051,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2481,(R Z5671 u100 100),Z2481,Z2481⟩,⟨Z3424,Z7148,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3733,Z7561,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1054 93),Z4718,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u102 Z1972 102),(R Z5203 u90 90),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2738,Z6046,Z2738,Z2738⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3988 u76 76) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1222,(R (R Z4846 u76 76) u100 100),Z1222,Z1222⟩,⟨Z2177,(R Z5314 u90 90),Z2177,Z2177⟩,⟨Z2878,(R Z6534 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u30 Z655 30),(R Z4172 u84 84),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z4964,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2347 u125 125),(R Z5451 u100 100),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3231,Z7005,Z3231,Z3231⟩⟩,⟨⟨(R Z806 u76 76),Z4463,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u102 Z1743 102),(R Z5071 u84 84),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u57 Z2512 57),(R Z5696 u100 100),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3472,Z7220,Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3501,Z7265,(R u1 Z6 1)⟩,⟨Z811,(R Z4482 u100 100),Z811,Z811⟩,⟨(R u102 Z1757 102),(R (R Z5078 u84 84) u90 90),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u121 Z2538 121),(R Z5701 u100 100),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R Z270 u38 38),Z3750,Z7583,(R Z270 u38 38)⟩,⟨Z1072,Z4730,Z1072,Z1072⟩,⟨Z1977,Z5209,Z1977,Z1977⟩,⟨(R Z2745 u61 61),Z6066,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4010 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1230 u84 84),(R Z4862 u76 76),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2188,(R Z5323 u90 90),Z2188,Z2188⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6558 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u30 Z669 30),(R Z4187 u84 84),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1553,Z4984,Z1553,Z1553⟩,⟨(R u126 Z2386 126),Z5498,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3254,Z7030,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3566,Z7398,(R u65 Z26 65)⟩,⟨Z877,Z4567,Z877,Z877⟩,⟨(R u52 Z1824 52),(R Z5120 u84 84),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R Z2612 u116 116),Z5778,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z308 7),Z3805,Z7663,(R u7 Z308 7)⟩,⟨Z1115,(R (R Z4751 u76 76) u84 84),Z1115,Z1115⟩,⟨(R u71 Z2018 71),Z5243,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2809 126),Z6150,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4054,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4903 u76 76),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u107 Z2235 107),(R (R Z5357 u90 90) u100 100),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u121 Z2949 121),Z6886,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z705,Z4247,Z705,Z705⟩,⟨Z1589,Z5013,Z1589,Z1589⟩,⟨(R u107 Z2428 107),Z5612,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3328,Z7067,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R Z7452 u28 28),(R u1 Z42 1)⟩,⟨Z932,Z4642,Z932,Z932⟩,⟨Z1897,(R Z5154 u84 84),Z1897,Z1897⟩,⟨(R Z2662 u116 116),Z5833,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),Z3854,(R Z7759 u28 28),(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),(R Z4778 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u102 Z2071 102),Z5273,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2847,Z6294,Z2847,Z2847⟩⟩,⟨⟨(R u107 Z538 107),Z4094,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1379,Z4924,Z1379,Z1379⟩,⟨Z2261,(R Z5393 u90 90),Z2261,Z2261⟩,⟨(R u57 Z3020 57),Z6917,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4287 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1649,Z5039,Z1649,Z1649⟩,⟨Z2451,Z5645,Z2451,Z2451⟩,⟨Z3380,(R Z7097 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3691,Z7517,(R u4 (R Z163 u3 3) 4)⟩,⟨(R u52 Z977 52),Z4688,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u102 Z1957 102),(R Z5189 u84 84),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u52 Z2679 52),Z5860,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u7 Z344 7),Z3899,Z7820,(R u7 Z344 7)⟩,⟨Z1191,(R (R Z4798 u76 76) u90 90),Z1191,Z1191⟩,⟨Z2136,Z5300,Z2136,Z2136⟩,⟨Z2864,Z6390,Z2864,Z2864⟩⟩,⟨⟨Z629,(R Z4131 u84 84),Z629,Z629⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z4945 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2323,(R Z5410 u90 90),Z2323,Z2323⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6938,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z780,Z4350,Z780,Z780⟩,⟨(R u65 Z1703 65),Z5056,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2489,(R Z5685 u100 100),Z2489,Z2489⟩,⟨Z3437,Z7157,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3517,Z7293,(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R Z4490 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1787 u3 3) u43 43),(R (R Z5083 u84 84) u90 90),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨(R u121 Z2547 121),(R Z5705 u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z287,Z3758,(R Z7591 u28 28),Z287⟩,⟨Z1079,(R (R Z4735 u76 76) u90 90),Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z5216,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2758,Z6082,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z431 65),(R Z4022 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1234 u84 84),(R Z4867 u76 76),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u107 Z2220 107),(R Z5342 u90 90),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6610,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z682,Z4194,Z682,Z682⟩,⟨Z1571,Z4988,Z1571,Z1571⟩,⟨(R u126 Z2393 126),(R Z5588 u100 100),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7043 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,Z7410,(R u65 Z30 65)⟩,⟨Z887,Z4579,Z887,Z887⟩,⟨Z1829,(R (R Z5128 u84 84) u100 100),Z1829,Z1829⟩,⟨(R u52 Z2623 52),Z5783,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u7 Z315 7),Z3818,Z7705,(R u7 Z315 7)⟩,⟨(R Z1124 u94 94),(R (R Z4758 u76 76) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2023 71),(R Z5248 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2816 126),Z6178,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4059 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1358,(R Z4908 u84 84),Z1358,Z1358⟩,⟨(R u107 Z2239 107),(R (R Z5361 u90 90) u100 100),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u121 Z2955 121),Z6890,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4262 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1594 93),Z5017,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u107 Z2432 107),Z5616,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3341,(R Z7072 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,Z7463,(R u65 Z68 65)⟩,⟨(R Z941 u3 3),Z4647,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u102 Z1902 102),(R Z5169 u84 84),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u52 Z2667 52),Z5838,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 Z332 71),Z3861,Z7777,(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),(R Z4783 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,Z5285,Z2083,Z2083⟩,⟨Z2851,Z6322,Z2851,Z2851⟩⟩,⟨⟨(R u4 Z551 4),Z4103,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1388,Z4930,Z1388,Z1388⟩,⟨(R u107 Z2269 107),(R Z5398 u90 90),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u57 Z3033 57),Z6921,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4294 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5044,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2463,Z5652,Z2463,Z2463⟩,⟨Z3386,Z7127,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z194,Z3707,Z7535,Z194⟩,⟨(R u52 (R u4 Z986 4) 52),Z4702,(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R u102 Z1962 102),(R Z5193 u90 90),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u52 Z2683 52),Z5869,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u71 Z368 71),(R Z3975 u76 76),Z7831,(R u71 Z368 71)⟩,⟨Z1203,(R Z4836 u76 76),Z1203,Z1203⟩,⟨(R (R Z2159 u46 46) u58 58),Z5305,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2869,Z6438,Z2869,Z2869⟩⟩,⟨⟨(R u93 Z637 93),(R Z4150 u84 84),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u93 Z1490 93),(R Z4949 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2334,(R Z5414 u90 90),Z2334,Z2334⟩,⟨(R Z3120 u128 128),Z6948,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z788,Z4363,Z788,Z788⟩,⟨Z1714,(R (R Z5061 u84 84) u100 100),Z1714,Z1714⟩,⟨Z2498,(R Z5689 u100 100),Z2498,Z2498⟩,⟨Z3446,(R Z7192 u28 28),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3534,Z7300,(R (R u1 Z18 1) u3 3)⟩,⟨(R u65 Z849 65),(R Z4498 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1791 u3 3) u43 43),(R (R Z5087 u84 84) u90 90),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2556,Z5764,Z2556,Z2556⟩⟩,⟨⟨(R u102 Z291 102),Z3763,(R Z7596 u28 28),(R u102 Z291 102)⟩,⟨(R u30 Z1090 30),(R Z4741 u76 76),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u7 Z1995 7),Z5220,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2767 u125 125),Z6102,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z452,(R Z4031 u76 76),Z452,Z452⟩,⟨(R u57 Z1251 57),(R Z4887 u76 76),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u107 Z2224 107),(R Z5347 u90 90),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6630,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z691,Z4215,Z691,Z691⟩,⟨(R u93 Z1580 93),(R Z4994 u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2404,(R Z5593 u100 100),Z2404,Z2404⟩,⟨(R Z3263 u125 125),Z7050,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3610,Z7416,(R u65 Z34 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4586,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u52 (R u4 Z1834 4) 52),(R (R Z5133 u84 84) u100 100),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨Z2652,Z5788,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z319 71),Z3824,(R Z7737 u28 28),(R u71 Z319 71)⟩,⟨Z1129,(R (R Z4765 u76 76) u84 84),Z1129,Z1129⟩,⟨(R Z2053 u38 38),(R Z5254 u100 100),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2827,Z6206,Z2827,Z2827⟩⟩,⟨⟨Z499,Z4072,Z499,Z499⟩,⟨(R Z1365 u28 28),(R Z4914 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2253,(R Z5376 u90 90),Z2253,Z2253⟩,⟨(R u121 Z2962 121),Z6894,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4268 u90 90) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1604,Z5030,Z1604,Z1604⟩,⟨Z2437,Z5629,Z2437,Z2437⟩,⟨Z3355,Z7076,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3651,Z7468,(R Z87 u68 68)⟩,⟨Z961,Z4659,Z961,Z961⟩,⟨Z1914,(R Z5174 u84 84),Z1914,Z1914⟩,⟨(R u52 Z2671 52),Z5848,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u7 Z336 7),Z3868,Z7800,(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),(R (R Z4789 u76 76) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),Z5290,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2855,Z6354,Z2855,Z2855⟩⟩,⟨⟨(R u4 Z561 4),Z4114,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1392,Z4934,Z1392,Z1392⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5402 u90 90),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u121 Z3048 121),Z6925,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z762,(R Z4304 u90 90),Z762,Z762⟩,⟨(R u1 Z1666 1),Z5048,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5668 u100 100),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3415,(R Z7134 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3713,Z7547,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,Z4711,Z1046,Z1046⟩,⟨(R u102 Z1968 102),(R Z5200 u90 90),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2719,Z6034,Z2719,Z2719⟩⟩,⟨⟨Z387,(R (R Z3980 u76 76) u84 84),Z387,Z387⟩,⟨Z1210,(R (R Z4843 u76 76) u100 100),Z1210,Z1210⟩,⟨Z2171,Z5310,Z2171,Z2171⟩,⟨Z2875,Z6502,Z2875,Z2875⟩⟩,⟨⟨Z652,(R Z4166 u84 84),Z652,Z652⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z4954 u100 100),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2344 u125 125),(R Z5431 u100 100),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 Z3207 126),Z6983,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z800,(R Z4424 u100 100),Z800,Z800⟩,⟨(R Z1734 u38 38),(R Z5067 u84 84),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2505 u128 128),(R Z5693 u100 100),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3469,Z7212,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3550,(R Z7322 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R Z4510 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,(R Z5099 u84 84),Z1819,Z1819⟩,⟨Z2596,Z5770,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z302 7),Z3778,Z7615,(R u7 Z302 7)⟩,⟨Z1106,(R Z4746 u76 76),Z1106,Z1106⟩,⟨(R u71 Z2010 71),Z5239,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2800 126),(R Z6130 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z461,(R Z4043 u76 76),Z461,Z461⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z4896 u76 76),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u107 Z2230 107),(R Z5351 u90 90),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u57 Z2945 57),Z6650,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z701 u94 94),Z4235,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1584,(R Z4998 u100 100),Z1584,Z1584⟩,⟨Z2415,(R Z5597 u100 100),Z2415,Z2415⟩,⟨Z3321,Z7059,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3615,(R Z7444 u28 28),(R u4 (R u1 Z38 1) 4)⟩,⟨Z917,Z4631,Z917,Z917⟩,⟨Z1871,(R (R Z5137 u84 84) u100 100),Z1871,Z1871⟩,⟨Z2658,Z5827,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z324 71),Z3833,(R Z7749 u28 28),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),(R Z4771 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z2058 102),Z5269,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2836,(R Z6254 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R (R Z518 u3 3) u43 43),Z4083,(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨Z1372,(R Z4918 u84 84),Z1372,Z1372⟩,⟨Z2257,(R Z5380 u90 90),Z2257,Z2257⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6898,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4282 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5034,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2441,Z5636,Z2441,Z2441⟩,⟨Z3373,Z7081,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3668,Z7496,(R u4 Z158 4)⟩,⟨(R Z968 u84 84),Z4675,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u102 Z1953 102),(R Z5182 u84 84),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u52 Z2675 52),Z5854,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z3882,Z7812,(R u7 (R u4 Z340 4) 7)⟩,⟨(R u71 Z1175 71),(R (R Z4794 u76 76) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5295,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z2859,Z6374,Z2859,Z2859⟩⟩,⟨⟨(R Z620 u29 29),(R Z4123 u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z4939 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5406 u90 90),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6931,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z773,(R Z4310 u90 90),Z773,Z773⟩,⟨(R u65 Z1694 65),Z5052,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2482,(R Z5680 u100 100),Z2482,Z2482⟩,⟨Z3425,Z7149,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3735,Z7563,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1058 93),Z4719,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u102 Z1973 102),(R Z5204 u90 90),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6050,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),(R Z3990 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1223,(R (R Z4847 u76 76) u100 100),Z1223,Z1223⟩,⟨Z2183,(R (R Z5315 u90 90) u100 100),Z2183,Z2183⟩,⟨(R u52 Z2884 52),(R Z6538 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z657,(R Z4176 u84 84),Z657,Z657⟩,⟨(R u62 (R u30 Z1516 30) 62),Z4965,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u126 Z2377 126),(R Z5452 u100 100),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7009,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z807 u76 76),Z4464,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u102 Z1744 102),(R Z5072 u84 84),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u57 Z2515 57),(R Z5697 u100 100),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3475,Z7222,Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3503,Z7273,(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R Z4483 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1758,(R (R Z5080 u84 84) u90 90),Z1758,Z1758⟩,⟨(R u121 Z2541 121),(R Z5702 u100 100),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z271 u38 38),Z3754,(R Z7588 u28 28),(R Z271 u38 38)⟩,⟨Z1076,Z4731,Z1076,Z1076⟩,⟨(R u7 Z1981 7),Z5212,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2746,Z6070,Z2746,Z2746⟩⟩,⟨⟨(R u65 Z427 65),(R Z4012 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1231 u84 84),(R Z4863 u76 76),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u107 Z2216 107),(R Z5325 u90 90),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z2908,Z6570,Z2908,Z2908⟩⟩,⟨⟨(R Z674 u46 46),(R Z4188 u84 84),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1560,Z4985,Z1560,Z1560⟩,⟨(R u126 (R u102 Z2388 102) 126),Z5502,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3255,Z7035,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3569,Z7402,(R u65 Z27 65)⟩,⟨Z879,Z4571,Z879,Z879⟩,⟨(R u4 Z1825 4),(R Z5121 u84 84),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2613,Z5779,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z309 7),Z3806,Z7668,(R u7 Z309 7)⟩,⟨Z1118,(R (R (R Z4752 u76 76) u84 84) u90 90),Z1118,Z1118⟩,⟨(R u71 Z2019 71),Z5244,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6154,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R Z488 u76 76),Z4055,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1341,(R Z4904 u84 84),Z1341,Z1341⟩,⟨(R u107 Z2236 107),(R (R Z5358 u90 90) u100 100),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u121 Z2951 121),Z6887,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4248,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u93 Z1590 93),Z5014,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2429,Z5613,Z2429,Z2429⟩,⟨Z3335,Z7068,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,Z7454,(R u1 Z44 1)⟩,⟨Z935,Z4643,Z935,Z935⟩,⟨(R u102 Z1898 102),(R Z5155 u84 84),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R Z2663 u116 116),Z5834,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),Z3858,(R Z7763 u28 28),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),(R Z4780 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u102 Z2072 102),Z5274,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2848,Z6306,Z2848,Z2848⟩⟩,⟨⟨(R Z540 u76 76),Z4095,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1381,(R Z4925 u100 100),Z1381,Z1381⟩,⟨Z2262,(R Z5394 u90 90),Z2262,Z2262⟩,⟨(R u57 Z3022 57),Z6918,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4288 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1653 u94 94),Z5040,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2454,Z5648,Z2454,Z2454⟩,⟨Z3382,Z7104,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3692,Z7521,(R u4 (R Z164 u3 3) 4)⟩,⟨(R u52 (R u4 Z980 4) 52),Z4691,(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨(R u102 Z1959 102),(R Z5190 u84 84),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u52 Z2680 52),Z5861,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u71 Z362 71),(R Z3911 u90 90),Z7823,(R u71 Z362 71)⟩,⟨Z1193,(R Z4811 u76 76),Z1193,Z1193⟩,⟨Z2145,Z5301,Z2145,Z2145⟩,⟨Z2865,Z6398,Z2865,Z2865⟩⟩,⟨⟨(R u93 Z631 93),(R Z4138 u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1484 93),(R Z4946 u90 90),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2325,(R Z5411 u90 90),Z2325,Z2325⟩,⟨Z3107,Z6939,Z3107,Z3107⟩⟩,⟨⟨Z782,Z4351,Z782,Z782⟩,⟨(R u65 Z1704 65),(R (R Z5057 u84 84) u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2491,(R Z5686 u100 100),Z2491,Z2491⟩,⟨Z3441,Z7164,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3519,Z7294,(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R Z4492 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1788 u3 3),(R (R Z5084 u84 84) u90 90),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u121 Z2548 121),(R Z5706 u100 100),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u102 Z288 102),Z3759,(R Z7592 u28 28),(R u102 Z288 102)⟩,⟨(R u30 Z1081 30),(R Z4736 u76 76),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u7 Z1990 7),Z5217,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2761,Z6086,Z2761,Z2761⟩⟩,⟨⟨Z436,(R Z4023 u76 76),Z436,Z436⟩,⟨Z1235,(R Z4881 u76 76),Z1235,Z1235⟩,⟨(R u107 Z2221 107),(R Z5344 u90 90),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6614,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z683,(R Z4206 u100 100),Z683,Z683⟩,⟨(R Z1574 u29 29),Z4989,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z5590 u100 100),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7046,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,Z7412,(R u65 Z31 65)⟩,⟨Z897,Z4582,Z897,Z897⟩,⟨(R u52 Z1830 52),(R (R Z5130 u84 84) u100 100),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2629,Z5784,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z316 7),Z3821,Z7708,(R u7 Z316 7)⟩,⟨(R Z1126 u94 94),(R (R Z4761 u76 76) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2030,(R Z5250 u100 100),Z2030,Z2030⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6182,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4060 u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1362 u28 28),(R (R Z4909 u84 84) u100 100),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2240 107),(R (R Z5362 u90 90) u100 100),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u121 Z2956 121),(R Z6891 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4263 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1595 93),Z5018,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u107 Z2433 107),Z5625,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3351,Z7073,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3645,Z7464,(R u65 Z69 65)⟩,⟨(R Z942 u3 3),Z4650,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u102 Z1903 102),(R Z5170 u84 84),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u52 Z2668 52),Z5840,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z333 71),Z3863,Z7778,(R u71 Z333 71)⟩,⟨(R u71 Z1163 71),(R (R Z4784 u76 76) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),Z5286,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2852,Z6330,Z2852,Z2852⟩⟩,⟨⟨Z553,Z4107,Z553,Z553⟩,⟨Z1389,Z4931,Z1389,Z1389⟩,⟨(R u107 Z2271 107),(R Z5399 u90 90),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u121 Z3045 121),(R Z6922 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z754,(R Z4295 u90 90),Z754,Z754⟩,⟨(R (R Z1658 u94 94) u128 128),Z5045,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2472,(R Z5665 u100 100),Z2472,Z2472⟩,⟨Z3388,(R Z7129 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3708,Z7536,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u52 (R u4 Z989 4) 52),Z4703,(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨(R u102 Z1963 102),(R Z5195 u90 90),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u52 Z2684 52),Z5870,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u71 Z369 71),(R Z3976 u76 76),Z7834,(R u71 Z369 71)⟩,⟨Z1205,(R (R Z4839 u76 76) u100 100),Z1205,Z1205⟩,⟨(R (R Z2161 u46 46) u58 58),Z5307,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2872,Z6446,Z2872,Z2872⟩⟩,⟨⟨(R u93 Z641 93),(R Z4162 u84 84),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z4950 u90 90),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2336,(R Z5415 u90 90),Z2336,Z2336⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6961 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z794,Z4364,Z794,Z794⟩,⟨Z1720,(R Z5063 u84 84),Z1720,Z1720⟩,⟨(R Z2501 u128 128),(R Z5690 u100 100),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3447,Z7195,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3545,Z7301,(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R Z4504 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1805 107),(R (R Z5090 u84 84) u100 100),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2560,Z5765,Z2560,Z2560⟩⟩,⟨⟨(R u102 Z292 102),Z3764,Z7605,(R u102 Z292 102)⟩,⟨(R Z1099 u54 54),(R Z4743 u76 76),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u7 Z1996 7),Z5221,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2769 u125 125),Z6110,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z453,(R Z4034 u76 76),Z453,Z453⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z4891 u76 76),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u107 Z2225 107),(R Z5348 u90 90),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u57 Z2939 57),Z6634,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z693,Z4222,Z693,Z693⟩,⟨(R u93 Z1581 93),(R Z4995 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2405,(R Z5594 u100 100),Z2405,Z2405⟩,⟨Z3317,Z7053,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3611,Z7418,Z35⟩,⟨(R Z913 u84 84),Z4587,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u4 Z1836 4),(R (R Z5134 u84 84) u100 100),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2655,Z5817,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z320 71),Z3825,(R Z7741 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),(R (R Z4766 u76 76) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2054 u38 38),(R Z5255 u100 100),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2830,Z6214,Z2830,Z2830⟩⟩,⟨⟨(R Z514 u3 3),(R Z4074 u100 100),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R Z1366 u28 28),(R Z4915 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2254,(R Z5377 u90 90),Z2254,Z2254⟩,⟨(R u121 Z2963 121),Z6895,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4274 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1606,Z5031,Z1606,Z1606⟩,⟨(R u107 Z2438 107),Z5630,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3357,Z7077,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3661,Z7469,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z964 u84 84),Z4666,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1923,(R Z5178 u84 84),Z1923,Z1923⟩,⟨(R u52 Z2672 52),Z5849,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u7 Z337 7),Z3875,Z7804,(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R (R Z4791 u76 76) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),Z5291,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2856,(R Z6362 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u4 Z564 4),Z4115,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1393,Z4935,Z1393,Z1393⟩,⟨Z2295,(R Z5403 u90 90),Z2295,Z2295⟩,⟨(R u121 Z3055 121),Z6927,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z765,(R Z4306 u90 90),Z765,Z765⟩,⟨(R u1 Z1672 1),Z5049,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2479 u64 64),(R Z5669 u100 100),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3417,Z7142,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3715,Z7558,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1049 u29 29),Z4714,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u102 Z1969 102),(R Z5201 u90 90),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2731,Z6038,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z389 1),(R Z3982 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1212,(R (R Z4844 u76 76) u100 100),Z1212,Z1212⟩,⟨Z2173,Z5311,Z2173,Z2173⟩,⟨Z2876,Z6506,Z2876,Z2876⟩⟩,⟨⟨Z653,(R Z4167 u84 84),Z653,Z653⟩,⟨(R (R u93 Z1499 93) u125 125),Z4960,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2345 u125 125),(R Z5447 u100 100),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z6996 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z804,Z4447,Z804,Z804⟩,⟨Z1736,(R Z5069 u84 84),Z1736,Z1736⟩,⟨(R Z2506 u128 128),(R Z5694 u100 100),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3470,Z7216,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3551,Z7370,(R u65 Z23 65)⟩,⟨Z859,(R Z4511 u100 100),Z859,Z859⟩,⟨Z1820,(R (R Z5115 u84 84) u100 100),Z1820,Z1820⟩,⟨(R Z2607 u116 116),Z5772,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3780,Z7631,(R u7 Z304 7)⟩,⟨Z1108,(R Z4748 u76 76),Z1108,Z1108⟩,⟨(R u71 Z2012 71),Z5240,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2803 126),Z6134,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z462,(R Z4044 u76 76),Z462,Z462⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z4899 u76 76),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u107 Z2232 107),(R (R Z5353 u90 90) u100 100),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u57 Z2946 57),Z6690,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z702 u94 94),Z4239,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1585,(R Z4999 u100 100),Z1585,Z1585⟩,⟨(R Z2423 u43 43),Z5609,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3322,Z7060,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3619,(R Z7446 u28 28),(R u4 (R u1 Z39 1) 4)⟩,⟨Z922,Z4634,Z922,Z922⟩,⟨Z1885,(R Z5149 u84 84),Z1885,Z1885⟩,⟨Z2659,Z5828,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z325 71),Z3835,(R Z7750 u28 28),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R (R Z4772 u76 76) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z2059 102),Z5270,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2839,Z6258,Z2839,Z2839⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z4084,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨Z1373,(R Z4919 u84 84),Z1373,Z1373⟩,⟨Z2258,(R Z5381 u90 90),Z2258,Z2258⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6900,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4283 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1637,Z5035,Z1637,Z1637⟩,⟨Z2443,Z5640,Z2443,Z2443⟩,⟨Z3375,Z7082,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3670,Z7498,(R u4 Z159 4)⟩,⟨Z969,Z4679,Z969,Z969⟩,⟨(R u102 Z1954 102),(R Z5184 u84 84),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u52 Z2676 52),Z5855,(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z3883,Z7814,(R u7 (R u4 Z341 4) 7)⟩,⟨Z1182,(R (R Z4795 u76 76) u90 90),Z1182,Z1182⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5296,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z2860,Z6378,Z2860,Z2860⟩⟩,⟨⟨Z621,(R (R Z4126 u84 84) u90 90),Z621,Z621⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z4940 u90 90) u100 100),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5407 u90 90),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u121 Z3059 121),Z6932,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z774,(R Z4311 u90 90),Z774,Z774⟩,⟨(R u65 Z1695 65),Z5053,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2484,(R Z5682 u100 100),Z2484,Z2484⟩,⟨Z3427,Z7153,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z247,Z3737,Z7565,Z247⟩,⟨(R u93 Z1060 93),Z4723,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u102 Z1974 102),(R Z5205 u90 90),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6054,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3998 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1224,(R (R Z4848 u76 76) u100 100),Z1224,Z1224⟩,⟨Z2185,(R Z5317 u90 90),Z2185,Z2185⟩,⟨(R u52 Z2885 52),(R Z6542 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u30 Z658 30),(R Z4180 u84 84),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z4979 u100 100),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u126 Z2380 126),(R Z5453 u100 100),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7012,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z808,Z4467,Z808,Z808⟩,⟨Z1746,(R (R Z5073 u84 84) u90 90),Z1746,Z1746⟩,⟨(R u57 Z2516 57),(R Z5698 u100 100),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3489,Z7224,Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39955 ok39955)
